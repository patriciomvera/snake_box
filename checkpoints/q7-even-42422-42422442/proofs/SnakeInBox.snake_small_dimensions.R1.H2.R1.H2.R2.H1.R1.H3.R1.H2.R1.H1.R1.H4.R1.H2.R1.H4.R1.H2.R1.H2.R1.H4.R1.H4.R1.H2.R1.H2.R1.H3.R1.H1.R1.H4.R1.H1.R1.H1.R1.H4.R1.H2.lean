import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s40702 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 1062950676256882696) (lf 57349)) (node (lf 11745468587) (lf 109957605818435) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 9150395803058917769260) (lf 13758980235) (lf 13758980235)) (node (lf 59930162339885) (lf 8855355999663247949896) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 13356032135) (lf 3260771) (lf 1153012773601722382) (lf 13356032135)) (node (lf 16308953267) (lf 774711497837576222) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 8855247898978539700270) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 1144050653250650190) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1543675923) (lf 13086916638) (lf 7305793448880598712356) (lf 1543675923)) (node (lf 499739) (lf 109956800512030) (lf 499739) (lf 499739)) (node (lf 6510338127) (lf 918833285130879028) (lf 6510338127) (lf 6510338127)) (node (lf 113039213253971785714155574) (lf 1130538755796418572) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 95119098552453) (lf 1116988376039227438) (lf 140753461772398) (lf 95119098552453)) (node (lf 112713432342661) (lf 819747497601056808) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 9298077847537477845046) (lf 7047274567) (lf 7047274567)) (node (lf 9445872513899808129212) (lf 138004682702958) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597575) (lf 3506487) (lf 8707800026287440527368) (lf 1597575)) (node (lf 103915460010125) (lf 13086916686) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 94564442964012) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 9150548940839411433544) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476770955) (lf 3260783) (lf 9076536755975767752724) (lf 11476770955)) (node (lf 103916265447573) (lf 94563234840606) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553853078) (lf 1116988373153087534) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986896979) (lf 1080981565830070358) (lf 7986896979) (lf 7986896979))) (node (node (lf 3691241495) (lf 783718705078321192) (lf 9076734923155465437220) (lf 3691241495)) (node (lf 1126004373065187498) (lf 138546787237918) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 827427) (lf 8855355988668131672116) (lf 827427) (lf 827427)) (node (lf 135805189939383) (lf 1130494775867523092) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88858040197222780681601030) (lf 100060054945846) (lf 8560226107782356140102) (lf 88858040197222780681601030)) (node (lf 127008023044231) (lf 9298059825442386935848) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 9298122883533751631926) (lf 16577781927) (lf 16577781927)) (node (lf 141304359002353) (lf 1130534361642156102) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 6125057699778824273932) (lf 4630814725)) (node (lf 61026049777679) (lf 131954482479188) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 9298077842039919706156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 61030076637231) (lf 1080976068271833164) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 13758472325) (lf 3449251) (lf 1153011674626949142) (lf 13758472325)) (node (lf 11437260579116744491030) (lf 1144009971319816222) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120967241) (lf 9371864819434403758126) (lf 8120967241) (lf 8120967241)) (node (lf 68727329169461) (lf 9372081032898448162936) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 188437) (lf 1080971124227833896) (lf 140749837746214) (lf 188437)) (node (lf 4362592303) (lf 139646433230878) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 963869282746941492) (lf 1990891) (lf 1990891)) (node (lf 141303956299961) (lf 1130517865746268182) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8486285992611741450374) (lf 109962102112320) (lf 1153051262549065832) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 1116985074618368040) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608430249) (lf 112156629106752) (lf 128108608430249) (lf 128108608430249)) (node (lf 3350935) (lf 1130537662727225452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 1153055654421626892) (lf 4764803079)) (node (lf 7583686697) (lf 1144031966183538774) (lf 7583686697) (lf 7583686697)) (node (lf 16174948557) (lf 9150548925446248644652) (lf 16174948557) (lf 16174948557)) (node (lf 1144046262788374702) (lf 117653516222542) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9961593105864873598982) (lf 3539327) (lf 7231871364596804927524) (lf 9961593105864873598982)) (node (lf 9076653869361651925158) (lf 100061195714590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 1080959575597514798) (lf 1728715) (lf 1728715)) (node (lf 1117027414004498612) (lf 1130534357481406472) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 303139) (lf 1116987276527599660) (lf 1071965575314260038) (lf 303139)) (node (lf 614467) (lf 9371720700947792756776) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 100062001102902) (lf 7852564517) (lf 7852564517)) (node (lf 2072827) (lf 140754334023716) (lf 2072827) (lf 2072827))) (node (node (lf 128104447402149) (lf 136350381572160) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 7379481350381815316524) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052578913616040) (lf 138546787287104) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326223) (lf 828744803935240200) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 90119) (lf 3326251) (lf 140749837500424) (lf 90119)) (node (lf 15772016811) (lf 112163272900684) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 7527091331768779194412) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 963880277192065096) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9740205152082650513412) (lf 3211625) (lf 1153029266276384782) (lf 9740205152082650513412)) (node (lf 64324987412517) (lf 918826688060915742) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839052823) (lf 7527091332868290822190) (lf 5839052823) (lf 5839052823)) (node (lf 141303419363537) (lf 1135024762163740756) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161191059) (lf 13087014942) (lf 1153029267752779812) (lf 14161191059)) (node (lf 417835) (lf 112155421147166) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 1080962874132135988) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672231) (lf 1130494775464869902) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 125905424130181) (lf 819754091852234787) (lf 7674737355146901635140) (lf 125905424130181)) (node (lf 1026930679425286276) (lf 900812289283194920) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 100062001217590) (lf 7449927719) (lf 7449927719)) (node (lf 14093884496544902398014) (lf 891820486613844036) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1153049057083326472) (lf 1597587)) (node (lf 1062944631225090188) (lf 13087014990) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 900814488709169196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167084) (lf 1135017065582428232) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1155085) (lf 3457393) (lf 140749837598740) (lf 1155085)) (node (lf 103915996881045) (lf 1080958476085461022) (lf 103915996881045) (lf 103915996881045)) (node (lf 712789) (lf 900815588623450158) (lf 712789) (lf 712789)) (node (lf 16577880275) (lf 9150666042126304673878) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832446984211) (lf 900812289282998307) (lf 9076843009546522525732) (lf 47832446984211)) (node (lf 8389140541) (lf 131948912214046) (lf 8389140541) (lf 8389140541)) (node (lf 843811) (lf 963869282075787316) (lf 843811) (lf 843811)) (node (lf 9150697582724241866934) (lf 1130517865612050452) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88859811120685952352403462) (lf 100066497560630) (lf 9076861042636729712710) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 8855355982071061905448) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 1144014369366736950) (lf 66528037642313) (lf 66528037642313)) (node (lf 1157564759124410608) (lf 1130531063778312272) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 7674584201973245181964) (lf 13221568645)) (node (lf 131404458746023) (lf 138549404860500) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843434573) (lf 94564443078700) (lf 62127843434573) (lf 62127843434573)) (node (lf 110621361578709332567834670) (lf 963882476886474828) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11610988677) (lf 3391869) (lf 1044936278686892054) (lf 11610988677)) (node (lf 101717107957927) (lf 98961281417246) (lf 101717107957927) (lf 101717107957927)) (node (lf 778333) (lf 1080959575597367342) (lf 778333) (lf 778333)) (node (lf 112434528969722038816768052) (lf 1130480481410842632) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 253979) (lf 810742501865848876) (lf 8560226090190170095654) (lf 253979)) (node (lf 4228309023) (lf 1135043453861691422) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 1080962874132398132) (lf 1990819) (lf 1990819)) (node (lf 136905641238713) (lf 1130538756467507222) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2751782949) (lf 10939433024) (lf 1153056760375722092) (lf 2751782949)) (node (lf 7047028805) (lf 8855401018067335692328) (lf 7047028805) (lf 7047028805)) (node (lf 136904835899593) (lf 1144026463994478656) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178761) (lf 140754334613612) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 8781325797102559870990) (lf 2617434119)) (node (lf 7583834157) (lf 136350381572192) (lf 7583834157) (lf 7583834157)) (node (lf 5839167571) (lf 1135001672419639340) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946281) (lf 138546787287118) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9597722761) (lf 94568939094046) (lf 8707610890496253411364) (lf 9597722761)) (node (lf 9076653868811560468630) (lf 1135007169977434142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 9150666020136072118318) (lf 1810525) (lf 1810525)) (node (lf 69827109511283) (lf 1130481581190922252) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1351843) (lf 95668450885678) (lf 1044949475108126800) (lf 1351843)) (node (lf 1663171) (lf 783718700582027304) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1144014369366474806) (lf 15638241477) (lf 15638241477)) (node (lf 2072701) (lf 1130517866820010022) (lf 2072701) (lf 2072701))) (node (node (lf 101716168319113) (lf 139651063988288) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 783720899605282860) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1135024762163740736) (lf 16040960235) (lf 16040960235)) (node (lf 3408159) (lf 7674584199774221926408) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 8707745983091911983112) (lf 1106053)) (node (lf 24741897609229) (lf 112161125564492) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 819749696624312364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 963880277192114248) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11342520453) (lf 3391851) (lf 1153055654555844622) (lf 11342520453)) (node (lf 11363716796102272647188) (lf 92365419511838) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 118211661586583) (lf 819750796135940142) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419314385) (lf 138546787385428) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220629) (lf 136350381572126) (lf 8781541981979301953572) (lf 1220629)) (node (lf 1548459) (lf 1117004865827602462) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 900818887158333492) (lf 8523603999) (lf 8523603999)) (node (lf 136905775440055) (lf 1130517865209397262) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 125906229436549) (lf 107214463991860) (lf 8707800059272789360708) (lf 125906229436549)) (node (lf 98531217821735768226848834) (lf 1144006672785080360) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040927463) (lf 963870381587464246) (lf 16040927463) (lf 16040927463)) (node (lf 141304358887647) (lf 1130533261996294212) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1153051256106614792) (lf 1409359877)) (node (lf 1433647) (lf 138551552344142) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 9150485875051465343020) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007367613317292) (lf 9372081006510169096264) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9887797121270128132100) (lf 3309941) (lf 1153051256911921172) (lf 9887797121270128132100)) (node (lf 9002857885867424759956) (lf 95661806960670) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120885321) (lf 9150485876150976970798) (lf 8120885321) (lf 8120885321)) (node (lf 68727597867123) (lf 1117024657037197408) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 118209782145159) (lf 918841537642201128) (lf 882806693175001126) (lf 118209782145159)) (node (lf 12685058221) (lf 117654187327518) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1135006070466002996) (lf 1925349) (lf 1925349)) (node (lf 66528440393833) (lf 1130537656821645332) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100616656707719) (lf 100066497658934) (lf 8781695128555888640080) (lf 100616656707719)) (node (lf 4899528773) (lf 92365419823144) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 9372080996614564446262) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304157634800) (lf 1130538760359821392) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 9076536751577721241612) (lf 11074183301)) (node (lf 1071952929991475342) (lf 139651063988308) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395977) (lf 963864884029325356) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735783) (lf 1135019264605683788) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1171471) (lf 3506557) (lf 1107986673470193686) (lf 1171471)) (node (lf 135802102669463) (lf 1080962874132037662) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608356753915930) (lf 1080959575597416494) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664576181) (lf 1130493675550572552) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1548429) (lf 900814488306475052) (lf 1153052357631524902) (lf 1548429)) (node (lf 8523341855) (lf 6641602578033813061672) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 9150666023434607001652) (lf 7315726437) (lf 7315726437)) (node (lf 1153058410315284664) (lf 1130511269615927332) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7046766631) (lf 117660831105088) (lf 7046766631) (lf 7046766631)) (node (lf 5436416009) (lf 1134999473396383784) (lf 5436416009) (lf 5436416009)) (node (lf 136905372803241) (lf 131948912164928) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457291) (lf 1130538762775740532) (lf 3457291) (lf 3457291)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 7305649321597894688782) (lf 10134560903)) (node (lf 1369155863667130408) (lf 138551552344160) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 16309182611) (lf 9372062976718496792620) (lf 16309182611) (lf 16309182611)) (node (lf 7584211049) (lf 1117010363385823310) (lf 7584211049) (lf 7584211049))) (node (node (lf 14026924169) (lf 13086752798) (lf 1153012775078117412) (lf 14026924169)) (node (lf 136901614280873) (lf 5637668894) (lf 136901614280873) (lf 136901614280873)) (node (lf 6241820749) (lf 7379517383576880857140) (lf 6241820749) (lf 6241820749)) (node (lf 66528440148023) (lf 138001058463756) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1351717) (lf 107214061338670) (lf 140751448506448) (lf 1351717)) (node (lf 55531042086981) (lf 7527082322370501181480) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 8855337975369133785142) (lf 15906676901) (lf 15906676901)) (node (lf 14020088513050138345532) (lf 1130537658029604902) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 828755251310133384) (lf 109964249645128) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044945627757707400) (lf 810742495222071340) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 139646433230912) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522847) (lf 7231871349203642138632) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 8707754990291166740488) (lf 1597573)) (node (lf 4094009357) (lf 1117004870861127756) (lf 4094009357) (lf 4094009357)) (node (lf 130305886871749) (lf 918828887084367916) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 1135017065582329928) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1138699) (lf 3244397) (lf 7305649324896429572116) (lf 1138699)) (node (lf 99517816152213) (lf 810742494416699422) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951430) (lf 918829986595995694) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153054011731804368) (lf 1144046255204073556) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 98966046916740) (lf 138551552344094) (lf 8560226089090658467876) (lf 98966046916740)) (node (lf 2056383) (lf 117653516173342) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 9371846808334429126708) (lf 843877) (lf 843877)) (node (lf 135805995245751) (lf 1130537656418992142) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412526037914533249156) (lf 1080971125033140276) (lf 1153049061109858372) (lf 8412526037914533249156)) (node (lf 98531217821735768159698950) (lf 7896107275837910876200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577847527) (lf 1135007169977679926) (lf 16577847527) (lf 16577847527)) (node (lf 9445881521099733975230) (lf 140754334285892) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 9002677717688710758412) (lf 2483134469)) (node (lf 7449468967) (lf 10939531348) (lf 7449468967) (lf 7449468967)) (node (lf 52232238784527) (lf 918828887621337132) (lf 52232238784527) (lf 52232238784527)) (node (lf 69826572574767) (lf 1117004865827618892) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13758472331) (lf 3252619) (lf 7305649325995941199894) (lf 13758472331)) (node (lf 1499191) (lf 963865983540641822) (lf 1499191) (lf 1499191)) (node (lf 8120967253) (lf 918829987938271278) (lf 8120967253) (lf 8120967253)) (node (lf 68727597867093) (lf 1144050653250650208) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 963870385950048390) (lf 963877533915988008) (lf 1062950678270148646) (lf 963870385950048390)) (node (lf 16980091053) (lf 1144031961552699422) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 1080962874132299828) (lf 1925351) (lf 1925351)) (node (lf 141303956300021) (lf 1130494776001740822) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 127005875364007) (lf 1116992771199516707) (lf 1153052360450097232) (lf 127005875364007)) (node (lf 57729796874311) (lf 1144006672785195048) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404873) (lf 1135017065582231616) (lf 132506789404873) (lf 132506789404873)) (node (lf 3219847) (lf 1130537662458789992) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3408207) (lf 140749837533196) (lf 1105927)) (node (lf 3154485289) (lf 1080981571400237142) (lf 3154485289) (lf 3154485289)) (node (lf 12396716473473078771784) (lf 1135001672419541036) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140203773452463) (lf 9372026965513663807564) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 43433863667727) (lf 3408255) (lf 1153049058022850582) (lf 43433863667727)) (node (lf 105015642742935) (lf 100059853537310) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 963865984212058158) (lf 2056413) (lf 2056413)) (node (lf 139104664461493) (lf 1130512367248523272) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960965571011592206) (lf 94568939520044) (lf 140750643200068) (lf 10551960965571011592206)) (node (lf 139650796011694) (lf 774711500521963560) (lf 139650796011694) (lf 139650796011694)) (node (lf 7852630117) (lf 900819985864589366) (lf 7852630117) (lf 7852630117)) (node (lf 2056315) (lf 1130533259848810532) (lf 2056315) (lf 2056315))) (node (node (lf 57727112224777) (lf 131948912050211) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 9372026945722454507560) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063144) (lf 117653516222528) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162383) (lf 6051171642093026263048) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 8781388847497343172622) (lf 11208351879)) (node (lf 12282405043) (lf 1135043456478969976) (lf 12282405043) (lf 12282405043)) (node (lf 6241820693) (lf 810743595673223214) (lf 6241820693) (lf 6241820693)) (node (lf 7584194641) (lf 138546787385422) (lf 7584194641) (lf 7584194641))) (node (node (lf 1712269) (lf 5235040286) (lf 1044936279626416164) (lf 1712269)) (node (lf 136351858475176) (lf 136347495432222) (lf 136351858475176) (lf 136351858475176)) (node (lf 1810637) (lf 819754094670823476) (lf 1810637) (lf 1810637)) (node (lf 69826975031351) (lf 1130531059214909452) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274378863047984037892) (lf 107214061436974) (lf 1108015263054217324) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 819747495453573160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 918834385179476022) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304224653501) (lf 138001998348358) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1044936279962468488) (lf 963880277192015907) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7181279307) (lf 810742496564248620) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930637) (lf 1144050653250650176) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309861) (lf 882806691161735176) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 1071957875511640072) (lf 90117)) (node (lf 11611234443) (lf 109964249792584) (lf 11611234443) (lf 11611234443)) (node (lf 1053954476615417994) (lf 9297969755648862617644) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 9150503904843137646664) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7305658333200028598407) (lf 3309923) (lf 1098979473678565390) (lf 7305658333200028598407)) (node (lf 16308920467) (lf 783718697226534942) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726246480931749908) (lf 9297969756748374245422) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107217) (lf 117654187327572) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5570224147) (lf 117660831105054) (lf 7674728330355460833316) (lf 5570224147)) (node (lf 1007677) (lf 963880277192015902) (lf 1007677) (lf 1007677)) (node (lf 8523620447) (lf 98961281515572) (lf 8523620447) (lf 8523620447)) (node (lf 140204444672243) (lf 140754333827084) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 125905692598437) (lf 1116999921649516590) (lf 1108019661100728436) (lf 125905692598437)) (node (lf 1026932878649893058) (lf 8855256902879259574312) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274535) (lf 9371864823832450269238) (lf 7047274535) (lf 7047274535)) (node (lf 9335178535360133824700) (lf 138005085356148) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1204363) (lf 3359035) (lf 9002947931467330224136) (lf 1204363)) (node (lf 130303739076749) (lf 117660831105102) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 1080958476085624876) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 9298122893429356281928) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476787339) (lf 3285391) (lf 828753600833699860) (lf 11476787339)) (node (lf 101716973625493) (lf 94563637493790) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1135002771931004974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896691) (lf 1117010363385905238) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838725143) (lf 783718698635870248) (lf 1153035864822644772) (lf 5838725143)) (node (lf 1548349) (lf 139646433083422) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 9150503893848021368884) (lf 876647) (lf 876647)) (node (lf 9372063017957968363734) (lf 138001058529300) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88859811120685952419553314) (lf 107214598045750) (lf 1153035867104346182) (lf 88859811120685952419553314)) (node (lf 1035945575462789314) (lf 9371846801737359360040) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 1080963973644025910) (lf 15503777959) (lf 15503777959)) (node (lf 141304358969585) (lf 1130537660177088582) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 828752500785184780) (lf 9463472261)) (node (lf 91277957943849737030778894) (lf 136350381572180) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 9371864818334892130348) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 1117004865827668044) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1417357) (lf 3187075) (lf 8781397859094644441110) (lf 1417357)) (node (lf 11437512784544503578662) (lf 819754091852234782) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 794697) (lf 95663149400110) (lf 794697) (lf 794697)) (node (lf 112434676557187077582389332) (lf 137997836312584) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 188425) (lf 1116999921246863400) (lf 7305793449980110340134) (lf 188425)) (node (lf 4362592287) (lf 1117024657037197342) (lf 4362592287) (lf 4362592287)) (node (lf 1925315) (lf 8855401024664405458996) (lf 1925315) (lf 1925315)) (node (lf 136905775456441) (lf 1130531059885998102) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8486322021408760414342) (lf 109964249595968) (lf 9076870070726705397868) (lf 8486322021408760414342)) (node (lf 5436416069) (lf 1134999473396285480) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803301) (lf 1080976068271767616) (lf 136905372803301) (lf 136905372803301)) (node (lf 3482023) (lf 1108015258624950299) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543626759) (lf 3195219) (lf 6051198666989325418510) (lf 1543626759)) (node (lf 7583834159) (lf 131952334995552) (lf 7583834159) (lf 7583834159)) (node (lf 16174948553) (lf 9298122878036193493036) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788341934) (lf 6443139150) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11745222795) (lf 13086867491) (lf 7305658340891777351716) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 963870381587218462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 1116988373153349678) (lf 2056403) (lf 2056403)) (node (lf 1135041812513980596) (lf 1130537656016338952) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 319523) (lf 1116999921515298860) (lf 1098987173078532166) (lf 319523)) (node (lf 680003) (lf 7379481348182792060968) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1080963973643763766) (lf 6778560549) (lf 6778560549)) (node (lf 2089211) (lf 138001058676774) (lf 2089211) (lf 2089211))) (node (node (lf 101716168335497) (lf 136347495456832) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035269) (lf 783720898397323308) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 139646433132608) (lf 1925227) (lf 1925227)) (node (lf 3227927) (lf 8707538817509052563464) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286727) (lf 3457327) (lf 7305793433487435923464) (lf 286727)) (node (lf 8633859947400709554314) (lf 112155823800387) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 819749695416352812) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 109957605867592) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11342520455) (lf 3228009) (lf 1153035863346249742) (lf 11342520455)) (node (lf 64324987297813) (lf 92364211552286) (lf 64324987297813) (lf 64324987297813)) (node (lf 7986667543) (lf 819750794927980590) (lf 7986667543) (lf 7986667543)) (node (lf 141303419347177) (lf 1144031961552699476) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013723795) (lf 131952334995486) (lf 7674737337554715590692) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 112155823800350) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 1116991671687970868) (lf 6376054815) (lf 6376054815)) (node (lf 140204444672215) (lf 138001058480142) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99517413499013) (lf 107214463828020) (lf 8560181070686570725444) (lf 99517413499013)) (node (lf 1026932878448541828) (lf 92364211748904) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798663) (lf 1116992771199713334) (lf 7986798663) (lf 7986798663)) (node (lf 14093884496544365527102) (lf 1130512371275055172) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 8781713103371979554824) (lf 7158066364012550996100)) (node (lf 1062952877763674252) (lf 131954482479182) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707800064226900869260) (lf 900814489111822380) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855504637150434525356) (lf 1144024264971386952) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42334217674757) (lf 3482023) (lf 9002947938064399990804) (lf 42334217674757)) (node (lf 134702322458773) (lf 1116987273641295902) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510272585) (lf 7896107279136445759534) (lf 6510272585) (lf 6510272585)) (node (lf 16577880243) (lf 9298239994716249522262) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 900812295390167080) (lf 1153049058962374692) (lf 47832447049751)) (node (lf 4094074925) (lf 136347495596062) (lf 4094074925) (lf 4094074925)) (node (lf 942115) (lf 98962489589812) (lf 942115) (lf 942115)) (node (lf 9372063017957162926262) (lf 1130531059751780372) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 100617059377319) (lf 107214598209590) (lf 1153051260267364422) (lf 100617059377319)) (node (lf 1035945575395639430) (lf 9150503887250951602216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820872) (lf 9298239977124063477814) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304291885304) (lf 1130533262801600592) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 8560027917512914272268) (lf 10000375941)) (node (lf 131403384938639) (lf 138546787287107) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412361) (lf 1080958476085739564) (lf 53331750412361) (lf 53331750412361)) (node (lf 110620845065368920025317422) (lf 8855401037858544992332) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13758472325) (lf 3416479) (lf 1062950677196406806) (lf 13758472325)) (node (lf 105015777091751) (lf 98961684070430) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 1116988373153202222) (lf 761931) (lf 761931)) (node (lf 112434676557187076642734132) (lf 1130481580922486792) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1220749) (lf 819749701120606252) (lf 1153035864956862502) (lf 1220749)) (node (lf 8523341879) (lf 1144050653250650142) (lf 8523341879) (lf 8523341879)) (node (lf 1597603) (lf 1116991671688233012) (lf 1597603) (lf 1597603)) (node (lf 141303956185273) (lf 140754333909014) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 22542605918217) (lf 5637693504) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899512329) (lf 9150548923247225389096) (lf 4899512329) (lf 4899512329)) (node (lf 136904835899561) (lf 5637783616) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211529) (lf 1130537662861443182) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3473755) (lf 6125057700878335901710) (lf 4764917767)) (node (lf 7583834153) (lf 136347495694403) (lf 7583834153) (lf 7583834153)) (node (lf 102158438002440724053245970) (lf 1144008871808598060) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946257) (lf 139646433132622) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171597) (lf 95668450738206) (lf 8781397866791225835556) (lf 1171597)) (node (lf 101717107974313) (lf 1144014369366392862) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321749) (lf 9372026949020989390894) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511271) (lf 1130484879725854732) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1368227) (lf 900815593925050414) (lf 1062963873617641552) (lf 1368227)) (node (lf 1728707) (lf 8855220874082240544808) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 900819986669961270) (lf 15638241445) (lf 15638241445)) (node (lf 14020088513050675347548) (lf 1130531060959739942) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 128105521160357) (lf 918844286085726280) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044949476249747652) (lf 8855220876281263800364) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726059) (lf 131948912312384) (lf 15906726059) (lf 15906726059)) (node (lf 3440927) (lf 8707601867903835865096) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3195187) (lf 1153029265873731592) (lf 1138821)) (node (lf 4094009381) (lf 112156629106755) (lf 4094009381) (lf 4094009381)) (node (lf 100344237589254090412032012) (lf 9150404810258172526636) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091621) (lf 109957605916744) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13490004101) (lf 3457387) (lf 6125057704176870785044) (lf 13490004101)) (node (lf 11363716799950764670996) (lf 1080956277062172702) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804653068487) (lf 9150404811357684154414) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153054011731837160) (lf 139646433230932) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5704687637) (lf 136347495456798) (lf 9002902910864219226148) (lf 5704687637)) (node (lf 2056381) (lf 1135019264605519902) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 7896107282434980642868) (lf 17114587351) (lf 17114587351)) (node (lf 136905775308983) (lf 1130531059349127182) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6641602578041397330052) (lf 98966986031156) (lf 8781587035567761784900) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 7527172394363048755240) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577798375) (lf 100062001266742) (lf 16577798375) (lf 16577798375)) (node (lf 141304358887615) (lf 1130534361507938372) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 1153055654153191432) (lf 2483101701)) (node (lf 3154468903) (lf 139651063988302) (lf 3154468903) (lf 3154468903)) (node (lf 44535523139655) (lf 9298059827641410191404) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 112155823816780) (lf 1957999) (lf 1957999))) (node (node (lf 1207006484530044932) (lf 3342709) (lf 6125057705276382412822) (lf 1207006484530044932)) (node (lf 9002839869819446395028) (lf 918829986595848222) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 712777) (lf 9371846805035894243374) (lf 712777) (lf 712777)) (node (lf 66528306159701) (lf 1135039055815114848) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 100065692762246) (lf 107213658636328) (lf 891813892429758502) (lf 100065692762246)) (node (lf 1548469) (lf 1080981565829988382) (lf 1548469) (lf 1548469)) (node (lf 1990885) (lf 1144013269854961716) (lf 1990885) (lf 1990885)) (node (lf 8121147509) (lf 1130538756333289492) (lf 8121147509) (lf 8121147509))) (node (node (lf 127005875314855) (lf 100062001127478) (lf 8781713142954398154832) (lf 127005875314855)) (node (lf 57729259987013) (lf 1080956277062484008) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487591464) (lf 109956800512064) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162371) (lf 140754334384208) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 891813890684928012) (lf 13221666949)) (node (lf 1071961176664260750) (lf 117654187327555) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843418185) (lf 94564443127852) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058031) (lf 1144026463994642508) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 25840603750411) (lf 3539325) (lf 140749837615126) (lf 25840603750411)) (node (lf 100617327796375) (lf 1116991671687872542) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 1116988373153251374) (lf 1827037) (lf 1827037)) (node (lf 139104933028069) (lf 1130494775062216712) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1810573) (lf 918828892922937388) (lf 891820490707484740) (lf 1810573)) (node (lf 12819292335) (lf 7379472340983537303592) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 9372026952319524274228) (lf 7852597349) (lf 7852597349)) (node (lf 1121531563521933496) (lf 1130512369127571492) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57727112241161) (lf 10939531328) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 1144006672785342504) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789159081) (lf 136347495546944) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178765) (lf 140754334679156) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 7674584203072756809742) (lf 11208302727)) (node (lf 1466419) (lf 139646433230915) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 6715425586424339398702) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584211025) (lf 1135024762163740750) (lf 7584211025) (lf 7584211025))) (node (node (lf 1712271) (lf 109962102112286) (lf 882806693040783396) (lf 1712271)) (node (lf 101717040857256) (lf 117653516058654) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389369941) (lf 7527091336166825705524) (lf 8389369941) (lf 8389369941)) (node (lf 69826975260727) (lf 1130511268005314572) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 29140078370853) (lf 963877534318641198) (lf 1099005864776204392) (lf 29140078370853)) (node (lf 46734412128261) (lf 810740297540993064) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 9150485880549023481910) (lf 16443547845) (lf 16443547845)) (node (lf 114852565098911132447113276) (lf 1130538757541249062) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1044936279962468516) (lf 109962102210632) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044949476249747592) (lf 7379508371979579588652) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941613) (lf 1117024657037197376) (lf 1941613) (lf 1941613)) (node (lf 3178789) (lf 8560036922513145774088) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 9002902895471056437256) (lf 1138823)) (node (lf 7315234829) (lf 1135019269370642508) (lf 7315234829) (lf 7315234829)) (node (lf 112713566560397) (lf 94563235004460) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091565) (lf 1144024264971288648) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1006739467) (lf 3309933) (lf 7674584206371291693076) (lf 1006739467)) (node (lf 134702322573477) (lf 819749693805658142) (lf 134702322573477) (lf 134702322573477)) (node (lf 999917328870719638) (lf 95663149285422) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153054011597586640) (lf 1135043453861691476) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1237015) (lf 139648916504606) (lf 8707800041680603316260) (lf 1237015)) (node (lf 1466539) (lf 6443089950) (lf 1466539) (lf 1466539)) (node (lf 876645) (lf 918833285265195060) (lf 876645) (lf 876645)) (node (lf 140204310323415) (lf 1130538755930636302) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412526040113556504708) (lf 1116991674574110772) (lf 9076861041537218084932) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 900812290893873192) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 1144014369366638646) (lf 16040911047) (lf 16040911047)) (node (lf 9445881521099197104318) (lf 1130517868967493702) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 6051207673089068548108) (lf 4630618117)) (node (lf 7449468943) (lf 6443139139) (lf 7449468943) (lf 7449468943)) (node (lf 61028331806735) (lf 918828888426643500) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856700463) (lf 1144026463994495052) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13758472331) (lf 3277175) (lf 7674584207470803320854) (lf 13758472331)) (node (lf 30239992635415) (lf 95663954444318) (lf 30239992635415) (lf 30239992635415)) (node (lf 794709) (lf 8855355985369596788782) (lf 794709) (lf 794709)) (node (lf 68727597867061) (lf 1144052852273938528) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117659959222406) (lf 92369916264488) (lf 1071957877524906022) (lf 117659959222406)) (node (lf 2072765) (lf 131948912312350) (lf 2072765) (lf 2072765)) (node (lf 1990887) (lf 1116991671688134708) (lf 1990887) (lf 1990887)) (node (lf 136905775554793) (lf 138001058545686) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 127005875298439) (lf 1116992774085738550) (lf 1153055658985029712) (lf 127005875298439)) (node (lf 44535120453641) (lf 963862685006069800) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404841) (lf 1144024264971190336) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293443) (lf 1130538761970434152) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 1153029266142167052) (lf 1006706695)) (node (lf 4362461229) (lf 1117010363385823299) (lf 4362461229) (lf 4362461229)) (node (lf 12396716473473078755400) (lf 1144008871808499756) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1144046262788374758) (lf 9298276018015710412876) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9961448981879698046982) (lf 3441023) (lf 9076861016248450646038) (lf 9961448981879698046982)) (node (lf 135802505322663) (lf 900819985864507422) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827027) (lf 8855401021365870575662) (lf 1827027) (lf 1827027)) (node (lf 1135043461982863588) (lf 1130517864806744072) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10551960982613777399830) (lf 94564442988588) (lf 936857586492899398) (lf 10551960982613777399830)) (node (lf 175926223028284) (lf 7895981175048344272936) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693637) (lf 918834384642506806) (lf 7315693637) (lf 7315693637)) (node (lf 1024123) (lf 1130534359360454692) (lf 1024123) (lf 1024123))) (node (node (lf 7046766601) (lf 131952334995520) (lf 7046766601) (lf 7046766601)) (node (lf 110514274869385) (lf 9372062974519473537064) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855486620552901755048) (lf 6443139136) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211535) (lf 8707502788712033533960) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 9002749776382260445198) (lf 13355835527)) (node (lf 12148170899) (lf 1135043458626453624) (lf 12148170899) (lf 12148170899)) (node (lf 7852433477) (lf 810743596075876398) (lf 7852433477) (lf 7852433477)) (node (lf 7584161873) (lf 139646433230926) (lf 7584161873) (lf 7584161873))) (node (node (lf 1712265) (lf 13086867486) (lf 1062950678135930916) (lf 1712265)) (node (lf 136351858458792) (lf 138546787123230) (lf 136351858458792) (lf 136351858458792)) (node (lf 2072797) (lf 9150404814656219037748) (lf 2072797) (lf 2072797)) (node (lf 113039213253971786519593046) (lf 1130533258238197772) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 88255274414891845003001860) (lf 1080959575597105187) (lf 140753327554668) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 7379517376979811090472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 918834385984782390) (lf 1892455) (lf 1892455)) (node (lf 9445872513900345131228) (lf 138002669437008) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1044936279962452104) (lf 963880282359513160) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7181295691) (lf 7896017206044386557996) (lf 7181295691) (lf 7181295691)) (node (lf 68727060930605) (lf 1144052852273938496) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326245) (lf 891813890416492552) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 1098979473275912200) (lf 286725)) (node (lf 15772000427) (lf 1117002669690388552) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 9371756731943835041836) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 9371864833728054919240) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1122313) (lf 3342691) (lf 140749837549582) (lf 1122313)) (node (lf 8929043885775664726162) (lf 819747494782369822) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 9371756733043346669614) (lf 1761367) (lf 1761367)) (node (lf 141303419363561) (lf 1080981565829988436) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10134659219) (lf 10939531294) (lf 8560172045895129923620) (lf 10134659219)) (node (lf 516147) (lf 109957605818398) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 98961684168756) (lf 6510338079) (lf 6510338079)) (node (lf 136905775538391) (lf 1130485979371716622) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 99517145063557) (lf 1144009973803499566) (lf 140753864425588) (lf 99517145063557)) (node (lf 918844288368394372) (lf 9150404808059149271080) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986864231) (lf 100061195911222) (lf 7986864231) (lf 7986864231)) (node (lf 2089087) (lf 138005219573878) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3391803) (lf 1153035862943596552) (lf 1597579)) (node (lf 846771849111306380) (lf 10939531342) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886822541) (lf 1144008871808335916) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 9371909869724328706120) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624270987) (lf 3309935) (lf 1098979474081218580) (lf 13624270987)) (node (lf 134702591025317) (lf 963864884028997662) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510272597) (lf 7527172397661583638574) (lf 6510272597) (lf 6510272597)) (node (lf 16443662547) (lf 1135024762163822678) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 819747494782369827) (lf 8707908128071660404772) (lf 5838921751)) (node (lf 4362575925) (lf 117653516222494) (lf 4362575925) (lf 4362575925)) (node (lf 942183) (lf 9298077846437966217268) (lf 942183) (lf 942183)) (node (lf 9372063017957968363702) (lf 1130511268542185492) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88859811084653856798556166) (lf 900819991971561526) (lf 8707908146763358076998) (lf 88859811084653856798556166)) (node (lf 963880284776317062) (lf 918826688598081576) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266164902) (lf 1116992771199860790) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224751857) (lf 1130538759688732742) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 7231862344203410636812) (lf 10000343173)) (node (lf 96218744414351) (lf 136347495596099) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523156041) (lf 94563637772332) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438291503) (lf 1135019264605585484) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1679501) (lf 3219847) (lf 891813891356016662) (lf 1679501)) (node (lf 11437512784544503578646) (lf 98960341893150) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 991329) (lf 963865983540903982) (lf 991329) (lf 991329)) (node (lf 112434676557187077582389300) (lf 138004279394331) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 172041) (lf 1135014319756378152) (lf 7674728331454972461094) (lf 172041)) (node (lf 8523358271) (lf 1135039055815114782) (lf 8523358271) (lf 8523358271)) (node (lf 1925283) (lf 9150548929844295155764) (lf 1925283) (lf 1925283)) (node (lf 141303956283625) (lf 1130533258909286422) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8486322024707295297670) (lf 5235040320) (lf 9076897092324469669996) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 1144006672785244200) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 1117004865827602496) (lf 132506789388489) (lf 132506789388489)) (node (lf 3547567) (lf 1108015258960576620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3375445) (lf 6051207674188580175886) (lf 2617368583)) (node (lf 4362444841) (lf 131948912312387) (lf 4362444841) (lf 4362444841)) (node (lf 131955422757064) (lf 1080958476085887020) (lf 131955422757064) (lf 131955422757064)) (node (lf 1144045712696983726) (lf 131948912214094) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745222791) (lf 13086916643) (lf 7674593222366639472676) (lf 11745222791)) (node (lf 9076626847213796245654) (lf 100062001020958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 1135002771931267118) (lf 2056395) (lf 2056395)) (node (lf 1135043461982748852) (lf 1130538755527983112) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 352291) (lf 1135001675037114412) (lf 1107994372333289542) (lf 352291)) (node (lf 1614019) (lf 783718699374067752) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1116992771199598646) (lf 15906709733) (lf 15906709733)) (node (lf 2056435) (lf 1130511269750145062) (lf 2056435) (lf 2056435))) (node (node (lf 128105521160359) (lf 136352529055808) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455598217) (lf 783720898799976492) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 117654187327552) (lf 7449976939) (lf 7449976939)) (node (lf 3424537) (lf 828752500516749320) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548871) (lf 3178801) (lf 7674728314962298044424) (lf 548871)) (node (lf 1417261) (lf 112163272949836) (lf 1417261) (lf 1417261)) (node (lf 59929625468997) (lf 819749695819005996) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127639757) (lf 1080973869248528456) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13490004103) (lf 3309929) (lf 9076861011850404134926) (lf 13490004103)) (node (lf 11363464594523139899412) (lf 92364614205470) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 65427317907527) (lf 819750795330633774) (lf 65427317907527) (lf 65427317907527)) (node (lf 132507057856721) (lf 131948912312404) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161207443) (lf 131948912074782) (lf 8560181053094384680996) (lf 14161207443)) (node (lf 1564861) (lf 112156629106718) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 1135006070465888308) (lf 8523604047) (lf 8523604047)) (node (lf 140204444672183) (lf 1130511268139532302) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 125906229502117) (lf 107214463942708) (lf 1153030369411907652) (lf 125906229502117)) (node (lf 1630279) (lf 92364614402088) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1135007169977630774) (lf 7986798631) (lf 7986798631)) (node (lf 115457101795695841518534718) (lf 1130517868833275972) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1089541) (lf 3408193) (lf 9003074032256896827400) (lf 1089541)) (node (lf 8707709974640019669132) (lf 136350381572174) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 7896107278036934131756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368015970476) (lf 9372026963314640552008) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1206988890263601156) (lf 3195253) (lf 9003074038853966594068) (lf 1206988890263601156)) (node (lf 6936804533563976614036) (lf 1135001672419213342) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120967255) (lf 900815589428756526) (lf 8120967255) (lf 8120967255)) (node (lf 9224480056519836713138) (lf 9372026971011221946454) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517546408279781031942) (lf 900827139132686376) (lf 9076861023945032040484) (lf 84023517546408279781031942)) (node (lf 8389107765) (lf 138546787287070) (lf 8389107765) (lf 8389107765)) (node (lf 106994141370981130044981282) (lf 1080962874132250676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9372058511608756486326) (lf 1130533258775068692) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 96218610196615) (lf 963877534855512118) (lf 1153055658313941062) (lf 96218610196615)) (node (lf 1646665) (lf 9298077839840896450600) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820840) (lf 9298276005921082507318) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304291885296) (lf 1130534362313244752) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 8781388846397831544844) (lf 11074117765)) (node (lf 855780147877691534) (lf 138551552344148) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843434569) (lf 1116987273641574444) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735787) (lf 1080976068271931468) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112711552835717) (lf 3441021) (lf 1071957876451164182) (lf 112711552835717)) (node (lf 101717107859607) (lf 963869282075574302) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007711) (lf 963865983540953134) (lf 1007711) (lf 1007711)) (node (lf 139104933028083) (lf 1130484879457419272) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1548437) (lf 94568939257900) (lf 1153049059096592422) (lf 1548437)) (node (lf 4228243487) (lf 1144052852273938462) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 1135006070466150452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153058410315284712) (lf 1130494776941264932) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 57727112241189) (lf 13086916672) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 9298122875837170237480) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 117653516173376) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293449) (lf 1130538762373087342) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 828752500919402510) (lf 4765048839)) (node (lf 11216124835161132335144) (lf 136352529055840) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 16309215443) (lf 9150666019036560490540) (lf 16309215443) (lf 16309215443)) (node (lf 7584211053) (lf 117654187327566) (lf 7584211053) (lf 7584211053))) (node (node (lf 14026924173) (lf 107214597963806) (lf 9002758795676143108132) (lf 14026924173)) (node (lf 136901614297269) (lf 112155286831134) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321741) (lf 9298276001523035996206) (lf 6510321741) (lf 6510321741)) (node (lf 69827109511255) (lf 1130493675819008012) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1400995) (lf 900827139535339566) (lf 1098992670636671056) (lf 1400995)) (node (lf 1613893) (lf 9371729708147047514152) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 7896107283534492270646) (lf 16443613413) (lf 16443613413)) (node (lf 14020088513050675347516) (lf 1130533259983028262) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 128104447385737) (lf 918844288233209928) (lf 128104447385737) (lf 128104447385737)) (node (lf 936859236700815496) (lf 9371729710346070769708) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943819) (lf 136347495694400) (lf 16040943819) (lf 16040943819)) (node (lf 3473695) (lf 1153011673687425032) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 7674737322161552801800) (lf 1204357)) (node (lf 3020201997) (lf 112163273048140) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114947084) (lf 9297978762848117375020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 1080973869248577608) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13490266249) (lf 3178861) (lf 828752501322055700) (lf 13490266249)) (node (lf 101716973740197) (lf 1134999473395925022) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 9297978763947629002798) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367919587536) (lf 1117024657037197396) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12147925139) (lf 136352529055774) (lf 9076689887159191650340) (lf 12147925139)) (node (lf 1564851) (lf 1144026463994478622) (lf 1564851) (lf 1564851)) (node (lf 17047478486) (lf 900818887963639860) (lf 17047478486) (lf 17047478486)) (node (lf 140204310421719) (lf 1130533258372415502) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412526040113757855906) (lf 98962489499700) (lf 9076734940747651481668) (lf 8412526040113757855906)) (node (lf 98531217785703672605851654) (lf 900812289685913640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 1080963973643927606) (lf 15638257863) (lf 15638257863)) (node (lf 9445881521099734106334) (lf 1130537660042870852) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 6051171644292049518604) (lf 4630585349)) (node (lf 3154468879) (lf 117653516222531) (lf 3154468879) (lf 3154468879)) (node (lf 61028331806791) (lf 9371846803936382615596) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574827) (lf 112156629123148) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155211) (lf 3162487) (lf 828752501456273430) (lf 1155211)) (node (lf 9002857884217955877012) (lf 95662746484766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 991319) (lf 918829987132964910) (lf 991319) (lf 991319)) (node (lf 68727329415253) (lf 1144046255204073568) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117657878806662) (lf 92369916166184) (lf 936849888703545382) (lf 117657878806662)) (node (lf 16980091061) (lf 1117010363385823262) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 963869282075836468) (lf 1876163) (lf 1876163)) (node (lf 8121147497) (lf 140754333892628) (lf 8121147497) (lf 8121147497))) (node (node (lf 127004935774343) (lf 107214598307894) (lf 9076861048134287851600) (lf 127004935774343)) (node (lf 40136939708425) (lf 1116985074618318888) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205353373736) (lf 963880277192015936) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3187075) (lf 1130533264412213352) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 1062950676525318156) (lf 13221798021)) (node (lf 1071961176664227982) (lf 117660831187030) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192781) (lf 1080958476085788716) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735727) (lf 9150666036628746534988) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 43432789794827) (lf 3359103) (lf 7674728322658879438870) (lf 43432789794827)) (node (lf 135801968418983) (lf 1135006070465789982) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 1135002771931168814) (lf 1810643) (lf 1810643)) (node (lf 139104933028021) (lf 138001058430984) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120958896734348) (lf 107213927120940) (lf 936856486981271620) (lf 120958896734348)) (node (lf 17114325175) (lf 7527046293573482151976) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 9298276004821570879540) (lf 7047258181) (lf 7047258181)) (node (lf 1153058410315186360) (lf 1130517866685792292) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2751766537) (lf 6442999872) (lf 2751766537) (lf 2751766537)) (node (lf 7047028745) (lf 9150666016837537234984) (lf 7047028745) (lf 7047028745)) (node (lf 136904835670185) (lf 138546787237952) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195149) (lf 140754334695542) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 8560027918612425900046) (lf 13355786375)) (node (lf 3691421747) (lf 139651063988320) (lf 3691421747) (lf 3691421747)) (node (lf 64327135158293) (lf 810743594733699118) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129722695761) (lf 131948912312398) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155209) (lf 109955995164702) (lf 891813892295540772) (lf 1155209)) (node (lf 136351858475188) (lf 6442975262) (lf 136351858475188) (lf 136351858475188)) (node (lf 8389369933) (lf 819754093462863924) (lf 8389369933) (lf 8389369933)) (node (lf 65428660084791) (lf 1130512367516958732) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 29140078338053) (lf 95663954444323) (lf 1108013064030961768) (lf 29140078338053)) (node (lf 97926681115943860034904130) (lf 810740298346299432) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547813) (lf 9371846809433940754486) (lf 16443547813) (lf 16443547813)) (node (lf 141304224719085) (lf 140754334040102) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1044928033423917192) (lf 109956800512067) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044949476249731208) (lf 7527082324569524437036) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727060930667) (lf 1135039055815114816) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195173) (lf 8707610875103090622472) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1153030365385375752) (lf 1204359)) (node (lf 59926403915789) (lf 1144026468625399884) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 94563637657644) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 963880277863219272) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 80396297311661228071944203) (lf 3162479) (lf 8560027921910960783380) (lf 80396297311661228071944203)) (node (lf 134702322573461) (lf 94562295316510) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951382) (lf 95663954591790) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1990771) (lf 1144050653250650196) (lf 1990771) (lf 1990771))) (node (node (lf 2080563219) (lf 139651063988254) (lf 8781587017975575740452) (lf 2080563219)) (node (lf 2056371) (lf 131948912164894) (lf 2056371) (lf 2056371)) (node (lf 942181) (lf 918833285667848244) (lf 942181) (lf 942181)) (node (lf 140204310323383) (lf 140754333843470) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368103) (lf 1135006073083625524) (lf 1153051260133146692) (lf 1368103)) (node (lf 118210990497927) (lf 8855337967672552390696) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 963870382258569270) (lf 16040911015) (lf 16040911015)) (node (lf 9408965512754617893054) (lf 1130531063107223622) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 828744804203675660) (lf 2483200005)) (node (lf 25841409253391) (lf 13087014996) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197523471) (lf 8855355984270085161004) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438324303) (lf 963882476215369804) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155205) (lf 3309943) (lf 8560027923010472411158) (lf 1155205)) (node (lf 34638307581975) (lf 1116988373152940062) (lf 34638307581975) (lf 34638307581975)) (node (lf 696393) (lf 9150503890549486485550) (lf 696393) (lf 696393)) (node (lf 66528305913909) (lf 9298276037806919712880) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 963870385950048390) (lf 107213658783784) (lf 1098979475289178150) (lf 963870385950048390)) (node (lf 1564735) (lf 136347495694366) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 1135006070466052148) (lf 1892547) (lf 1892547)) (node (lf 136905775554745) (lf 1130511268676403222) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6715398561535624495238) (lf 1135007169977434147) (lf 8781713156148537688168) (lf 6715398561535624495238)) (node (lf 7047028807) (lf 92365419872296) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 112155421147200) (lf 136904835915977) (lf 136904835915977)) (node (lf 3318163) (lf 140754334580840) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 3178833) (lf 1153049057351761932) (lf 1543577607)) (node (lf 7583686701) (lf 1117010368419266646) (lf 7583686701) (lf 7583686701)) (node (lf 132505178579145) (lf 963864884700430380) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017710) (lf 9372062994310682837068) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9961593097067773902854) (lf 3473791) (lf 1153051257046138902) (lf 9961593097067773902854)) (node (lf 135801968320663) (lf 918834384642424862) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 9150548926545760272430) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618513076) (lf 1130531058946473992) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10551960982613777399822) (lf 107213927219244) (lf 1044943977549987910) (lf 10551960982613777399822)) (node (lf 565315) (lf 774711501327269928) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 100060793143350) (lf 7315693605) (lf 7315693605)) (node (lf 1040507) (lf 1130537657895387172) (lf 1040507) (lf 1040507))) (node (node (lf 101716168335525) (lf 131948912074816) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 9372080988917983051816) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150634525732254580904) (lf 131948912214080) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244303) (lf 9002650693891923230728) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 9076536752677232869390) (lf 11208417415)) (node (lf 16308936883) (lf 1144050655733727352) (lf 16308936883) (lf 16308936883)) (node (lf 5704818709) (lf 7896017207143898185774) (lf 5704818709) (lf 5704818709)) (node (lf 13577312605488510992464) (lf 1117024657037197390) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114358739894408) (lf 5637431326) (lf 1071957877390688292) (lf 114358739894408)) (node (lf 516157) (lf 139646432968734) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 9297978767246163886132) (lf 1826911) (lf 1826911)) (node (lf 113039213253971786519461942) (lf 1130534357749841932) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 88255274414894044026257412) (lf 1080959579020197934) (lf 1099009163311087726) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 819747496393097256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 8855355989767643299894) (lf 7449944167) (lf 7449944167)) (node (lf 9445872513900345131196) (lf 138004280049768) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3154485291) (lf 963880284506996808) (lf 3154485291) (lf 3154485291)) (node (lf 5302214667) (lf 810742497369554988) (lf 5302214667) (lf 5302214667)) (node (lf 62129722466349) (lf 918844280381472840) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162407) (lf 936849886690279432) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 1107986672530669576) (lf 548869)) (node (lf 11745452171) (lf 1144024267454660680) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 819749694476828716) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 109956800561224) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 4899282953) (lf 3178857) (lf 7674728318260832927758) (lf 4899282953)) (node (lf 1482805) (lf 900812289282998302) (lf 1482805) (lf 1482805)) (node (lf 7986667591) (lf 819750793988456494) (lf 7986667591) (lf 7986667591)) (node (lf 132507192074449) (lf 1117010363385823316) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 6442999838) (lf 9076680879959936892964) (lf 12013707411)) (node (lf 1007679) (lf 1135017065582231582) (lf 1007679) (lf 1007679)) (node (lf 6376054863) (lf 98962489475124) (lf 6376054863) (lf 6376054863)) (node (lf 136905775538359) (lf 1130493675953225742) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 125906229469349) (lf 1144021519413788718) (lf 140753998643318) (lf 125906229469349)) (node (lf 8412634141899923931268) (lf 9297978760649094119464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 963870381587415094) (lf 7449927751) (lf 7449927751)) (node (lf 14093884496544902529086) (lf 17181925560) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335443) (lf 3473723) (lf 8707908112678497615880) (lf 1335443)) (node (lf 1062952877763674276) (lf 6443089987) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132676) (lf 7527172396562072010796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167116) (lf 1117002666804510792) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 909820592747806859) (lf 3342703) (lf 1107986673335975956) (lf 909820592747806859)) (node (lf 134702591025301) (lf 94564442800158) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120885333) (lf 900815588220796974) (lf 8120885333) (lf 8120885333)) (node (lf 16443662515) (lf 1144031961552781398) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238650327059) (lf 92369916002344) (lf 8781695104366632828964) (lf 30238650327059)) (node (lf 4362575917) (lf 6443139102) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 98961684283444) (lf 843843) (lf 843843)) (node (lf 9372063017957968232630) (lf 1130512368053829652) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88859811120682653817520134) (lf 107214598160438) (lf 1153049061244076102) (lf 88859811120682653817520134)) (node (lf 1035937878814244998) (lf 918826689403387944) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 1135007169977778230) (lf 1908841) (lf 1908841)) (node (lf 1157564759124410608) (lf 140754334302278) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 7305649320498383061004) (lf 11074084997)) (node (lf 131403384971431) (lf 136352529055828) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412365) (lf 963864884029276204) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438094895) (lf 1144026463994544204) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13758734477) (lf 3375485) (lf 936849887629803542) (lf 13758734477)) (node (lf 93696104730988573316399126) (lf 918833285130780702) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 991305) (lf 95663954706478) (lf 991305) (lf 991305)) (node (lf 112434676557187077582258228) (lf 138004682096667) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 153933104447496) (lf 783720904101576748) (lf 8560172046994641551398) (lf 153933104447496)) (node (lf 4228309039) (lf 1144046255204073502) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 9298122882434240004148) (lf 1990851) (lf 1990851)) (node (lf 141303956283577) (lf 1130534358420930582) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1384489) (lf 13086867520) (lf 1153055660864077932) (lf 1384489)) (node (lf 44535120437257) (lf 963862685677174824) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388457) (lf 1135019264605519936) (lf 132506789388457) (lf 132506789388457)) (node (lf 3383707) (lf 1130538762238869612) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 6124994650483552600078) (lf 4764852231)) (node (lf 7583670313) (lf 131954482479200) (lf 7583670313) (lf 7583670313)) (node (lf 1728595) (lf 1116987273641721900) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 136347495596110) (lf 1974385) (lf 1974385))) (node (node (lf 95667109314694) (lf 92361661374494) (lf 8560036937906308562980) (lf 95667109314694)) (node (lf 9076653869361651826838) (lf 1116992771199516702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967398977738) (lf 1144009971320225838) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 2023543) (lf 140754333794312) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 1144008874291871788) (lf 140750777417798) (lf 417827)) (node (lf 1630403) (lf 7895990182247599030312) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1135007169977516086) (lf 16443580645) (lf 16443580645)) (node (lf 2056427) (lf 1130512369261789222) (lf 2056427) (lf 2056427))) (node (node (lf 128104447402121) (lf 139646432993344) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 7895990184446622285868) (lf 128106595131529) (lf 128106595131529)) (node (lf 109412288176133265261412394) (lf 1080981565829988416) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359007) (lf 7305649318299359805448) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 8560172030501967134728) (lf 77978150488493595035746308)) (node (lf 3020251173) (lf 963882483530252364) (lf 3020251173) (lf 3020251173)) (node (lf 59928551661581) (lf 7896026213243641315372) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 1144024264971239496) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 110512261111943) (lf 3342697) (lf 1153052356020912142) (lf 110512261111943)) (node (lf 11363716799950764785684) (lf 963862685005709342) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 65426780905495) (lf 7896026214343152943150) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419347153) (lf 136347495694420) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 945853788350218387) (lf 131954482479134) (lf 8707755005684329529380) (lf 945853788350218387)) (node (lf 1548467) (lf 1080976068271767582) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 1144013269854847028) (lf 6375989279) (lf 6375989279)) (node (lf 136905775440087) (lf 1130512367651176462) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 125905692565637) (lf 98966985932852) (lf 8560226106682844512324) (lf 125905692565637)) (node (lf 47834058006599) (lf 92365419708456) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 1144014369366589494) (lf 6912794663) (lf 6912794663)) (node (lf 141304358953199) (lf 1130531062973005892) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 872488965) (lf 3440961) (lf 9076861008551869251592) (lf 872488965)) (node (lf 1062952877763625100) (lf 136352529055822) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 8855337969871575646252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 9372062992111659581512) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1207006482449645572) (lf 3277173) (lf 9076861015148939018260) (lf 1207006482449645572)) (node (lf 9002857885867424759972) (lf 1144008871808172062) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794711) (lf 8855337970971087274030) (lf 794711) (lf 794711)) (node (lf 2007157) (lf 9298276023513268551766) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 918826688060915747) (lf 9076870031144286797860) (lf 118209782145171)) (node (lf 8389107757) (lf 139646433132574) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 1116991671688085556) (lf 1892581) (lf 1892581)) (node (lf 2039929) (lf 1130534358286712852) (lf 2039929) (lf 2039929))) (node (node (lf 127005338443943) (lf 100062001020963) (lf 8707908152260916215888) (lf 127005338443943)) (node (lf 44535120453701) (lf 9371864816135868874792) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807456308923179341512744) (lf 9372062982216054931510) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304291852528) (lf 1130537660848177232) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 9002749775282748817420) (lf 13221601413)) (node (lf 1071961176664260774) (lf 139646433132611) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192783) (lf 1144008871808450604) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090799) (lf 1117004865827766348) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13758734477) (lf 3473789) (lf 1098979474215436310) (lf 13758734477)) (node (lf 135802102669479) (lf 98962489376798) (lf 135802102669479) (lf 135802102669479)) (node (lf 778267) (lf 95663954755630) (lf 778267) (lf 778267)) (node (lf 136905641320629) (lf 1130485978969063432) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1810581) (lf 900814494413422636) (lf 9076861025044543668262) (lf 1810581)) (node (lf 8523341871) (lf 6420241649148895789096) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 1144013269855109172) (lf 1876069) (lf 1876069)) (node (lf 9445854497302812360888) (lf 138001058660388) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2751782921) (lf 117653516083264) (lf 2751782921) (lf 2751782921)) (node (lf 7047094345) (lf 1080956277062631464) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803273) (lf 6443089984) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326217) (lf 140754334629998) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 7231862345302922264590) (lf 9597689991)) (node (lf 1369155862459154472) (lf 138546787385411) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 14430134419) (lf 9298239971626505338924) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 1080981565829988430) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1171593) (lf 4496818206) (lf 9076545771971115532324) (lf 1171593)) (node (lf 136901614297257) (lf 5235015710) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389402717) (lf 9372062977818008420398) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511223) (lf 1130494775330652172) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1466531) (lf 107214061289518) (lf 1107999869891428432) (lf 1466531)) (node (lf 46734412161093) (lf 7379508369780556333096) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 900819987475267638) (lf 15906676933) (lf 15906676933)) (node (lf 14020088513050675216444) (lf 1130534359494672422) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 128105521160329) (lf 109962102161480) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560226109437932765320) (lf 6715425585324827770924) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 138546787385408) (lf 16040943787) (lf 16040943787)) (node (lf 3490079) (lf 828753600028393480) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 8560181037701221892104) (lf 1335429)) (node (lf 7315234853) (lf 1080976073842098252) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939107644646129676) (lf 9371765739143089799212) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823917) (lf 1117002666804412488) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 900812293645844612) (lf 3195245) (lf 7231862348601457147924) (lf 900812293645844612)) (node (lf 101716973740181) (lf 1144006672784883742) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 9371765740242601426990) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153054011731837136) (lf 1135039055815114836) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12147925125) (lf 138549404860446) (lf 1153030367264423972) (lf 12147925125)) (node (lf 1564843) (lf 5637783582) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348688) (lf 9150485879449511854132) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204310421687) (lf 1130534357884059662) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412490009117514285188) (lf 107214464090164) (lf 1153035866970128452) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 900812290088566824) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 1116992771199762486) (lf 15638257831) (lf 15638257831)) (node (lf 9445881521099734106302) (lf 1130538759554515012) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 6051198665889813790732) (lf 1409392645)) (node (lf 3154436111) (lf 117660831105108) (lf 3154436111) (lf 3154436111)) (node (lf 44535523106831) (lf 918828887218683948) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826572574799) (lf 1080976068271784012) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11610988683) (lf 3211639) (lf 7231862349700968775702) (lf 11610988683)) (node (lf 9002857885867424645268) (lf 95663149137950) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510256201) (lf 7896125293534955274286) (lf 6510256201) (lf 6510256201)) (node (lf 68727329415221) (lf 1135043453861691488) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117659959222418) (lf 107213658685480) (lf 1044936279760633894) (lf 117659959222418)) (node (lf 1548461) (lf 1135024762163740702) (lf 1548461) (lf 1548461)) (node (lf 1876131) (lf 98962489638964) (lf 1876131) (lf 1876131)) (node (lf 8121131113) (lf 1130493676490096662) (lf 8121131113) (lf 8121131113))) (node (node (lf 100617059360903) (lf 1080971125167358006) (lf 1153051260938453072) (lf 100617059360903)) (node (lf 5436416071) (lf 1134999473396236328) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803303) (lf 109957605818432) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195139) (lf 1130534363923857512) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3359055) (lf 1098979473544347660) (lf 7231862348606289805445)) (node (lf 8781505959233624260750) (lf 1080981565829988387) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226540220488) (lf 1116987273641623596) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 140203773485231) (lf 9298239989218691383372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 43432789794823) (lf 3383707) (lf 1153035863883120662) (lf 43432789794823)) (node (lf 135801968418967) (lf 1144013269854748702) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 1144009971320127534) (lf 1810635) (lf 1810635)) (node (lf 136905641205941) (lf 1130511267736879112) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10551816850382935736334) (lf 963864889196724268) (lf 1044942878038360132) (lf 10551816850382935736334)) (node (lf 17114325167) (lf 774711500119310376) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 9372062981116543303732) (lf 7047258149) (lf 7047258149)) (node (lf 1153058410180968632) (lf 1130531060825522212) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 7046766629) (lf 13087014976) (lf 7046766629) (lf 7046766629)) (node (lf 114912455614661) (lf 9298239969427482083368) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052579048063176) (lf 139646433083456) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244301) (lf 9002641686692668473352) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3490145) (lf 8707601871202370748430) (lf 10134610055)) (node (lf 92487031301390908245950482) (lf 1135039060579942512) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241820741) (lf 7379508373079091216430) (lf 6241820741) (lf 6241820741)) (node (lf 7584194665) (lf 136347495694414) (lf 7584194665) (lf 7584194665))) (node (node (lf 14026907785) (lf 10939383838) (lf 936849888569327652) (lf 14026907785)) (node (lf 1116994424628740264) (lf 131948912050206) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 16980353229) (lf 819754093865517108) (lf 16980353229) (lf 16980353229)) (node (lf 69826975162423) (lf 1130517865075179532) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 55528894341157) (lf 95663954616366) (lf 140753059119208) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 8855247895680004816936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 918834384776822838) (lf 15369543845) (lf 15369543845)) (node (lf 141304224719037) (lf 138001864130628) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8560118005452542083208) (lf 109964249694280) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302231115) (lf 810742496161595436) (lf 5302231115) (lf 5302231115)) (node (lf 68726792478797) (lf 1135043453861691456) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227941) (lf 1153012773199069192) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 8560226073697495678984) (lf 1335431)) (node (lf 95119232770189) (lf 5637783619) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 963864884029161516) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 8855401035659521736776) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9597722763) (lf 3244399) (lf 9002749779680795328532) (lf 9597722763)) (node (lf 103916265447589) (lf 918828887084204062) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 1080959575597252654) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986913395) (lf 1144052852273938516) (lf 7986913395) (lf 7986913395))) (node (node (lf 2080563207) (lf 774711505823563816) (lf 9002947946860493013028) (lf 2080563207)) (node (lf 2056363) (lf 136347495546910) (lf 2056363) (lf 2056363)) (node (lf 827459) (lf 918833286473154612) (lf 827459) (lf 827459)) (node (lf 140204310192311) (lf 1130493676355878932) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30239724216359) (lf 100059853537315) (lf 1153055658179723332) (lf 30239724216359)) (node (lf 127007083520135) (lf 9150485872852442087464) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781959) (lf 9150548930943806783542) (lf 16577781959) (lf 16577781959)) (node (lf 141304359002361) (lf 1130533262130511942) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 1153003977374351372) (lf 4630683653)) (node (lf 61026049810471) (lf 131948912214083) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465414) (lf 9150503889449974857772) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324271) (lf 112156629172300) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11610988677) (lf 3342711) (lf 8781388851895389683734) (lf 11610988677)) (node (lf 65424633159703) (lf 1135002771930857502) (lf 65424633159703) (lf 65424633159703)) (node (lf 991317) (lf 9298077843139431333934) (lf 991317) (lf 991317)) (node (lf 68727329300565) (lf 9372081028500401651824) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1543675913) (lf 1080956277062172707) (lf 1107986674543935526) (lf 1543675913)) (node (lf 4362592311) (lf 138546787385374) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 1144013269855010868) (lf 1892515) (lf 1892515)) (node (lf 141303956300009) (lf 1130512368188047382) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8486322024707362447522) (lf 1135014320695902262) (lf 9076861061328427384936) (lf 8486322024707362447522)) (node (lf 4899528713) (lf 1080956277062533160) (lf 4899528713) (lf 4899528713)) (node (lf 136904835915945) (lf 112155823800384) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326211) (lf 1130534364192292972) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 9076861010750892507148) (lf 2617319431)) (node (lf 4362461225) (lf 1135024766928781398) (lf 4362461225) (lf 4362461225)) (node (lf 14027432137) (lf 8855401020266358947884) (lf 14027432137) (lf 14027432137)) (node (lf 1080995317913796782) (lf 9372081008709192351820) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9961593105863866925062) (lf 3506559) (lf 828753601907441700) (lf 9961593105863866925062)) (node (lf 7010591510958326464662) (lf 100060793061406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 9298122879135705120814) (lf 2056415) (lf 2056415)) (node (lf 1135043461982863540) (lf 1130533257969762312) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 86441664369572064459407374) (lf 1080958479508570156) (lf 1062958376059502662) (lf 86441664369572064459407374)) (node (lf 581699) (lf 8855211866882985787432) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 100061195796534) (lf 7852564549) (lf 7852564549)) (node (lf 1007723) (lf 1130538757407031332) (lf 1007723) (lf 1007723))) (node (node (lf 92919941079177) (lf 131954482479168) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 6641611587432091074604) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579047833768) (lf 136347495596096) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260687) (lf 828743704423596040) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 1153011674090078222) (lf 13355901063)) (node (lf 12282388627) (lf 1144052856904466556) (lf 12282388627) (lf 12282388627)) (node (lf 7852433429) (lf 810743596881182766) (lf 7852433429) (lf 7852433429)) (node (lf 132507192107241) (lf 1135043453861691470) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 5637693470) (lf 140749837729828) (lf 1204243)) (node (lf 499763) (lf 918844280247222302) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 900818886352961588) (lf 6510338135) (lf 6510338135)) (node (lf 113038991888536552793096246) (lf 1130537656284774412) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 99517413531813) (lf 1080971124630487086) (lf 1108016362565845102) (lf 99517413531813)) (node (lf 125907840344261) (lf 7896026211044618059816) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986815079) (lf 9150503894947532996662) (lf 7986815079) (lf 7986815079)) (node (lf 9445872513900345000124) (lf 138004548485228) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 90068884478223274941366282) (lf 109962102308936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772262603) (lf 8855247897879028072492) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429645) (lf 918844280784126024) (lf 68726792429645) (lf 68726792429645)) (node (lf 3211559) (lf 1044936277747367944) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p40702 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x163c0d3526d8b2e49b29a9c485026d4d4688e868522454d3e11b81a4a69b0d7c0b1858f034e0e5c15c84850e514d2e87b933d268e0b449a4c145246e426a9a3d10b00c2448499d93459086230c3e4930f81120514987814b21354d0e168933ca68343dc99fd26d267b050c85d533b86be162c2438396a6731cfc89153378d3e1bfa99ac14521354cce0928396a6630dec997d21b10894cb6414884ca6570a9c08c532990e2201298ec84b263a16aa993c163034e4c0c0d282b9224208c42cc878f25aa150432e53258aa216c2991c5990e5a4c862a08664a63f4c6c2d8531d90e2223298dd299110d001e03e90e500fe442c2c7807720e600040028007046e06944038829109a0e5c2428487026e0b4489053198062426c08290f705a204ca98bc23903494aa61ae855f08f60dea250c36707b64aa224fc49f09b6128291dc08124754c5635185730a994c4e23e837a90670d944195303857e4c0a988c73721ee0a9c88f530f806600bc824530d8b16123c1cb530b90e21f32984c071012d0b9e2cf807507510b96172831505cd4c1e2b387490bb94c16031809b001d4c0e0b192f4a60308c433052ff82c608dc0d280db25fb200497dc8b90fb94be600a801102654bde0088134a5eb160c03481a6a5e71a8c39e872887470d9c1d142b780f60e9a159c2b7061e0aca978c1490eba140c1a8878923b2056a90cc08124314bbe9768d0d065e2fc2976c329064a0c9c601413b89b2134c1aa8798826f04ec00e81368dcb1c3493346df82d201340c946318dca14cc36f462d8c6214c431652eb8b0216c2974c57703354b9e16e82d103e54b9635185730db94b8e1a982dea5c3041409a52df9052223a0bcc161007208740bc52dd820a046296dc105013e00aa96cc7630ec21eaa395c6a30dc11c9e393853b0e554b5e16288db91b6207e460881ea5ab16643c78724a5a71c9439182dd093522b646288aca5a305b4101802aa563018495852cf8462197a966c01f0a994b2e2c7839586be0e52964c73723054b1e1af806d072d22be45188aea58b09e419052c382d616742a652c18cc61f22953c3bb254d4afe0f1859d00e607023fac0890fea4af646287caa577222c407c8b9101d4ae62d792b7834a4ad63318886a55b230c40652a7a54e4ab404452b3a5322172958c35f072a4abe0448843255b230c3e452ab87a60ee476c52a980920e22354c54d0eca1aa427352a786be058c3fe8843034e1bc41cb52a58b221762951c34106b54a86194876ca53f13bc3b5529d86ba0de294dc35f07214a664618842a52f05840bc476d8eb61db294ac75b065a1db2946c76525194a4e1ae8555078a0de2948c7d70fed4a3e3c884e70d4a1b6a946c6a509cd4a2e2aa83c90b614a261fb84ed08254a1e3b185130e3e1e62942c149069204840ad528382920d3406c815ca5030cbc30187708f0313dc3c0527f8ec21dfc3c086a30ada153293ec169008e15d415281e9033149ee02983848f73003c3dc87b6a4f31d8c381879909b61ab293bc5170f1649d646a88728fcb23043f2527386ae1e72938c569070549be2b581e10bb549b60b582cd03ca070a935c6710afa16ca934c55702f1499e1aa8796a48f1bfc28e85b0801b00340009246a4cb0a04190526384f20b82930c0530231497e0118134a4bb230c443525b820a04e23cec7630f3949661b2816900aa00aa92bc3d9249522c61008224913b230c44e47bd8f7a22c292acf1709cd494e2bb8055070d4946438883ea49f23143fa524d87ba492e2ca9244a493041c19047fb80a20aac08c47c18f821fea923c5550b6248341bd521589ce0c4c0aa47e7a42a1f9a1d2c367074949161b383a6a487166c2d1824ea4770d9c91d429b853615d435386e2a48314142878c48a46b48d43f3523f8c66094a8f1c7c30fd91dae3ad876a90b7478c42d523d8bd2196a91dc5a3074d48e62d081c2838b05ac0e25237820a04ca91ac8d710e548ce1008252a4630d9c1d5522fa42e145a916c3672457168c1d5522982d6168c0e252278402186c11552258f4237ba911c79f1bdd488641d87d791721f5a42bc8d710ad226645c8898a43f1a8c36d521d8ec21e0290dc8c5107148662d181c28f871f0c42d5217919221d290ac8d7118d484e41f88710ff1484627b842ea41f17541fa47978ec61e5a906c839118a2222905c6bb065a1dba904c5e90c51481e40c88c111994816100824e8bc3164c2eb45df8bbe14bc2f052038a76150432d52018a5e14c432d51ff815247f62f991f4a3f7166439248a98f8622a28fcc8d5118d095e174831b04ad47de0b6816f064147563ae850d068a18dc8ea835aa3eb080411551d5a3aa1e2a8f9c761067218943c151f190fa0d6a8f7c17f066208928f6c82d102f232c40b51eb86d20dac27351e980fe0e9a8f3c27923cb0804198832090fb232441648338ae60e22331c8c30ff9198633085390cc51f163e288328f6b1ed443e852ca3c722ac46e480b9156202a8f0c1050055232646588c8a3b71d748ed51df9056477646b87e6a3b7143c0a4863706a21e2c0ae91d991be1fbe43c87ee91ab235c46a47c791aa23743e387c3118e216c3b884cb0881475e1988226a3ab235446b882aa3a714042828b1ea3a3113c2808516a39f0524282834302b547361ff8426a397472c72a84471cf9472e22784551c71) (ReplayFast.packedGroup 6 0x4c5a9c9c007010201ec872939320e54e5e02f939702d643929ccc16b059e48629bac0070e624dd29cbc05f00ba439485d9395859a48629c9c583269d4e4603d9230a71f15542be86710b5d4e36351872b8ae61caa9a0c5a126814e2e00386670cee19c488d9123223a17a43c7865aa7130b3409b5385806202229a8c88d0f9b21c43e68088a5bf020491651e98eea189a88cc7cf25be16ba3f0d2df0f9d001e88c87e10b2a0d9c00383ad23d24d447f448118f9a09bc4388810a4ef0d9c93b51e9a2321f842ca8367000e0eb40a191e921754d961b3807f092e0ea29a8c075074d49de1d683a6914322ec45188a0913f140c93b47e1a232442c9c280590fc21cbc9b28fe900e201cc03790bb21ca41cc0b1858f21ee1d0c3a49121223e122415f869f0dfe22ec4518803046e06a23f0d38500b2442c1af911926ca3fa4038807300de42ec872907302c6163c3f085910b2644748908241087a123c15f93888fc34d947f490f72232001c88581ef075a17742b2911b0bbe4e14037907300e6439403890bb00b24d4411b858f02c60d7c21e938b113e229c45c8829108e20043f08399035204ac070538b887a1794336864aa6cb4e1400880212216001c1d69119076a4d948814897918a225a9c4c1a90bc60e629c3c55f09021b229c2d10b000e0eb488c90f7077e0ec47f4910303de012404b47d991861f629c1c8b9113d4e0610d855b081e4c629bfd2ad04dd4df601180e684e3058c138537b808a025a9a1c2070499208e46b88230615005e1d68096800f005c00380751fd201fc99e42f78b961532003c01700b2446488590f7000e01c403990bb21ca0bdc2c7872f0e861d24890911f09124cec34f82bf26850bde03990e500de41cc11b805900e242ec2c7816303de0d7c2448397108a212c4628871107220140d482b9057e0bdc8908593267e440c0a0909b054e447c954803b01ea4122003c01722164dec872858f1fd243dc9be807720e601640e7934f0ffa230c3e4800701114d3e0b181cf269d4df699e8fe8a6f73fa403e933ca6f3161c21e8394a6bf0d9c9af42db828242ea00bc2db1fd2446400b937786ce16549afc3e1074d4cb60b59218a60b1c4c1724017a2324d7c00b47bf8e26127a00bd10b05b63fa488c90f7002e42ec93690e503de4cb200bc1ef06be01ac00b83e722060504244909b01ea412401d80ef20e6026c9bb90e50b1e1efc11b8397023a4c14423537780d60d7c0b5859703860b3c890930d108a231441c92a926eb447c998c2a705f5005e03581ef06be025c00b802d0092011402191032136412408080ef20e61efc87285970386177498382cf0a9e447c890848126624c32996c06d01de41cc11b82f90b1e058c15c82d103524484403932d26754c1645c87dd01b51efe2c7806d02c60d7c04d8237260a1efc3dd87b7105221c4462884d100a1f6c1cb81a90256036a1c4c36507114dce06f936fa5f6211a9b4c5310cbd4d8e27084dd09314d3618d824ca69703bc8394271834a09c4956d2ad0ff94cfe1f3933ea68f10941c5437986ca013c1bc534390964dbc37f42a185420bea994c2d105f14c662f28604a61f121439352bd86be0afc98693550bc74ca44254379884a0e1a16dd11906f2178c9af82da8a431c0c2a6451f80c24cea16dc5210a32147c95e82db0a3e4af42ca936285b7439402f934285ab0b5416d8320a57b4c3c9a3910b0a3e4da48728061257a02240a1931921754af629085190f9a21c440281a5046208e488e867f0d39147e88d855b22060d9428f85952579147e885851f261f164c9a3451f80c2446c2ac911f261e1f3c414884d26764484351851f0a321f3c3e6882910e221344028397269a1214244934b21c90de688c85e306f121fe462887f0a594dbe43888bc907f05ac0e147bd8f7a20fa9b3c8c311694d862ca83d9267f15a42ee45e3a1ee178c0e790e48e570a9c37045e38b2e4cfa1bcd11906f2178c395935fa6be43da395c5950e56448487b936121ca058c02f858d26874d9c3e68871100a06949a182310b2a08e434e911ca6c315949b0535b8bd218aa395c59506ce4dbc872805f26ce1f2c462883921ee1cac9ad53718472192a9b7c59526d305ac87b81e526830b3c0e1533986ba00d41bd45e386f244649a090e50bc64ce49a353438cfe4da234ec5e90cbd178e88590f70bc600c484d93472686050c91b90ba8bc7163c0b1806106be022495887cb0f9e1f34462882910e221fc4268805072e4d540d282310d3a448437a852d0bc6190488e936d8cfe164432f469d8b1e058c0d2823106be1a729b5c485057204e29a0d1190b2e4d029b1c56526c243da34ec593269a150434e852d0c82447433f865ea6c307942ec868b22454d2e39482dd21750de688c911b26964d84872805f21ee4d9c9af87cb118a20e49b1924b07b2440c1ae803506f60de4954847d0e56103c88f909b2242412415382bf00964b7485d536984724472395c35d0e554d9e1b38089005a00d488183d926cb15a41c4536380be058c3e587cd118a21c441c8805034e149c2c6912124960f64881872b806a0dec954847d0e56447c153909aa6c316549a0535f8e96448a9aec20906414d6e88192bd87b20e9a380d2bd10711bf638085250df94d6601a92a88e5700d4954911f0ace1caa9abc1630b1a0afc0d3535582c6)) (q (ReplayFast.packedGroup 6 0x16041af931f0721001e3db83ab025a001c45390f68ffb199c32d422f8b46223a003d0e5000e074411743a78fb220da117c00707560e9c1ed9103075a43942c1816327524a2c84d8889110e231446188390ffa43dc117800100760694824823701d241ca1d3d0e506ce0eac0968071000e0e9c297859b223a07444038f55a76241ca447c0712489201e1d580070b06058c0328241034a201c414888f2516128488148b587924ea2453c1e327251ede09680070e6a1cdc87b9121223e125c2cf82d125e508be09681050756011445a41a78b06058c9d381a6825b04b487b422984520c4411742e78e261d4a096c3ab217604b4031934a825b0eac17381e300e642ec0e1814121364dec1d683db025914ae1ed924485cf42ec1d5800721ca058c2c18069038601d40e888a725ea201c414888f117e14ac17387b68a57001c0e881c30b060eac1d683db2206155494585af0e6a12d4890852b2715229e00383ab00d2070c03a81d10b06058c15c82bf2242167c9d89073046e06944038829111e229c922859f0756001c1d683db268a4a2c88148b5a5524cac88f47e38cd216aa3eec3c926251ede922852b800e167c2cd9121223a1cd433886ff0a3a16b2173c36705ce0eaa096c007220615541ae81c302d60eac87b81e324320ae485d93bb2242122c39a857f1eaa050484d80f5209203bc01d9073013604b408e852b0b5619c488e814d276514ae4448887118a230c3db88b5001e14ac37f412da1760eac0e1807521ee078c0a0909b01ea412402280ef20e6026c01d816b0b460704118921905724eec890848b01b61f6c3ee88c5117220e43f192a9025a447c07f932a85cf121424582e722414a3e03a9244a4bb026c06f5123807e4c4a7f4c1d1257119262cd92448387001c88583bd1fd2070c397910b0756001c87b87350e6e448488f912327760b44351864921c9479e2f486269fd342ec7f481412135446e99783949fd3442c00383bd2176070c397910b000e3fa487281d1257a448488d854f0aa6447c35193110dc1446e885800703a24af489081c30e5e16041af92b9223a16649d18829100e4d540928397109621c4446932722453fa60e190f70e5e0eac0f193bb26ea448245ec58126d6497497541c3800e442c1de81c30b023d540e892b7223a3fa484d93a9220643dc45e88c3110e16c42d993252456448c2a786672236447c3ba85e90e8e189c3d4842108324a3a45ec1c3000e074445e90bb22160ef40b1858106be4eb27f4c3ab0386001c0e888bd217601c48858581077a4adc88e8045020a4dac46188870b6216cc992928b2456448c2a786672236440c88f87750bd20d9431481191fd24f0245ec00722160ef40e1814110864af484d90f70aa61554890911f271a440a1bcc56f06f1210e0b1858106be4bac44388c30ffa210c99981a685430d4c8f341c3800e442c1d590e500e6070c1d683b32206012404b81e321ed070e1d590e5000e442c2c081c3213643dc9dd93bd2242212c438888d117a121c15083ab277644840f1807302d6001c8918747223e154c34f85ab0dfe19c415c93b722390a861d5807303c64eec7aa82a127664f0c91b90baa78744748859121090e0eac08d849f01de41cc21e8e70a767078c039816b257e1674123824927654f0619892d104490b6e143811883870eac872807302d6001c885858121ee078c9de884b10e2223416d81c30b3a447489182f90e8e447c2a993bf8ce216aa9dec3ab27764484003910b0b020d7c1cb930d090a4e2485d53bb80e6078c9a05327800e16040e892b90b5e44743338599264e4e8c9dcc829100d4dae0b1835f0ffa210c0d3936b072d4ede2ce81c2a46f0b3491b53b5820a00ac06284f9080210b29d9c1c3248f0b241904649800e4b5488e81630b020d7c0e8867104724ae40d2851b100e20a442688a7072e491c32452b783a2058c9358239256d491e2429246a76303bc1d553358b324cd29d1c0070b02223c9d152b982c608e433892b8a75f4ad42d753ad8ffa210c0d3839726a70ae49a942db859a0b6a9d5c51324e54ea601f928b241a4c4a9d3d2b50b6148e60b582dd24714e9698d85aea7474e2c2d753a187ea49129cec6ff0a3a16aa9cdc16b059e16840df534182d64d029cbc08124894e3639e938ca6270d742aa9312a6930d7c9ce534782c609040d2437b86ba0dea99ec163034d3fa60278fe8a66b1e3c39152478f0a1c9a7f4c365000e160497593250a9e4d1c88d43ab9fd2001c0ed83d50756121499a910b21ee4d249cb933d21ca050c85d807f092e448439a81452136491c9cac2b9246d491e2c18163034e201c414888f117e491a99ed39326794d2687b8fe90756121499a910b000e169c0fa8081028642ec1669348a68b001c3978737223e448c35192d50e4a44743c2857d0ce2192428d85aea66b001c1ea81db06be16040309345072d48ae2a9873725d50eae0038fe907aa076c99a90f724564e5c0a190bb00fe4e4c87285830756201c414888f028a426c082925b05a2448439a928b0b62440c2a9911f054e49829c9c16b27290eae003858306ce076c9c9939b075548ae99a8367000e169c0fa808124554cd60038fe90b4e0fcc87b933503ea001c0ed83d5273f2e642548b96a66b4cd40a190bb00fa0b3492d539d89120e5a9cdc5a30b36439488e931782c6) (q (ReplayFast.packedGroup 6 0x41042c093a30cf643849dec4570b5e10149de53c3a506048497353c1a21a438c8238583013623029d8d0b9086e4ec29a7cb9902462a1a9a2c23703494a1e0f7906ca4d310142049101245301242b48386918b160c2c7910c918308dc9144219800e0864460928726aa0edc83842198432012403988c3012e079c46248c1800e0864024803711824d94462934503de03d49a7809b076e200e2b4934b00c6438c11b9269222a4e2c15f81a91002200c97d886901be4dac2c888330bba444c3979336a697164c3a185dca4d315ec2c685dd0e864452460c007269608640248075118249a404b53bd8a9e0e1a9dbd31b0b694ec69d890b2a5fb4afc97e53b180ca42e485e81d124f54eb6662812b19154ea60b5859d107e00ac13f810ea74f43e40e890dea74700ec2c09281265f4cbc1cb538da07642f485c90b70b0210dc033803b22364a029c5c489091644527f4c861107508667f48075118208629c0c8870b6b16d428c85b2a6f3122481d5375910e16aa9b5c43b086e44429b2c07507494d5603a88c0a69f0edc823534b876e43d29a2c3b721714cce20080a6a6573d4c273425786a6095a993c31b05d14c7e7aa906ca62b0eac83592832206163c423884d10c24ee422b826103514c4e204929ca6231f6c97d921b108e4ba694e8519072900de0388037002a04d2973c06723e6211c97d823701c14afe88681d121c54ad6820840921c110e690692b884e34ad495c4219879e0f0c882403780e2001c1d28037012e071c0f381ef21be41b487a858f00ca08dc21b92be806f01c404b8071074a001c0e392e901ea00dc0f1906d21f243d433d843724e212d47044037838e046c01b8219086e41d41d581c704e23874243907d25ce04da138c5810cf613142d98887253212bc1cb4219a21a41c487188d7208e160c21c8065046e4b2c04d8271100222ac1a1880f02b609bc8ee8219261b20ac1ad52ffa572155401f888924360dea97ed10d20e2438c46b85832596198c44385af257215448808379221d4ba603883a5118a001a95fc1a510024bec06f809b01ea410a01bc1c7006e4ba426292bf20ea19ec93852bf87564afc93d927121cd4bd62028456a5d34ba483a907120d619ec9449102a5d34afc22c885d0cc64a64974910d2206439a974d2cb21c60eac969c58107294b2e03282370b06069295fc8d70cf6439c4659282a57b218422c52b98aaa16ba95bc7310b594a9e2c0867b072a4a269598458a50f0f3c83a5283a206178e2f1911e806f41c4823809b21c608dc032803701be041497d813910020ae40d0528188124a4a93dc58f046e482e9059102a4e316042d9888711164a64430839508ae019c20290350812102c837926d20ed49be202840908164404887926d8ade0e1a892c67b0cf24492293c35305c100de83890e32132411c0b1823700ca00dc04d80df0fb64bec40081a1034a0ae4293813901fe1ee2934c1f311862312929c0b5005548f68f9858f046e482a91cc591247948ae21b843520f148a606f92fd0349482e42693b90349448e2ce81c09fd30f0c1db910091af19ec88648cb857204da462c3cf076e4432461c5a3075123062ca83a89177163495347c78eb61f1a45cc5a125a522ae03292fe9147160c7f448938b064ada1c8c365072122461de922a910b19b49c0488380be4d3a440c365262921e603692bc90ef0d7c986487182c249a2437c75b250121b6223928882af05240ab415d829205723b9c75b0ee505f60b0817c82f705840bd437586ba0dd21bbc35d06ed0df61ae837c82bf05240af415b8292056a0acc14902b106a60b181a88343058c0d0439786be0e5a0d2c1630349068e0b181a28f0f1d743c3478d8eba1e323c4c75d0f1121ae3ad920a8edf1d6c3b7439386be0e4a1ccc35f07311dc63ad87708f171d743c548358792448a3f8c8350fe1202643c880890ab21e443b482990f221520ffc82903fd1f3e41487ce8f7721c43dd484b90e2212a2f3c8ab0bcd0276455809c90a722ac429481991822062433c8cb10cd1f4646587d08f67232c3d9485191962142409c8d71025206e46b881a90d3228c45d486191722182235c8c508d509de46282768fab23143ea400f9186003a2f3c8930bcd219e44885e68a5b22142964863910614b2413c8810a59134643784d0904b21ac268481390ce1342404c86d09a11f4643484d088d7218c235430b904e0c2a3d9c825061509de409827683ff20240ff409d8fa20272007c7b3001d1eee3dd800ea433150431451f38b1e01b421b8394a243019c9bc511f80da4d5228fc3bf0a3d0ade1b382b6a23b05a4974510b82d64afa0bcc55d02f1440e03692ca8f031d843c050f78a1e4a0a872c36524f542ee1b29270a137165c93746ad8eca1ab2105c16d04151e563b187948f331d8c3cc479b8ec61e6a0e0c16b038106fe0b581be88070da4201419b82d2066a0ccc169033106560b48194832f05a40cb41bd82d606f21c2c36507090e2e1b2838a8be31d9c2f8477f8ec21dfa3bec7610ef91dee3b0877a87530d9c1d4428582de0a120c9c16903251e0e3b08782870f0d941c3438386ca0e0a839c07d247141262cf93649eab01f4936488f86aa4a1a41cc0812451201e1b292528f6f13dc8f943ab80ce01b48354391883e0e1a0e1c31b062e0b82003c0072216070c0338f54825b) (ReplayFast.packedGroup 6 0x41bc2c181d10cf64ae4444921b1606038607a903481b7001c07080db00ce10dc84b8037075a200c85984890726211442387d525f6218410c83e701ea438482092b5013600ec22b80b104ba037a10cc037075a036c003843700ce038484b8803216612241c9884710c2439c33d8459098a439c10c809b01ea4102401c3ad00e203d4820809b10060f9c87382190e5e437c39a932921dd200e8208067086e438495a803b25c2424c23e909f06ee14a488d421980ce10dc2c0867b072a211c94c92fb10c2221c06f845724e216ac11d840521d2153c2a990eb21e217a4876868123d1038606d8067006e0eb400391f3109a4ee42c78237035210dc42392fb01c2048406d8067006e0eb400391f3109a4ee42c78237086e211c97d80df01364c4493740ff880a0e2a06dc037075a001c06d90e307c201d41ed880321ce03d4870867b256a410422b8fe91605036e84b8037075a001c10c88c107ce440406d872f01fe4dac973910f080e19e42ad84c508b6217c90d84bf06e91f6e2ad809b0076086c093c0b124424a7207fc03707ce44043ed800681b7001c01b9097118a023410c936b11820f9c880835d046e01940b183ad01ea411c04d803b081203fc85c90f515b64acc22d885f10ba486c3dc87d90cc64a7406d8519024e06a2959d1170d0a1d2c943c4af1d512b6e33c910f222e1d2c97340ffa08e102401d809b06ba4b8484c847d01fd23160038037212e086446083e722021f6e1d687db01ea411a3edc23700ca1f6a460c3ad221a4afc46b88c525664b2c3978663110e16bc2a9911321ea1cd417d82f915b60a9c168909902824ec210cc3ad07c20f6c07a807500ca08642c189f903a219ec94392cb1182198c04d88872572411210cc23700ca0864882904b0fb7026c01d840901be1f6c3ec921b0faa217494e80b108ae146413388c0a623232c0d452e78b22159433f85d8a57b15942ec52b3a57e4aca4fcc1d113f14ace4fc910ca50f01d49435293880e4a4a943c43b043248c439a859f0b3644ba940c355064149ee2a88675263949c62a886750b5549a62b7838aa47b01c497050f98b3648c284fc35d0136102407fc0ff106e0dda07fc00f01fe04d284bc095006d4256032923c95b7019491e911484e34b2c33d827093f34b2c33d8663270122ae83d8adb20fd200e21d92310b3643aa10cc43b2462166c8934037800e00dc10c880300e6230c455906520e2425404b8049008601148379035212e27e483a509780d64e8c247907d268241b284ac1e320d922ae40180731186086401b80071156079c2cb8097038200b40248043008a08c44949095086e050484c5095800e00dc10c880300e6230c45581e7012e00b402480430b2e07041188929008a27e484b43a781be0e9c1bb49f98b2e079c4fc9095260e12240a08e1108f6427a84ac1412129425e0319101208e426487a809b24d24c1c06f91130fb612042af921b06f924a685c90b7207610dc033809b08124c4406f48ab900601cc4618219006e001c455806321f2025c0168049008601144948437212d42769598456a12f27e484b81412139425e2c0867b072a2114423921b10c211642aa84bb06f527e60a090969253018c8869101208e42641ae8b030812026c080883710761f6400787d713f224a4058812304b2036a87cc007006e086440188ab00c601cc46181c703c643d421b809101ea43e42c0867b072a49c442384c525792c0e01d928095b71a8c99a48ab80e6230c45580970092010c9c648ab83c642d2401c219006e001c455935510064194835907115b648ac2c8928701ea40d4581906d260e41ec2c7806909120e5c423884910c221a493d85df1c42199c9e1527b8e5e1d0c83e82bf266d2b6e40188ab26aa41c401b90650432001c07a903516064c5415c8ada96071014204922920dd200e4558219006e001c5818803086e019c93d90b3172a03d4820809b25ce037497ed2fb108e12241c952e78136019c21b835f023a048c4fc8393108a211c3dc92fb10c200ec06f90e104c24bd4914527b800e00dc10c8803086e49ec97391f3109a4ee42c7806702424bf29a7c55f06f549ee8f9884725f6019c21b823701be026c937c0f52075200e0038037043222ac58193552172438c0318163046e49bc9b5859101ea411c04d814121ea426498380452226200c880835d00764aa441b87d9001e047406d526f91564d548718237006e42e4031800704322c0c87a80f5208e026c93480df0fb2217422b8667222e1d2c2ef4b03838e07bc581843721be019c93d4b0383de4d5487a4adb95b62c0c0908d6c95b704940918ada9157086401b88ab20ca41ac83a81d1269e22ac835803720ca086483a81d1000e4d94838858300d2024407a903509120e5c9d1929920de20cc443889120f5387e09283969157086401b800726ca49bc9d880f51c3e10dc88690e3208e4afc2c1809b1732048c4554e1fa762018c5ca92bf2782439c8208581013619ec1ca884725f6218406e80df08ae048c12c8405256a102c70f8c2d009243a430b8386a783018c46291f325ce213409093b925fb08dc0d4526fa6ca086401b8007038e4f0421b910d21c64bf446b90470b064b2c400866310c2221c95c85b32202012493793c3898a116a9e0d3b100c6071c04880f5278212241c988472532218444393c321ce)))) (q (q (ReplayFast.packedGroup 6 0x116685b807108b246fc92591a9076e42548378b9488b30f3c33d92a708b246a442e86632596453c4539178a14303d485050b7875a0f6c1f391a9237e10dc95350a181f64234093817120be08a410a90a1236a42dc03a804922f220cc8e2809703de078c8df914f079e1cdc4fc50b7823646a424f8489076e30b2850d05f042a05c4114811b024e0f6c1f380952352127c8df848903ae2d6a093d19b0082158c07780fb01ea42348da905f07860854204809b024d426642087c102f5425e07d91b4a12711f41bd507f83ae07248df907da29e3d548bc507ba49646fa83cc671207541d6110819295b70eb41ed83e107be466c8df91b503a22b6a838c489076e0e5a837c1e7229d41b60238228a0cb158c94b921306f5418e33d91b4a09b413486d50518b2e15ac41f81c103320a840cb504f8aee0662826c141215d412e18b822aa08f15dc0cb504580ea4dda81dc649238540de03a924aa06b008c08c4adb8b0603a482f867b029909c68da919b03a209c484642db80820b6c0bd42718b0609c2494c03b013610245819221016121262c181d3034910c60fe83470f662074162442b8856135c21847df8b1e01b411c843524151de630e869488b716041dc8395108e4a644308887277910e612583ab8b3a071216ec24b2245053621c8b0281bb01ac9a440db8d9a153201bc0dd01b600dc1d6800708b641c416e906500d612243bc93bb20fa162c43b884725322184443814d20f248ac07a90350ce642f422c906f098a0f9c83f8e71075641d20a6cf07276605040a690628ef3037483642dd81ba036c98f82dc8dfb1a7c95486ff10d220f216ec0dd01b6425c839907d08b641c40038037090e162c03983ad20ea1cd433d82dd24564a6c7388e6f25321a64443906d075716ac3a3855320f50b762ce883f059a41b206ec0db01ba00dc1f383e1075a001c1d586fd00e6079c2cb81c1046203d421b82dd00ce1de49bc903b07262114423921b25f6037c0a08003206e4aa482790430e924cc23bcc067086e026c01d80df25fa24a216ec06705ba424c9b783928dfb0eac00380db01ba079c03980f50b2e0704118803707ce0eb47aa9073086e1bf4970904300ce10dc04d803b01be0e9c97d847d108e4cec85046fd80ce4114883809b26e64cea1d5c0db01ba079c03980f50b2e20fc15c81c1006e0f9c1f083ad000e4404823809b081200ec1d58adb048e1f6c887867f0bd24b9c32d872f0f0a1c3488a877921724e2c37e88b7015f1f5405747798aca079c03980f5208e3d4c2cb81c1107e0d4c3bc43ab87ce0f8488081e700e603d4823803b000e102404d8597038208c41d683ab048e1f6c887867f0bd24b9c3ef90b900c60e9c23d91130e8a445a3efc56503ce01cc07a83e1208e0f9c8808f530b2e070441f8353075a001c3bcc2d30642053401d8409213211f41bb883b222e1f5c3bc80b1041a18a21d5c1e700e603d482380070812026c2cb81c1046244441d590b900c6037c3ec885d0ce6115a1d5c1e701ea411c01d840920e644542c2867308ae217c42e921b113a1f7c94e42dd891242da06ec0db006e0eb400383ab086e019c16e93bb01ea0374894904b0b16026c1ca884725f6037c118910b0476449a06ec3ab006e0b7406d9389000e10dc03383ad0b020e5442392fb01ea4eec33d80dd209a026c84f80df109208c4885504d8e6a4142424c735225d03760338581072a4a64443884910d2211c9c192fb2776078c03985ab0a36147440180dd0b3a442c41f82310572037c04d905126f21bfa06ec067072a2124434884725f644bc82690bf090e026c37f812101b90e9e04d8409074d42f601d84092167115c42f885d24364a6497447df8a36200a16ec3ab00ce001c21b80db00e600dc1d687df012a03d4825809b213e449c2ce81c1107e08c406f92fb108e0e4c99d848922520b7485e509f80ce448411d937291af041493047df875600dc0338007086e036c03983ad0b020e5442392fb0fbe167404a80f5038208c406f809b20851f7e003843700ce00dc1d68581072a211c430867b08b213140338581072a4a644438847270616ac28d880321f90eae06d8073006e001c84f81e30126116c7a9910d07d6235c1d58adb0b3a4ecc41f82cd217205040a690988757036c07a904701364eec88a8735000e00dc1d687df222208ec1d58457080a102c934910e8fbf4eec88a87350afe078c039859d221620fc11882b9059a42e4031938b01be1f7c3ec8869110e4e7284fc45b21e9424e85b904500c6497283bc247064141ae104854ca0830eac22b4fe9a41a16d256dd22d26d5231624586fe918322242d548aba63a0e52401c23b0c9516ce29c862688b7036c039922c875715f442e8861113a222c325851b0b5502862f780a10415086641a80e1a41a16aa06dc0db20d6001c01b9097043241c41d583ad100616cc83a83e720de038491588ab0b1e0f9c83783ad01ea40d401d840908b6217c42e921b25320ddc2548396915741fc342906d0e96131494340e1a206211c4308457081203822d9c3ad10060744460922b115607442c785b3110e41fc2c7866325324cf40d2933b057208c483e878f26452306881928325320ae444385b520da1cbc17c48ab8e5e1cd439b88ab20f9200e33d86790ce641d483b907f20f24b9c3a5906c84330eb41f083db20ea) (q (ReplayFast.packedGroup 6 0x223444e91c320a246fc2be9075257216bc8cd854f0aa601548e29179054a07740cc523783ba4e4a02cd25721b6005c817925d00b2017c8a78017205e0514857923722f1497644e8017205e03fc82f802f20ea022292bc017028640ba897c0550711446688c8088913b41448df801707aa40ba07fd051237e005c81780ff075a0f4c1e691b52336013c20f8384900741d400b8089205d03fe8979075002e40bc075908d00b60224075908d01fe46a48e19051237e15f483a87c9261622744468671257216bc8cd851b0a9e200c1c8843b236948b60ee9178843f087c190439187ae0e42897c017205e00c40a590aea2530e2c063819a81ff470c82891bf0afa41d400b902f00c244bc1ca92b1108e00b4019803510c244b48cd91290aee46d433780ff08ad44be21e8435211a03b48da5129802e40bc0198035225a466c2bb841f071544460a290ae88b315f4337843508b1441e2b483e3072141468888017205e441c8d4905121730eec8945051a386441c8d48587002e40bc0309075225e466c2b49051229e08e43ef81a5236a20141f1930b07220224017905ea0a344bc8cd91c3220e46a42c38017205e444483a8fc700f24144896922d006642e48da505180aa4142916c56907c60e4482f912d045208545a9922183ca45e28f4c05310650e460278390a25f470c88391a90b0e005c817911120ea00d49588435225303cc8da5107802e40bc883907d80ba017c83e90daa20f441c87451138ac209c2883d11107ba46d403d8017205e444c883803524ae466a889c01707a240ba883d1c322220f748da807b20ea005c81780890f961f2490d8663224e453c883911320bd441e894805100a644b4883919aa2533f1c92583d92336441c896905183c24142893c589262d444e0759111a386005c817908d00b608ec88986630fb244448a7912701be026c82f814b211a45e400b902f2386444c3319111229e3d548265127887610f48da91a901024932889d1792236005c817805b20ea1f243e980892226417c04d90e92226417c1d68017205e449c1e5919aa24f446c2b48053222e0e1c8968405042a02c2889c3ad002e40bc87090af0096449c8cd83d10ad2444a893c017205e0f1c07c91b4a237005c817802d006600c489690af222f07ac2b5911585460662889c391236944462c48882a21f01fc925510d8ac64a721eec59507b9441e2b19312a203161c01790b8a1fb0ffc2f850ef84f20b8a876c569071143ae2b4919aa1d3438485750e7a5820692871c587217310d49585075a0ea42e48df8017205e073c0ea914f22f244b47aa8051209b413486d43dd87ba0ada870c017028a40ba84bc1c7002e40bc7e3856b033242fc86d909700fa414285fc017205e04fc8bc82a3215d42e600b81db205d42de2d181c0a0eb005c817907503aa44b283ac017205e45e483a9097839e453a83ac1c7002e40bc0ed91bf0ad63d540cc90db0546413609f90ae93f30a7c83a49298cf60ee42d74459a74a0e521ccd29d241a16ba138c039042a4a5a110c5750331049e13c835305c5005e8bc8399024e44b41108017229e0a8c453904c8443005c8a789f9237e0e6484b83df236a0f6c8cd845900ea049c89680471f8e064c10682710d2a0b74846917927660884494905e95b709bc95d85b484e3005c8a790b722f1005e1cc909707be0f6c4fc91bf002e2b6c13850b7873201d4093912d08b2011c0cc852f212e0f6c8cd8575238a11ec1ef81930a5627e48df91b50cf63f1c99681c105920b2c10083210442417c2048e40a143134c24e5097873201d422c8127225a41fe0238096a0df0cc48fa49f9a08a0e62295c0c70855005e1cc807508b2049c8968047002d1166093912d03d245e21ccc127225a46a41cc91bf077a03d422c81c703be453c2959095212d11664fc8127225a011c82f845903320cc48374459a3520e648df83bd0b021164093912d008e15dc2ba919b238a00ec95488372532037498490daa0df27e48fa91a9073246fc1de8459024e44b4023907f229e41bc295507f80e6025a837c1d1046e2d8a1ccc9f908b246a4093912d008e3f1c0f6856b03320cc483d914f0b1e01b483783b1076e466c8da880701e203dc230908d20be47d42ed8237013616448e1843d01be331c97d84ab108e0e62837c52b212e049c89681ed008e15ac22c91a901ea41ba83dc1ed008e01cc828506f886e019c82f809b213e470c2c885db0cce42f41c4919a93f311648d48127225a011c07780fb01ea42348da905f00ce0edc21b89f9237e07b481dc56b032d27e62c0867b072a42f4423919b10c24bd44034459a12e46a422c8095011a049c89680471f8e110c1f590510ad6453c0cc917908b2466c1d68127225a49f415191c5215e157c01f9093106e4a648f9852b81de423222cc095075a049c89680471f8e15dc1f383e50332065c8df91b506621604077908d00ce10dc1ca884b111a03d422c905f03a2026c8bc914f213e4ecc8e14459824e44b444891c524fa45e2117d24f111216ba093c0ef212e428486d907f211a049c22c822f23520edc21b9095229e27e41f3852a93f341fc0388049012e079c295c4af098a46fc2ab812c845f01c41ed84c3098a08bc8a789f920f508be1ed822e88b301c422c806500ce453c8d485a30a55116603890b708b210dc21d903b2351) (ReplayFast.packedGroup 6 0x2bc8a7805f20ea0b74896803301121f2c92784310e56413482f827124de158c8df83d9233510c68d489f900b2006c057914f0b1e146400b902f05ba44b4019805f20ea3f0c7e280890f961f24927866325324a5c0bd911f034a03741958275086127e616e912d0aae46fc02c854f0ac247148e485910d0a1d142ec45198036016400b902f075a1cac8d483c10a3246fa395c07b0c91146602c8591002e40bc1dd872b20a10b7602c8017205e0b7428c83ad0c9246a41e083bb237e46d42c8856b10871a1c2ed4519a1c242bc12491c5002e40bc02c801b015e453c28c91bf0aa6160c02890750e6e16c4444921b26b2466c2bb8199054645e23e6c481269d1466028911722f1108e3e6880485bb005c8178059003602bc8a7805f20ea004403d80772352436c16e91bf078245e485f81990a9e27e442142dd803601dc86d80110ad642fc0cc40af80f20b7200dc017205e006c8a790e9015e072c8888051225902be8978017205e423402d80af233600d404487c90cc6006c8a7934522f244bc00b902f211a016c057919b006a02243e5924f21d2006c8a785190b0646fc3bb84232259480e2a086e0a25f02bc8cd8017079640ba888d0e90036453c00b902f0396074c8969179222e46fa057c0af212f417c826c14b21d102be82691bf21d2014c84b801b229e160c00b902f211a026c1c28405015e1ffc44140af802e40bc01780aea12f0eb400d914f002e40bc846904d237e160c0e9925d0f92198c441504da11a005c817802f21d2014c00d914f209a46a42c783bf22220f8c8da84372562072c84b912ca22343a42b48053071141e603f849ca09b0f6400b902f249601fc7e3c14321b5227602681968fbb15dc897472b8d0e46d200dc01b237e45e47aa872a8eef014488b472ba4ae436a211c2710e550b6e8cd82958ac60b6a080c6a70509006e00d80590b3a0a5400b902f0202413220dc07d059a20fa080c01b00b21674080829580fa20fc166917882030a5400d8017205e423402d90db0202106c211802d006600d4896904f2335108e00b902f211a016c14a81db01121f2c9278423225a49bc395c14b20bd108e14a8017205e423402d801b21b6040420d80590b3a01440c98119066e00740e0814b23e9106e8e28553002e40bc0ed82870e561f2c927842302f6106a211c017084640ba395c017205e0224211c033083742fc896429580b2167400b889d205d040608082a722f10406846801b049244b414a810102310a5600b902f03b6012c029905f233649bc1e687f926164972124c0510aea0aac0cc4101803601642ce801d020e070441f824905c60a9c17d87472391006e00b902f03b6006c84680590b3a016c7e381012352020493b8295233600d404487cb2436493c91887dd255242bc8e291c9083604140848107093a1e443308249048e0c843bb87ac8837155400b902f03b61fec896926f05b6012c82f4295820246a400d8017205e423402d82948593013c1c2429580b216740409277002e40bc0ed829501124c2c446829f0b6a1cbc3e5924f0e6e45e48e291c903ba44b4937905f2222013c2b9872b0716106c211928d0f22480a14fd0790cf60f5c8da4295802e4a9c8174101802e40bc1e08581211a016c95987c92532037486d807d072e12148bc82cd24b6444200dc017205e423402d86670036071c08082952352087c1644295852a0a7c943905f009e01642ce808124ee071c33392b3261622342da8737238a41de2b9838a852b4a1c82f80590b3a020493b829f0b4e071c3338017205e3f1c20f869b052a0dfc95987cb2616493c44685b50e5e1cdc8bc91c503ba44b4019855702f60a1c31886e10f421ddc2a086a70cca092483b52b3838e005c8178089254f00cc164528780b216740409277038e005c817802f01121f2c92782c924df155c13845298aee01541c5429f838e199c00b902f23360f3401a80892616223495c8581235247242d3829e859348b4896429f80b21a2400b83f5052b020402c859d2489040608080588037423402c801b020346fc34291c88037005c81781db0cce01642ce805b1f8e45e400d81bf265a20fc124824723520074008807d043e436c896926f06420a5414285330331006e8bc8017205e076c33380590b3a016c7e382cd05960b2486d801b0462091c0db8321053e00b4943912d009a0154028905f233642bc04d835d079a155408080890f964c2c3dc888d0a5216ba943c02d002e40bc0ed8557043e46a492283ad250d0a7e8bc8017205e076c02d926f235249141d6829f225a00cc2ab928781121f2c985924f111a05ec2da828713f31cbc17d4811905a0d6a14fc017205e27e414f905f032649741068810a507203c137526f802e40bc02d821f225a27e4941905e843f16041e0926e80370b3486d82c9059601642ce8017205e016c0e0801b002202048d483c10b02087c896926f8066155c88c421f9f8e49bc941905f13f2087a941c581002e40bc1e0925d0f924a6406e526f8326065c14f85312387082c19050eb8bde082a828c017205e0eb41da90eb0bb522761d683c1272e46a207fc5410a621b8202cd1c320ea41448df80ff20be227402c912d24d3155c2be8671045e09c292ec02f00b6022202cc0590f92198c8e19075002e40bc92e914f00be449a92ed051237e470c33880592616))) (q (ReplayFast.packedGroup 6 0x4b048935291a52202c29e6c05127994abe03092af0a3d4ff62c8865aa7f71cac07e53f98a8218ba10fc061043d4fde03688a2a13f026c21e909ea4df075c93753f580c20e5a9f9c5e925854fc62bf87350b614fbe0c58224a7db10741c353eb87ce0e229f4c5390c5d14b63e0852ca7cf026c058511980c219dc2a881db0782160488c47db881e1f6a9f2c89b24a24a729f1c23b04dd4f862cb81c0a55b08e42c4805f04de4ab40d253df86860d6a117c1d7045e21c29eec12302b14f6e0d881f8832b0a940ca53d98ca649129ebc6090c2a15329eac4ef27a747c43b852bf8f4a4afa9e8c7a5067613ec9c9921d0d9a4f22417c33f05820d6c40f882ea79f05b40b5824ca79b0aac9be53cb840e094a95ac4ed25694f2630986070a994f1e36886d90a994f1629d852f0dc14f0e0aa91e908554f062dc93bd87360faa9d9c57323d20e24065c0cb02a94ec627084dd09394e96281850515f94e8e8c7901f076a46829adc68326b54e761d783c71ff54e5e0d58250a7270cec3bf538d89f64afa9c5c07b09454df62ba819aa6f30d5c12ac70b0a261e62128c255062e09429bbc46910254dce0d582e4a6df19549aa536b86a606ac9b2c1c3049d4d561ab879aa69f1aec35e8e18a6930b0440d8814a66f16840df533189de21aa994c46f021d4c7e03c81bca63b0d44288878aa62f0cac0b982928f8f18dc3e39116a62b15c40cb52038ada480c315531389ea1dc291fc0d1247d4c462b88194a5fb1c343cc481d8f66207416052fb8c721e1a97ac1ab049d4ba62ba85710f054b9e30184f50ee54afe19d921c90df13d443752bb8f46195437252b587ee1052959c6d50efd4ac62b6935aa54f18cc3c55287836e4b8a93bc6170c161532888c509222149761a28788a22f143488b5257865a1b043b751c9817e4722916c20106ae094a910c50f06a2445a903c27902fe0ab28f0c6390f15472605b802aa38b05fc0f851bf84f20ac2220c7c3088146d626e842ca35315bc1c44809901223428cdc6e722f3046c172514f8a2210c21fec3fd0821236e46d8788a25f0fdc2084fc7865a3f1c3b7512d903e1faa894c59d037d446e32a8357049e01e412951178c6e1e2a888c6ed0f1143ae28780d902bd43a60bf82aea1c30fdc22050db80f200aa85fc61b243942e630e90af818e08aa84bc2a70c6142368f18440a0eb47640ae505f8b3e0e8a42dc85b087d40be323878a9f8f481c1474fc58f16216c2204fc381b21102414c31b044d200e27986b90edd1fee40488de8f731be43c4443186961bbc3c443fd905223421f1c40309cd0f86112830b840a189a16ec05103250b6e08d86e705c50af60d5824c857715ac0ca429f80fe0e92094c56304e102762b58059808e065a00dc3e126a9005e02c801b05ba0a7c1f1872b2352005c2c79221229d005e84b908d0ff63f1c02c801b07c61cac8d48431053e0b7483a80d1002e40bc7e18fc505b6436c831917903ca453c044816106be1f2c3e4924f0cc64a6494b911f072a0e5c109820f057a0aec094830b0f720ff404e42db87c6200c3e5924f21c242bc0829097211a1fec7e38431053e41d400b902f20c6417c02582db009643b284bd0e1215e1fec1f185630ac2466c8f491c4900742347e38802a11b016400d83e30e5646a400b90b9205d1fee14f87fb05b941c603b91e087c70eb42189075002e40bc1f180891f8f0a7c88d91788873041492c43e3853e10e41ec91a90f92198c846929907c646d41d6843105ba41d400d917903ca453c2c7911f20e23f1a846c43120ea006c02c82310496453c83ec58f03493f1e1cb8fc721b5200e21888028873005c817907508620eb48cd8035087244b42b1909720c71fd41384439853e10e416e504d84623f1e15c813d890a04f23fdd12d087307ac8bc4431853e005c83e902e853f005c8178431225a0a7c02e805f00c2436c8a791a9246e45e214fd0e9087246a402c859b003601ec93b8017205e3f1c82f802f053e4c2c401429fa37e0a7c8cd8555087246a43fd80590b36006c03d9277086244b416e9075111a413214fc017205e10e48d487fb1f8e417c01791bf00b2166c00d807b24ee41d4044930b111a0a7c2da4fc7886244b4028801b00f60d9c0b48017205e027c7e3802a8ff71cbc8bc8431225a46fc16e907503ba0a8c8a785830ff6221c33190628ff746fc16e8431225a07748a78583087246a402c859b003601ec93b9075002e40bc846930b0ff60a7c8cd803501111fee8df80590b36006c03d9277086244b483a8017205e16bc2a991c50ff63f1e0828fc6a11b46fc16e8431225a07748a78583054641d44029063a67a0ae417a5051820e0a12826c5b10b0648b48a74439802e40bc21c802d006a466c01890af005e417c218912d0aee45e415191288873005c81791bf0782160440187c90cc64a6421c839693f343ac19048cb8e5e16d228cc2b9046204f603b937d027910e62428431225a0b7421c90db245a41d48a788cb223d10e616e9075024a45e488f81dd229d10c68df8431235210e482f8017205e41d403083c100661fd49374439802e40bc21891a900c246fc83a801b01da418c10f4431803610c4075905e886346fc02c859b003601ec93b8017205e00cc0b882dd20ea49bc0fd81f50ff210e498582cd0112017486d42dd8a32005c81780590036) (q (ReplayFast.packedGroup 6 0x2c6aa34c61b0f4a51a297dc6ef25f508fe11f8786aa6309e415083530ece524a304c60921f954be0bf8228aa5b196493954d38cb2195ca69552b8f3e1c3409d877eaa531b5c0c382b2aa4f18741145525862e1e72a91d1eb24fd54860c282acaa3f18643c0551d97a2067c672502f8a1a40baa8dc1ab05c15466a5288e0aa2f51f4a8ad1d902b50b6ea3e82db02b5544e26a84e1085d54462e88692aa1f05bca6b550d84020d5c32a945d299a1684902550b8372481291fd31d247e50928dac4d3236954263b382050641541e198818d0dae0abaa82c6330d29540e18a830d056154062d381f8a9a3033ca6854ff8f461b92a7ec5f30d5e20a2184c5d102fe07ca161c273104508fe184823f058553ee13d91e4a9f3172436b87528197045c06554f788ba1de2a7ac69f0e624e1aa79c37f085553c603e81c0a9df12a474754ed822a045c01554eb8a1e4a12a74c343283a51baa73c34106862aeaa72c33106360a6411253698a5e4da2835c31b062241aaa71c31b06220abaa70cd9d02462b92a6fc4f30ee1537613e86aca70f4e1c3e654db855e0ac4028819692b325644ae854c94c7298c533854ca9b317ec61d527984fa1b3c93c53ab8e164eaaa6bc27b0055535636b874ea9a70cc48f291f704fa1532a68c4f902a952ae38e94aaa99f52cc008804924620fcaa66c24f298a094aa65c3ff0802082a835d1f720d60c82a64c343067e2b92a60c3412981531e03c9340a98b01e441f42f985f2530e0bf81f4a9830cfc64854bf84fa0c82a5ec36506ce0faaa5dc32123ee08142a654b9831a08a2a5bd41d2509519ea3391e4a96b15bca59c3f507d601d491854b180e606f2a57c33109f2033c0aa82a3045152b632c854ca9571c5c2a654a9840a43f2a53c33f23e152963e2835aa94719542e98694a9430d0c0ae549f866e42baa4ec6550d25526e0d981f2a8d71fc4a3554998256142c0ad53138bf24c4aa4bc20123ad52568238197008e0fd2a49c54d291606e4170549184f243a2a47c2990459523635a887ea9171c1c388854ca91305fc0fd54518c9e194c2a653c389f24f0a831c1d520c542f61d790bc913f1d7444f532f87664cba070c3d501c1508e2c19422a7ab0ca49ea52af877e4aba22cc3b908b124a62c08928829b0f140a653b38ae64eca8f0c34f23c11f8e2be87e2a89f154ca2853dd8ac2513a95ac44725694d1628593dca1d30cc4874526983ae49a210fc1d9043d41960209064a12700fc849475f80ca4d12235c36308d5179e3af85e690cf1d7c433427782ce09da0ffc16503fd51f6288947c8f730d2c3dc5469866a51a2886c041221950de2cc9436a0fb01b483e52bf89f64afa0cac5750329495e2799256a6b30f2c9ac47cd807e1f32973c32f25cd4b2e0e892ca90ef01ac43b5487887a19b42c3823b0bca192a964c735259110862b8842082030a7408054598ae65162823c055208d4e4e27d9392813b07b404e522987ce48a2461c0811185447602a911ca4eb488493a91d0a90b0d5c32c81af2409520e27684550a2d520628888c723ba23540ae947f84764c72a3ec3510f1151ee0d592e28f7314243dc54798e0e1c449eb53b3870613e49d95477835e194c90254758662030c15084d902a9139e2e884e6a8e704848e75471862e0c34113546f8a16048c0ad546d81a2057215ec353057951ae1fb84f109a151a636a877ca8cf0c6c187817f044d436e1278253013e436a414c33110520abaa32c33105e205fc41490e8a8c70ca4401546180a646a2a2fc6250f0151761ab86550f2d1486384852089cf030c19b817f05e247bc0fd831b01160244156811525a1108602682230335106620c842109cd4cbe2c080350aaa517497584bf096a4cbc1bd545d806a2224443921b25320deca2dc4a927e9040608381009093017c42440e18aaa4d6439b80e0852b493c14a545980a60e2a3f1c5510fc5515e1f39036a8ab131c26284b51c39514e2cd865aa8a315fc39885b0a89f0a2c0bd53afa75e0692a26c7370b61512e20e8626a89301dc0735447841a09baa22c5550792228a909c563242542662b180412131482e036920aa427010490950998f9a0a2c84c52cf8b1e01b433192cf0349510e0208563252d4b3601092cca4274a749099296a417163c905543f8ade013ca1f544180be228aa1fc4250715387e33192991c3e447aa1ec4052877155494e54398b1e220aa1bc5e90f1e1a0432e54358e3e128aa19c3d7285d50c62f4859b0d06197a917d22f0ee150be20e8806a85b0134a1654098aca1d2ca0453878f7a4e1aa16c5710446065a99fc593267d4eb69d68ab4a857120466144238846220aa14c56300821fd63fa9296a84f072c04454258a220572a11c55103a616baa10c5ab241a2c0aa0fd0f7283b477c1ad50b7810242daa0dd3410939506603980fca29f14448a791d92509505e11b8b4ea2030eec880537f84724dfc8935415857e323aa09c21b0cee09baa08c807281f1074115540b8aca176a9f6c70b093104a60208563281604a21f2c56f00920f949f6540d995e2d8c1338be0a817484c94e5283a4de4a0c3fb40b1881202c2a04c68b0bb14db62f4936ca80f1e7c3bf4009801202b2058c3af0076115c85e885f00121f5405854058ce610d422b43778e020ddaa01c6cd0d5950060f085d8a7ff089431652c18112) (ReplayFast.packedGroup 6 0x5ac0f843838ade0e0ab35c3550e2e57f2b34c40f184d599e194835aa46b48d40ad52818ec609e49405665898a12ec2618e16acc713bc2768b1292cb0c9c1948964acc313bc2768dc6acbf0ccca6bd1f729ae0c82b2ec8550a2d596e29d852f0db5596626284bb1655595ea319655865247c2b29c8c910dd594628283432c9f145c91a815cac9b131425d8ddeac9750740ae564989de13b42758e44ac8f055401584d5021d591625784c509763a1ab21c33f0c064f5291fc8d523ba08041a9923e847b0d340a4823cac830d141a18b40a5634e4c958938cac7f15b4315563da08e4c4436f842a847b477440d882302ae08f416055b5a3f21dc2a70d5b529c1548e27d9522ac370d24b0d52098aca4822b15c5750db9580eb1596031a9958ae35d962aac770bbc0d581c3057958e62ba86e2ac6f15c40cd49f9804609fc4fc552985e254a2b1ac5130f3558ce31086d30ef958c628993549a6f34dc2548d4082570d24095562f8ada1b8aa68c33729a1575e09095d6ac5b05541248224ab970d4cae5562b8d7234dab14c34b0a2204840a3c14702b558562fd9614ac4f0c94147562580a20892b11d2571cc5133e19487708863101c700423f91aa08fc2678430ac431c142368498ac3f08cc16046a98b3e1aa2b0ed3750dde586e3f5881f2a8958661a483511b51585e0fe832b0f65585635d876cac271874a4f554584ea55123b9c32d0ee5562e29785712b1d4c8629d9320a2230d44ac59110ac231fa440b828ea06b004c81a551786a606ac1a8851128f6545c17055e99a9e352c8a78cf8ab7748242f495e8a9b353647288c690bfa3acaa6cd5bb0bf25362addd5bb18c9517e19c945eac1f0ce4366877eac1b0ce4190560b85de0b82b04c1830451581e0c181f2aac3171cab05605844a17a4201c5710c4d02960528402ac071af4748560182e217cc11446a78d4e1b72affc1830c4608a2adec3512b7957f614082e0abf71a0c11455f983560d4c9025519868a5462238c4710d5957de1c4842e905f09d441745458a7e151432d55f5a3ba235491f55f38d8213cc0898fc6abe314242868e6cabdf0c94af2423f84ea08faaf6c32d262555660b4816b03e5555eaac955719cd03360c080cd04515566aac8ce12bd718dc66355598c725562af4c52f0cb94b5e09292d6abcf09fc171423f8eba1bbc11f55e5868a0d6aaf1c82b11aa4442af0c33f068a36a2aefc4f72bbd4df60f9937d03f1577e30f953b8da61dea3c0c3552a75036e27b87810efe183430f80daabbb16542a65557aaae3ad2aedc1ab04ad4b8e18d92e2abb317540fc55d5abaa0af2aebc349103647741608157033a034412655d5863651ea9bec04726f94b5e1a586f925ae1ee2ae9c2252b9b15c4ae655d1844e0134ae7c56b033157360238198ab97477446a82db063648faae4c56b0451571e416953ea47f0d4491f549986925262896c34b222d413e02a904e825704ac28582c5225a056a365c5670db91b1e115822704430134110451d8d96147436355c5868a445aa56c6572959570e2e981faab83167432d47e5866a1f943c155bf8a220d440ad542586a250929c0c663075a4e02ad3d5a7008e0ab2aa0d5411c2612fc71355bd86b6477c9ba55bb8c063932adcc39b07e502ee05d9332ab6f12cc6f255b5824a048459855b38c66034412842b38ada18a20c8c11703220acaad8d3550f2e144c394c5a10e5156be2d081f8aa3354643c552e38f1e4b8aad6c16d02d6093aad5c1b7250e01dc12855a9a25a0b0283ad31d06a2144483a55a7855a56540cb55a5a402065aad1c5710c5156860d78250ab3f09e436b86cf29254d763b3935ca5c7091c1704245848a4b8aacec5390c51566e31b8c48a97f1d94a5f5407866a1b54a035599897e3a0aacbc6d50f3e4e4a358c6b10f69032e27c83330195548619981172a4128465088a1500550b6e288835123ba235416d52fd86aa4bf2acac2ad0aea0ac2ac9c8890b591f96157857129b5051e3f587e5028d564646f878cab1f07cc0fd80730389532ea658320ab1b13dc30c8782ab17237c3f7946eab1315c4904558780ee04ca11fc34711aa206c11f8822ab0b445c62455838e1a0b8aac0c59f0e4955fe2e8869aaafb19443cb46098c9a1822abdc2f121d13f162868fc4aaf322644455577897e398aabac3310556088c0aa52fb868e4beaaa3c38b0a52013c112418b8662062caa355738a7a150c32d55538662062caa955718b2e1762a8bc6e70236545aab7c1db039e44daab6cc911576453c671556b88da1c1436794dcaa2b0d442889515263955a681481d71fd9559e1d99014aa970d44aa54ff79fee0744814556584f20b7aab1c071026555862dd854caabf0c6c112555d8b261c92aadc50b06a21ee40959514aab3191c73a55578c7639ea14cc2990641555613c870d05c1554e0218224aa970804126920501a218ccaa5942490530634414555180e620faaa7c5910cb955360fd81f3075701cc1d5554ba3b24c72a69c35729a5552628491e0aa8f032411252a7a54e0942aa2c1210589550e067952eaa83131c25e8e8ea6eb144494253378de61bdc3da9374837b4cdc41c81bd00fa127aa98c2792a0e0a843b29530aa7f0cfc1ad427b84f60414156551daa3a369aa9ec3290edd54ee38f879caa731b54a9bc7a5272554d63c495338a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x5bae1de83c91f155ba607d8fb2901b09bc406880f0cc6222c83e85ad0aa63dc2b73c1e903da3df2b72c7670ec65b7ab66c1e903da5b347be56e381de3c3ab70cf6900da3e6ab66c0ef03be07a4b6686631ec64b2c78556df8b361992b66c88703d2077c0f681c72d9a3df2b6ec7670eca05a4b6c854d1f1e15d43e68fb8adb7166433256d98ece1d940b483650aee1532b6bc55908f6101c1ba56cf84621992b66c76709ca137c26c81692d9e0d9cb6a85770d525b32b6ac7670ec63d8c7bb8583271e4ae47c0866728a55b467df938f1f215b3eb6796d12da61d843b18f791eee5af495c872f0cce1e9c7c356d38b02160c7b356d18ece1d940b483650aee15342cc96cd9f0a4fc439a85510b6a19ecb6656cf9ef23e042c08671271e16bc2a88f771ec61f7cb66cf7f07ca3dea905c23924155b2eb658f0f1e124fdc78b56cba532198c9658f6f22423d9ab64cf9d1f1e0ed476e56c78aaa154c7ca56c583a201b49d756c3842e4a5ab60c06503a208dc9d756bf88aa17e491756bd8aaa0ecc97556bb8b2216740fa56b988f6157c36456b78b0616c2b5ac3af080e156c1ca800125395ac62c886850bb54ebe2c193aeab2314441a790f70c8e1fbcac854d38c72227aa2bc4610c3a1a5a9f5c32f0bf648ba9afc76329a5493628284ef2c9d47ce282922ea0e700d42ad837a84430a94110506386624794a84865e900301c49bd44938926417a28cc75f27ce1f5c40043a7874e468c1e1918c874f0e341db96b0870f03142154271a38e1d0c2c9873f04e20e9c1d685190bb641cc1c390632012515c8b383b708c245c2831c3ad20c541ce008804920120f441df9171249a459a28cc3a704e21d0c39f83ad0a324024831c3bf22ce41249af4519838e515c0f681e722ce43fc8a083b70b1e45c41f2910722f641640bc87f30cc61d7c0789084874f09c43a1873f238e0e9c804804927d50f6615c8663223d0e9e39f874326be09c43a1873f074e459c1ec9048874f1cfc3a180610a320e9c8a0451984e21d0c39d873f230a471c83985d50ba2078487f85610066418c82c9107009e0de48b8838722f619e410b80c7185d0e9e13887430e7e0e9c3e4866325324b1c242858f0e861cfc0e7875f223e41f428c9084874f01841d3884d23e645c48839059280b00bca0251f3a58e12148f9908500ee051497090a8874f163c9dc83a711064212a13c033284d0e9e03b93b9039e051488f9395215109c639f874322b21cec8c2827120124d6442087cf006a5adcb579141074e018402e916721a641242ea9072874f02240e383a6ad5f017ca02c1cf01114d7e0a190d2874f050c83990d284e35adc3a1873b0e7e46148ac855f2d5e164cb5a917101ea41642048375106e20ec420929910c21f0413896b9074e459c03a935e874f00ec204940523024b1c8a0907300e6070405790d3046242140358437074d4b1e2c792c6ad73121400d91670912434c839914123e603bc8424271838e07b413890fead6b5adc3a1873b0e7e46148ac855f238e164c1f496b90bb61a34343917b23025ad49f2c40f00764f9444256b9ad6e1cfc39d87432d5e45640e381ed21fe419410a96b4ad6f1d0c39f91590b260eb4b5b56b1a32e0ec48d14db99b7215a43a1873f2d6240228e3d6b91b7105f6020817c9b7315942e4873f2d7a471c9c68db8a38f5af4b5d85cb0ad215942e4873b0e7e5afc5d093dd2bbe2e5c5a991c717255afe13596baa38f17f48e356bd8e7e1d0c2b585650ad25aecb5e915922f643fc2fc85fb24255af6b5d873f0e761d0c2e4856904d65abc6d956bbad721cfc39d87430ad217242e196af1c295a3e281968f24b95ae639f87430ad217248ac85932d6f0ec41e59009251e459ab5ac0f720b15abe8ac847b2309471eb5791c6ad6701cc0e056b187964562b57c47b23394b5e13a92d6ad5b140c19483450a2e5296a52887aad231b54b4856ab86ae1e5ab54c5bd07d558ce30690fcabe30c941ad508d81b242320afc35102bd5556176955486130bc4184532f80c24cba9eec3392c6540be28195f088e30d3c817403d807a4f72141c28308e15a9e0198006917b01b445e50dbab5a436a37ec7330df942ce1d790b2ad4b01dc97048bb80da22ea917c4ef245d5a8e26184bb1b6545260eb81c9229120a62b38828ad431c4c24c548186825202b3cc36702d659e2b4fc4c5095e3182b4ec4c5155527f615791e9055912de18682e2895712ac4fe84a513ed12ae25584b7146d44c689881cf1ff15a6e1a1946ead3359b42ee5235a46a145ab4bc5a30a995a5616d88c6ad2713b42758ba4a2bb3fe41d98ffaa2af455c1da915cad230cd43c1568facba237ab46c50324b95a2e27d8782ad130d1444f526987a649a2b43c13309355a1676a81db1ef913065ed84c117455a0e27684eb1b7d5a0627684eb196959fe27784eb149959f62b8862eacf71f742155647897637faa87c33329da543cb2356798b464f5a0a7c14f23d653b2b3bc5670ad60abab3ac4ef09d6378246dc32715590b1e46d82c69bb312ec2578dd8ace712ec2578e88ace313b42758a0cacdf0cd49e38782926b12ec49a556faade59bc0e88feeacdf55bc7ff53f98a664fe2158c3332a1e0ac4157816929d959b60b4966c8183030401540598ae201629f4c52f27d152ee19894ba9243248412d891eacdb) (q (ReplayFast.packedGroup 6 0x5b6c7cb43f9ad8e071c02f91270b064cf415c8849046221e42d785b10cce1cbc359944f10ce00d41ae884904c608cc0e3805f224e160c99e81632d5e1f2c985921b28760fe499c48678eca1d8c7cb91fb1f251ace3b186611f950fe63b087630d721acc43183f910ce236497d8dfaa64700d49a852db8eca1d847a4c2a52c71232e2bb87650ec210e615286e28847017c0c485830b8207ac0e39127084610e47d6867b11960a941518fcb1e5e154c01887e18b5e1f84b5748cb80be449c9658f170aee0d942c1933d05721d9c27284df09b21d8c0b48f491f9a1aa47d092c1280a3bf42108fbf2846221c94c92c7024a3d1c03b88caa5831f249859299111a4b1c2da84850e5e1c9a7a4c05f224e4b2c78b96d90eca1d8437393030b4a3d1c03d88cb1dfa5014985888d289e16d47e58f438e5e58aa465c05f0842027c7df9259284604144468f2f26164e1221cc42303124b2cb6c88490462071c2c1805f267a17043b287610b3210e482694051e923d0c43c944f084a4b042108ef711963bfa960c7650ec23eac7e088cb8cf6232cb1544258aee1d9c3b082a502fe3f0477f84250c5d3d0e0c481c70b82160c02f933d2596108cb6c859908720ae444392991e853d2602f940505723c6c7d88f010cf602240188f330546108400b9423110e4a649638485024a5c1c7a4504d8b061d943b087630f924c2c94c888d258e198433385b50b5e1cbc378855311063f4221cd6d90b32166c96587650ec23c3c7d28f9b260619ec79f843926162234a2785b51f461cbc441c2a52c5510e603b805f280a022477a8031013e10e47934423838e017c893818925965b64211888d26165014441859b209a3c3c0768ef4a09b5b640e381890b064b2c02f91270846221c446930b280a220c2cc9299267a0ae47a1d2c7090a160c06e81450a3e3d2479997071e35220e78b80ed1df9108e0e3805f224e5b642bb8365031217040f581e90ece13943b284df09b21d840b48879084616643548fbf1f421074317889129863f2c39e962a884721e402f91272db2220c2cd842291075b642d294331f7d21e633b942288475b6442482310ec6169433086670d121a0ca118fc8831317040f581e9038e05a476e8f6b03124c8c960842306ca0154b6c857b0b3616647ce8fbb10f23d0c826880511063c4c96d9352a09b212c28f4423a5824c8c2e081eb03d23b747b5805f038e1d9c18f83190ec63e3c01a904d049a3c4c332857b08454136079904ca6a7017c3b387632e263eec2c681a5267a08c4332859b1f3a4d4c3e7c84d0f9e5aba9a9d353258d5c4e3b387650ec616648fd8665057208c40d052c1a09a4c8c2e081eb03d23b747b5805f038e3edc893880526164b047c7970d806a5aba960cf6b00be3edc89388052616501477c804d109616240b483650aee0e447ce9103087a03747898f4325b64b02826d3230b8207ac0f48edd1ed6017c0e38fa9209a3edc8938673100a4dfc985820d011200d40188f8f1e560a8c88e504d8b8207ac7d4932303123dac0e387670eca1d8c0b49095209a0d9c2cd854d0cb615c496c869aa09b07ac0f481c71f3a4134b6c97032e1a3eea826c1eb1f3a163c0f48edd00be071c0b4853d0b323eec43c8f432e1a015496d96af209a1f2296dc077005e00c477c92db1e555c367ce858f1dba3ea402f87631f1e0fbc01a96af11761f24717866325324cf437c92c6a12b3dac3b3831f06321d8c1268f130cca4254b6ec59b1f394c8e2e081eb03d23b7499183cb1f1d5b263b3831f06321d8c2cd872b049a1992991c3ad0fb906262e081eb03123d0c0f581e902863b720c4c5c105de0bc40f58f6b03d23b740e3970d1f1e00d499183cb2d5e0d9c0f48edd00be071c3b3876502d21f2c3e4921b0cc6449c7db859b0a9a5b740c492dd1e554c8e76e8f8f006a3dac7ce96c92582163c01a805f0ec65abc3e48663253206949638231090a4c8c28f8fbaa5833dac02f92c11f6d5c3688e970d2e231d047de570d9ed65c247ce8fbb2e1a3be4b87c02f255d5c36b848f9d00aa0d940b480f91f520eec84a8f1300ee027c01581051e5600c49575709841a5b6402f859b1f6e5c2477c82231f6a5c2e336937eae135b642cd8fb7041a017c18f8313015208ac9bf94330ce63ea2b83c07724b55c160a28f2aae071d943b187230e4a121415c85e2ae031bb47ea45e38bc64b1ab7fc73f1f315bf639f8ee6ade71a4477355dd8ece1d941b395dcacb71d9c27284df09b23e5c7c583670d51540601780311dd541363319299223e06948268396930f1d8439787312cb63e0a2e0c5c11eee5b64a808f7d0b7e16ec4b6d6f31f0d17060f481f903d23b54b7e8f79076a3d8c0e3831f06321d8c0b4856b12da16ec2e08591049e3e0411c920b12ff32cc31b8cae92db3d8c0e38767063e1d9418c87630a9a5bfc1278f810472482c4c3896d0c6e174c4bf56ffaae61a147c355738ec655cab7ec7670eca05a41b395011efa15acaee550183d25402b7dc40f2539514e3b3876328a55be6397928aadef486c9ac56f58aa219a42d656f38ec21d8c3d356f18df23e12b73d6e71dae0efc7c556e787620f2c76c56cd877a3de26f9c3c9079e3e320f4d6cd03d25b9c1e780fb1ef533a639a8f8498db31b4674825b1be55bbe96c8692addb5bb41dc83c51f155bb67cd83b31f19) (ReplayFast.packedGroup 6 0x332409186731ef633147d4934b09454c8e1dc8f111ed23a6c7d6530f8d1a176a767c3ad1d9d32c665883c307623e6a658cf8b076e3e324c3c3ad130e07a4658526b80aa0c7c1898193033215c411541e980aa07a24c3c98703120f547c79259831205a42bb88831ed6015482381cf2e1141fe1249704900b1cbc3988f77100a3e527f4cfcd0e623f2a7a1c5e50cd21812658c987075a32c2767c05520fd3a6e33881d100ca4dfa4c3c3c9130d33be02a8096930f01540c483cb1dba0eb40f4c07520fd06260b4856b2bb9015602a8189075a48ec4c34189831201540ee81e91ef1232e3448fa683d305a402a88830aea15c42d188cb03d207740f081c70ece1d8c7be8cef0cce19dc338865b1f7d33be01a8f830e6e3fa495448cb919601540ee8f769197062402a81dd02d2232a636c4430b4602049d04987831201540ee8f7892db00d494948cb8aee3de4441c7670eca0d9cb4b41e980aa07740f48ed490f3196c3448ee6831301540ee81e903123b522e0c4ef2d59088e3b387612b46189c11184051d9200eca1d40058bee001443f43f98b3a1d9c3b184370cca092c765418980aa07840c481dd1ef90f5e3448fbc831301540c496d90b421d9c3b2857706ca4b0c1e081dd038e3e047c28671130e0fe20c4c3c10b02018402a81dd038e3ddc99196bd25721cbc333896c827b1d943b185a10e4501560f481c70b82062409e8ed300aa3d941c8932f1ecd0e461b383cd0ece139426f84d902d20e447b986a90ae215d47b68f710cee4d6439b8fe887230f342aa80350eca1d842bf873527e222d44448f2124360a8c95496391ee101560f4813d1da617040c481eb038e1d9c18f84e50626137c18c84d902d20d942bb96d900aa3d9c354859b1ee6093c7b7867101323da4a1983910456447415282f11ee25bbc3988c6c81330f4cb6c859b1ede137c1b281690aee13643b384e50d523dcc39a926b11121f540a181451e723c84082807f0546496488e814b01320834777802f01590156b6c805503d204f476985c1031207ac0e3838d00c20f041eb83f31ed219ec22d84351ede16647b9873507f34edc28f43d7827a071c0c481e91da60f041c696d907ae00bc0188eef1e42107ca2c8f710aa6224444392990a3e3dcc2cc80f32d950f5e09e81c70b8206240f48ed307820184b6c81eb0eca1d84957808922323dcc9858f6d0b32223420e8f6f11224fa49358f7129863d0a09ec18903d20f5c43c8ed9077a0f5c0f48189038e0fe4443866310f23b6403691271dc241f411888cb0b323b949818ecf0b064b2c765888305724a6409e92c691971d9c3b1866490f321e41eb81e903120fe444386630b06071c3b3876502d20d9c67788cb0b365b94b6c854d04623b5c2ba81a5001a11ec77148cb87ae07a47708ee703d217041eb81c707f2221c3319127000208e40c4867111960bc4677888b101e222490d87471dc64aa476b9447223933be1eb81e90b82062446582f1075a0c7c18983c9079e3b5c76d85770722504488e48cb838e07a40c4858307ae17041fc88870cc6220c15c8879253222244028ee30aa633bc76c88cb075a0f24658c7dd1dad232e77182b9261e3b9434f83672436058c3b387650ec205a446596d90a9a3b5c2b8835d08f63b7c43f8e9b0bee0dd2465c2b9261e3b9418f83190b36093c77088cb04720e6c658530f8eca1d8cac04cef8ec601b41de933b258e4c3c77248cb863e0c643b1824f1dc208e467786f919b9220e0d1911f046208e476c96e51dc121e60f485c107ae062439788050e6e3b8a1fcc1e907ae1d843b183f90e5e1eac77348058eca1d8444144258ece1d84333867b0cee3b6ca258ede87f30f5c0f483f91dae15dc0c48583038e1d9c3b08425264a16d476f86670cf6189c20e8eda884b0f5c0f483f91dae06242c181c7075a10942d685511dbe50bc1e78eda884b19ec33b8edb285e3b7a1fcc1e907ae06242c183f91dc6071c210c73725150fe60c485830b82071c3b28761054a5be4b1543d78b824b6c0c483f90cc6221c1eb83c1038e109443c88052616017ca0285830ece1d84b6385af0cce1084a278eff26a63f02210c18907f2198c44381c707ae0f042c185af0cce4bac397805f0b8210944518879100a4c2ca02884b258e12143b188cb289a1c9c2cc82eb2da2108477e544d8ece1d8400b8f0126a7088cad148cb8ece1d8c32d97031f9910962e0818907f220149858663110e0f5c1e088cb00be071ca02887911223bfc21284211f810f5e1fc8663110e1ffc90d81890b0617040e387650ec20f5c9a985770872108eb6c857706ca1d9c27284df09b205a492d855308463e8c1e9867b0d5216d439a8fd087af0f5c9a9d2db2d8e4d4c9c28035079a12fc1bd53858e6e3e529a9c3d52d6d4d462aa83cd26710f5e22183d71196108a1ebc8cb0b060f5ca19942f1f460eb4a2643d78fba0eb41eb88791f3d4bee7d187311f49496e92d83d30cf616ba92dc76709ca137c26c8f9b1f5e1aa42cd8fb11f5a1cc433885ac87f306241ea83f890cf4b2c89386b39f5a3e6c3958f10884715442a98fc11f5e50cc7d143f98b824b6c0c4842307f22234985970d00be071c0c48423111a4c2c4439299224e4b2c2c1933d057221241188f931e1a1acc9818f3d00ee5b947c592c7090a496c04480311e491ace7c987670ec6))) (q (ReplayFast.packedGroup 6 0x41fc2ba8a6108fa2e5c49b8d10a0ff02d428c838d130e015483f85a707d611f45cb507f816a1464991838d130e0154a1993bf09022e5c49b83eb20fe01543b387650ec205a4a1685711df215342dc8626a867044418984d901520552a08c5810cea4ae29dfc0551f8250b477f53b78ece1d845b886269e632eb44988ba50a9a1ae42de8baa856311ec5cb40b5816a3cc40288055056214647bd53ad80765bea5b8c68b1f6502d67988b7101694d463458f02a0ff15ac4c380550ece1d940b48fc120fe15342cb85911eda44563ef8fbea0ff11ec49b4b718812101c5b88ef100aa50b47bf4f4981ea3bea5b8c055146e0a8c2b882dd01863bea05acf3100a214649918055174a02d4158c2a305ba030c93540b59e621464991805512621d845d6898717260924028838d0ece1d940b48f490d721b045d58b71016a0fbc2b5937e816b24c418f84e5011a0ac405a80ef014d3d26798805504923e0a798c51926460e344c380551e523c945c98f23174a0fb423d927d1e613c9602a840708123ab6796942d1dd53446b54854c927f173ca5e4519930e01543b283130ec20c7449f8ead0b0214642ba824914c21cbc37182a51a224cbc45a8ecd2b4e3c9479987391e693c961c684df09c61b9c24384991e922e62688c51900aa092479280fb1a213d263b3876108c6117c3138cc49a23051476b45199d5a160449f8519071a261cb638f49270a16c444392991a2203eca2d8ed69e933ab449f932f1e9211ec07d8ee29e9324fc28c838d1a23261c02a8d109d5b24fc28c838d130e01547c78ead1f7211ec6884ead8a323e3c49f838d130e01541248f2b08fa34465cb8b6f81f60fc249fc51900aa03ec49f8edd20fe2dbc28c893f1f1e03ec76e838d07e2261c7dc847b26b2385c41b92990a3e3eecb888f7c96df146449f8f8f071a03ec1f889870ec21cbc5308fb9269e11ec3998d111efa3eec15181a91e5524fe07d838d0eca137c3b184e3127e1cbc39b873514c23b8c7e881d311723dc2530c575276d24fe07d893f03b63b5a49fc51901f61d943b096851e92146407d838d07e21604b428555130e01543b2893f0ae228dc0ed8ee31d9a11ec0e887cd13ee3b4c90d93f311124efc770493f8a3203ec1c683f10b025a141af8987127e076c771493f8e4e11ec70b81db1dce1d0433b80051dc91c9e0ed8ede8d63121c7b946418c7a18dc49f948d177d163e94c86630ece1d943b1892d174615342d085991eca3e4c881864720f906a67c7855f0e4a3dac036858f02c60d7c3b0876309021f3441b86632532298496391030b3212147db8727057206a432386411d3a1ac474f47258eca1d8c2d082cf0e4929863b287630e461c9424282cf258e3daa361cba1172e1b045b740058aaa1a7c39885ab1112486c456935106f60dd436180051dbd295e3b1866091573c547c880670aaa22aa51bc051222928763b088e38ec61eb239dcfbd0e623f4a31ac0c323e914662b58a370a32118c22f932514ae16f40b487650ece15ac2a687630cb60184530873b1d5a18d4520847b2dfe3e5a31ac58706be261c3b08a1d0c6e18d41ca8a311442238c42286bf29193ab63b08f931f7e11ec5068a410bf2293239dcead0e7e1cec7e94ead9fa21d147ea4a61871a137c3b184e30dce121c24c93ad14b2298431b8a2294af14642b5846300aa17643b187610f4e164c7ea85190ad64edc23180550bb21d8c22f93250b264e8451b92a5275a179475684df071a138c24c857b0cda295aa02c6b1106d3ab62ad85591f29295e1af84870a3e3aa47568a5710961ba443153a189c6137c1c684991f823e449d08016a76f1d943b086daa75b261c02a8f931f7e3f3401a855b0a3e211490d92a921264c3e7e582491e5d287602a87610ec6287453f8a510bf23e4423e847b24ab3cb41248fc09c5b073c7ba451981e61462707ce0f0c76191c7164e0f9c1e18e4706451981f201542b5884306320c7c12989870a323bf4774823b087a329a28cc0550ad6210c18c831f04a628dc4c384e50626137c26c84e30a3208ac81d801127c24eb492a8f930fb63efa28cc02f00aa15ac4218319063e094c4c3876709ca137c26c876109c61a34992930f2b46426c202857b041a4eb47b79255039e14629d6d09f1e12073c9a9c23916c528de07d8a36998b0c7c1898cc4946f15ac1c6805509be138c76b96f326a63b8c51b85d90b26126477293a188f61ccc2438e86946f28dcb7e8ee4946f3b8c76b856b071a261c3b3876509be138c0b486e7093211ec2438e11146e4dfe2de854ca6a715ac3b287610db61d2476a53258ece1d843468626956b2ad41dd83b51f192ad676d83af1dad210e2c88842930f2ad44c383ad0fba5b9a991c05509ca1364214942d084d4aae79c8ed907a23e6a79cc3bf076e3b6a767d2ab1db60f047cd4cc581ee08aa55ac98701f632c407d8ecf130e0eb402a90470aee5b64403820d06320c7c0378073049a01c418987632172198455a8f9b1e1e3d9c7d0843b19892ad618c831f049a1d8c33083ad26462ad479c8f411e0a3d1c21b8cc58ce608dc6644ab586320c7c12687630cc22ad47b48f091ede10dc339823b19912ad63b18661156a3c4478b8673047210d46644ab58ec6198426f8319063a138c11b8ab51f6e3eb42c9843705d2128c9d64ab5846e137c271843d156a) (q (ReplayFast.packedGroup 6 0xe343b18fb707de16040e992711c0a4fd47c08f6f0e5e1bb43928fcc8bc70e4c20385f30a360e5428c93230d2a199c4c38767063e1d9418981690ad602742c584370bc63c5a28dc395071a14641c99323130e1d9c3b284df0ec6138c0b484031f7e101c28d8fb70ad619e450b8e591c0215342c985bd1f9a395437684991c95146e1c983950a324c8c2018fbf080e0e344c380550b4e19d471b8e01086e0fbc78b80470a3614bc0cb831f0626178e074822a8a37169c28c838d130e4c8c70083ef016a015426f84e303a23e047b7841b2776128c7a38fcd091e392a1cac51907264c8c21a83950a361bd42018fb50cde38dc28c932307260e341ca84350a36261c37a84031f6a19bc70683ef08123bec2f1852f00aa0c7c18c85f500e60704452c0e904a5178e1c984090a324c8c2018efb00aa3dfc51b82211e4a3f042408e6488071d9c3b084028a3714649918393071a0e5421a898700aa1d9c3b2876102d2199c28d942d0ae218bc2f1927713e228241f784091de228dc93e8f251dfe120451045e3872610d402a942d0a324c8c3b387610ae218bc10688a5016a261c2f1840903b607447788ec91dde28dc93e80470b423c9477f81991e02212e14394f48bc70e4c21a8055285a146499187670ec215c4317820d114a15544c3884b253a486c2f148a581623be2425c57100aa50b401f803b1dd6211e51b8ef08bc710d44c3885f08ad146e28c932307261a541cac4350b0e261c02a8767063e1d9418c876302d215ac2f1854d259a27c45198a09080e102442586670b9e0e5451788a5038208c4129851b25361214376813d002d146e51784070eca1d84422884724364e0c325851b125a1b6c7e0492d880e102477d87611462261c35c933901d23b7a452c31f06323db4127823912dd212e3398a2a8bc715ac21a87670ec2165c2f186270dea17d618f8319049e17d237ac4070cd638da2facf6d0ce608e466445e38b2e15ac4c38767063e1d9418c81690cce16e42c5840708120e547b6824f0472329a1cac055285a4d421c9c51926461d9c3b085e31f1e15ac1c98f910c4e1a2c7cc43938bc63e3c28c8f8d0ece1d8c1c986670cd64ff47c943938a323e344968f93086a24b47c985870a320e4c2f18f8f0ad63e3499189870ece1d940b4858b0bea102c4528ef310960e5403086f4925b0e4c2f985e31f1e15ac02a8767063e1d9418981690b22153400c8197045601540578f65016a073c37ac0e91dad17d62f18f8f0ad61464991898700aa1d9c3b281690b1617d42bd85910b2e3e4c7b285e526e117d63b387650ec215349668a31145617dc7cc86851f26161c325823104724f847b2458b9c6e37f450485b90a990e4e2f18f8f0ad614647c689871e1a10dc1c985f5108d0e4e03387670eca1d8c8818395072644847b2857b0b1612147c992c31f2e196c4f885cf0e4517d63b387632706521c7c985910cb61a147cc45e38a323e3405a89870b02178c786858f109622344c3805503b6074433d8f771dae3d9493e807326825b1c7cb88050b55178e2f185810a323e3405a898700aa076c0e8867b1eee3b5c7b2806f24fa4d04b638f97100a16ac4439299253621dc24293891e79178e28c8f8d016a015421a84371f263c3405781d11ec9163e033843725a502d628c80b526460e344c380550ece1d840b4858f1f2250b42b886271de6178c2fa83ef0dea3e4c84f80ef1e19178e2f186f58d023e622f1c92f1f19163e28c80b51f1a4c8c4c380550ece1d943b0876302d217cc2f18f8f0b02154433a85af110e24c44968ba117262e743018b530d2a24cc2c792c31f2e1bd47b24933930e01543b08575031a1b0c7ca49318bc614641c683ea8deb4a64331835f02c6447c96386f50df21ed45ee85f7175d178e05a85192646261c02a87670eca1d840b4856b126617d42f18f970b2615344a289310bf22502499cf8d0ece1d94496854d0b2224be7c984351729178e2b58519016a3e3402a87670eca05a42fa85e3056219ac7c985912ae615322f1c16900aa261c28c80b50ad617d47c687630e5e19e45ec95710dde1bb42f18f648beb3e343b387650b723e642a686851f2610d449942b1856225049bf8bd48563173c2dc89430a9902d628c932306be261c02a87670eca1d843b18169016a00fc5b8855b1a2215ac158840717262eb4498892f175e4a742a688370af616f42c885930b722eac5d4866b0bea3f3437487b4856334442b58b71016a1464991898700aa05a415887650ec21b6c3a48f7a85631d9c3b287611f5e0ac42408f31178624dc2fc854d0b722efa688cb71016a00fc28c9323130e01543b08d110aea41fc2c090951f5e12045e18ba50bf24bfa84ad293241a504283fcfa91f72101c2408ba49a232dc42ad80b5007e1464991835f130e01543b387650ec21d8c0b48d1120fe3ea42038bad126224bc5d7929d175217d42a688370cd615ec3318fb70f6a4b0c2cc8f6b1f761bcc88f507f9a222dc428c838d130e015433b83eb1739344605a89870cce41fc3338b710ab617cc05a803f0a324c8c1c6898700aa1d9c18f876506263ea42038b9312624a741f7883b008e22640cb820d26323edc961822b01d242525b8c0b50a324c8c4c387670ec234447d585710c4e199c5b88fa920ff160423e92fe9a2302d428c838d130e01543b3876502d2) (ReplayFast.packedGroup 6 0x220c2b8923b07be1c9a0c7c1d103b603ec76940b5831e02d43b3876103263efcad1846101bd064e4c3938f1112486c0d1898700aa088c0cb81930aea3f043e68f2d05463dfa111c31309b2014402681548347261c02a931501be00b4a1e418f8006261c02a831f063205a47c88f930ae2220cb2d8f65049e201411c889316c6017c1ef8ed6816b0d9c4c3876709ca137c26c8169016a5b449c7857111061aa4b6a8fcd25b6513c7e540b59112486c4c38055016a3efca168efd007620d4954930e816b222490d8555130e01542be8671016a2e741ef818f0ae2100c1118405006a4a720c7c0551dbe20d40709254816b19c42be83670ece0c7c27287650626137c26c8169016a167c35492770aea08ac7e080f701c23b7a05ac8870cc602d41b38055063e1d9418984df0632138c0b490b70b464cb4040888324ee063c918822b21b604bc24e40b5863e0c4c18c824f016a1a3c1158f6d01ee08e44248ede816b261c02a8f75047221245b183df1dcd02c6001898700aa1d9c18f84e50eca137c18c84d90ec21d8c0b493231f363e341b381891f5202c405a8fab0ae2189c93b88830d5215ec2cd8f69049e3ec47d681d104724e3c5b68b63110e0e6c3318b670df2068a05acf7b00063e6c0c48fa9016a3ebc39b8f8d0aaa261c02a83931ed24cb491b82b9059e3d047d8869f0afe19dc1cac5ab110e4d9c462439380063e6c0c48fa9016a3ebc39b8f8d03123ea42aa89870726222490d93ad1dee19dcb6080eb1e210e4e2c186770b5502d63b287610aea10e47bd40b180063e6c0c48fa92646261c0588ef701be3eac05a83951f5d02d605a8f7a81bf1d9c3b0967c816b1cdc7c6840f016a3e343b0847b1c8902d67c68555275a486c444840f1f6602d43a08fb10afe11ec2d585fb187102d610d8c3e8163000c7cd81891f523e34991898700aa50b402686df1f56065c14385751f5e1cdc7bd82a31e5212043e69387001620f434f88af1f623ecc28e87410bf217ec61f400b8aaa1f349c3921b0a4a2302001c519016a0e4c00180b11f52037c7d7800b130e0154a16857103b6074476d8f7b1ed2011c9dd8a3724d63ec44258f288017000c28c8fab01623ea42fa8fad0bca02d41c980df1f5e15542c0835f130e076c0e88edb1ef63da49dd8fb10d3e1cc43f18889110e486c43f92990f9a002c1cb887722423ca42428f412d4a3c422fac0030a323eac05a839301623ea406f8faf0aaa16044c3805503b6074433b8edb1ef63da49dd859d1f62106c3988f410b564c6c43b439580aa06547bd40df83b63b6c93e8f7a8163146400193230ad64edc2b58003072602d428c838d130e1d9c18f8765063205a47d580b11f5a037c2a685930b2e3ec47b496e1072a3bdc1278239039e3b6c7bd80e924fa1ddc7888faf1e5210f4a1543958ab64eb441b92992675037e02a80192076000c28c8fab01623eb42f285870726156c1af8987063e0c4c3b0822b1f663dec3bb874b04423ca47d784810f9a29344729405148d02c6001851901621a147d940b18ece16443b1865a80070e4c05a85192646261c02a87670eca1d8c0b480b101be15ac2c8854d003240ec1ca865b063e0c4c3338685045617d420380031e3a02bc71680e91dcd17d63428fc8872b1d9c3b0867f0c4d037e1c9805501be101c20483951f6a50b477c439581620e4c06f840708120e5402a85f5285a1a0478145f581620e4c06f84090dea160420383950cce02d44c387270e76074421b8f7f1eda22ac9dd927d002e1cc47e043958a324c8c2018fb50dea06a206fc0b107261464991838d130e015406f84030dda3ed40d480d10cf238041f780e91f7a3be42fa83948ddb146499180df080602c405a838d130e015418f83130ec606a437a80a904561bb402395a48ddb1c9c1f786751c0106a63b3831f06321d8c32d86610b3a093206fc0b1130e015433381a901be50b477c86ed0dea3ba206fc1a90cce02c41c980b5130e01544968fb51df2000c78980af1ed6073c0748edc8007156c033843708ae42cc42f885d0006225c90d92990fb25ad406f852304b21812496c0b10352199c05a89870dea1bb439dc581130e015478a851b0b3a076c7658f0b277649f420d8f1b1e323c14398927b10ed1bd605a8055015e1bd439d81db01d23b4a39dc1d101691bd60e88eee8ddb10dc84e858e835306a41c986670a324c8c4c3869b072a1cbc96c45f58e5e02a418f831304561d943b18fb51e26156c9d6821b015e20dc6218f6b25324b1c24286ed266a3eea1cac0a9063e0c4c115838d072a3ed410d83eb184d06a61c986670162261c34081a91f7a0e562c08555284106a628c93230ae202c405a8055072a3dd40e78f75016a074476e872f016a261c02a81d11efa49f451b8fb90e763cac0d48fba8bc7019c21b90bc8a373c4c0e88f08872b1d9405793f3141210dc78e40b1872602d428c9323130e01543b3876102d20e5428d86670bc63efca1685710c5e3bf41068409016210dc78b85f51dc21bd47db85810aaa2c0c0e8921b1f023dbc444927d27763fa42d546f58d163f3a2fac38d0eca137c27181db039e3edc7c08f6f1eaa165ca6384a31e8e49dc7e6848f141d178e1ca8519072602d499189870ab6101c2f18ee1006a4a7441b921b253222242fa81cf1f023dbc3bb8f551e5e04fc7a345f59dc2)))) (q (q (ReplayFast.packedGroup 6 0x261c002800b00b23e3c0778f1301ea1f6c77c405980b23e4c0b487650ece0d9c2cd854d0aea002433a8551130e4e140c78f650b0616ac445880f0cea1544b6081d11e1a5b94074823128263bca0c7c1690eca1d9c1b3859b0a9a15d49c28f95001219d42a88075130e015499682b91eee48dc9a08f3d1f2e15fc34f839480b305a402c88830aea261c02a818f1f9602bc78c87db01ea3bfa0c7c0590012101c221932300ea11ec058c169110615d402a932d0b4648c4058873705ce390a058c05509be138c91b941a80b3002420386750aa217cc1b384432646261c02a87670eca05a402c859b0a9a15d40588f712dae11ec070883b174a148c44c860504ca36fa058c1d101610386b6b87372436222493840b18b06166c33a85510ece1d8c2d7888924364a4c00096cf275d01667b7869503a22ea2005c00506ce00242219323130e01543b3876502d23b747708ed70b36101c2a685751dc61cdc00592711112486cb6b400b9dba160c2bf8ed31dca02049a0968507ea2e4a002c00900163b5c203835d1dba15f42a8866b0c6617cc1b384432646261c02a831f06321d8418e84e303464f9434a8cbb1d922ea472b818f049e0134b42807b246e4d0486d92db021e3b9477182a3000a1b04690400b801219ac31985f308864c8c4c380550016154434a80e1080e4f940c780e9016215d402c8efe831f2ea4319831f0632094c85b8cbb0476146a070c5510cd618cc18f831901c203a41298f0d216e5b047b240e18be60c7c189822b1de6102c10d8c3c80b30164b6b40b1808e01540cb820d0aa20024001898702d202c4b2d8ef3100a102c3f195791e8502c60238055032e083426f836702d213643b384e50d5215f42a88009130e101c7a1889b112e49444448b0324e21cd4780400b801219ac2f98f8f080e3e3c319800908864c8c34a800b0aea3ee423d8e408017261c0048443264638043198055063205a444194951ed6481411c8cba8013000c05880090be6002c07081951f3a063c76e419583123b64662809c81c3002c05880090006261c02a80e11f163e741ae855b0ad60b743bb92db1e4e3e8c3e6883701da3e9c348874b0bb103b62bd85910b26165c7d08fa51ece179434f81630f6903860c4800b1efa002c0ca818901c23edc7c792db01da3ee47b5805f224e5bdc3ff419583120214b4281cf01da3daa070c00b031202c43b387630b360f5c32d400b8162000c00580e11f163e4ca2986891f31038600580b101c21d9c3b18195031e3b842cd8878832b000c07d8ed881c3002c2d380b10006261c04280e11f42065416e92db1f460fc423d88cb1c290b760018f78832b19dc00440e1801602c4004855100aa065496d82dd1f9603843338a1d1f9d03861ba8f6f0b0603821bad32d059e3f342bf80e08443074c11042dd8ece1d8c2cd86650cb608c433380ed03b6261c1c8822180be4eba0cac367016200243b3876502d208842bd854d0aea19dc16e921b03290b762d380852d0a261c44485b504db1cdc7c142218b4e0214b4280090aa2261c0ca921b111219dc2d74195a6b201547bb8f83106a09247914059a4361cdc44487e2801702c40058059031f011c03a83df19dd0166058800b0afa00243348551130e016476b81db0b5e221c331818f1eca03b47bb418f84722122076c05509be138c2d1932d010248dc167849d24610166058800b0afa002433485510be6261c02a93e501da016476482211dc6065490d8889271e16ac0c7872f0e621c94772419586ba15f44c3805508f64aa400280011dca228c9cc8ed280b3261c2a893e50c6617cc02a803503b64e3c444888d24364c2c02c898700aa0c7c189822b032a3bfc3e68eeb05460b72076c0b10012261c2a893e504da03b4778426d930e169cb42938f1116203c444921b0162002c00486690aa201543b0876306ea41cc20681a317862f14301826d2d5a2ef2076c9870b4e5a149c7888924360154076883508f63b341248ee2834708c411c90b71da503b64c3938f111a4c2c058800b0c66015401a8058816b2e5431986472476093c5b14059863e0c6407696af0112094c02d90b71e11002e00485510006261c7c593e51dea002c9c7888924363de44c3805504423e8c3e6814b1e4d002e0018009130e15447c593e51dea076c07b8ed88013000c4c38055016a3e2c7cf942d0ae23bd401d83e91f3a002476c804703320a1c02c8fa10ce2068c0e88f791ece4eec93e82a31f4a3e8c79387310015068e02a942d1dea00ec1f48f9d00b23e844c3938f1112486ca1d840508061a3c7d3405980aa002476c8059041a50b477a803b07d23e744c3868308061014a1d883b0fae4f9c0788f0e80130154a168ef500760fa47ce89870ece1d8c0ed8009271e3e843418403034610147b3943b08731c04b5741a38d065702004c055285a3bd401d89871112223490d87d52616068c044820d00110fa62b88987264a1a341f48ed908723d9c22f909a88731d9c3b181cf00be5abc3e48663224e4ff47d043e980aa0fa42ef8fa70e963de205ac98700aa1d9c3b2816906ce062405a8f8f1f6a50b42b88ef91106153401d8f6b0af6166c7db82390726108607d8edc8727073c02f90e72d5d02d61b387670eca1d8c0b480b50b36153432d85710d123f22111d23b2d91064e954920d084102d60b480b5031e) (q (ReplayFast.packedGroup 6 0xc40ed867b01be496c7b3888b2586203c7d0826f27c604fc1188f0f1e7e0b3498f409982d2000c2bb88830312058c0ed809900065b6402a904f0312076c0b182a500b20014221857b130e017c119808926162234211418980aa000c8278163054a0164823820d2db215dc4c381691db23b8c0c488830b363b74769867b1dc21cdc0e881a315b5058e76a805900065b640b185a31ef1058e02c800500aa3dfca168f7900065b642bd89870b3606547c0818f1ec501661c6844300065b6402c859707e61f7202cc0032db215dc0b18059084a19cc76e85911dc101660b18667000a000cb6c898700aa19ec33981971f6e3efc7b780590b2650b415d970f1f99065e00196d90af6261c02a87630b223ed47b5942d1df200bc980839282c7261c00196d902c6065c002857b00aa411c3b182b10b223ed47b5942d032a0e4c11886610c3a14a2158c2b11ed63d8c3bb81451e410ac600280032db215dc02a9047130e1d9c3b28169039e1f7c7df8fb7285a164c15d8fcd005e22ec15888070c3a2e720cbc31f06323b4c76e8591049e3b8421a8239194e16e46644163930e058c0cb8ed31dc207443ef41978b4e0e3400196d90b4a001402a89870ec601840ed819705ba022401782bb285a445216ec7c907b24b0215dc7df1df9065e00280551eda3dbca1691011ddd058e00280032db201542cc816303b6065c7b68f73285a0654957419783b600141198987032e5aba119c0030aee01540188195285a3cb451b8f7e832f000cb6c8599130e1f2498586632532223488f907d258e16d411886f1209a3e120cac0030aee015401788472a01058e00196d90b3218cc1af80050af601548278287208e08342bb89870eb23b0c7698ee502c6074476a82a5146e3b8c766869f0e62513c2a9880d1112221c11988ad10fe4a6436286c9258e440c2798475091a10cc2f3882481db11fc7324059839e3dba005c05f039e5c2a004c7dd0005001600185f300aa411c18f8313045601540019047018e14a2001c00b00060624002808518da0022001c003001606240028009130e016433a855101da3d9402f8221114608c4b728f9281db00240018987000a002c0c480590cea25b490d88892846076c1c896d480b33e3c7b580350ab6101c21c929c8007002c0c480050012261c0018f911f6a00d42aa80591eda037e0e985830cf61f8202cc00302d21d943b3800b06ce037c7df859b0a9a15d47e080051f2200d44c38055015e016478a805b01125bdc3e540df80063e4400581891f6a15541ae80090886261c02a87610ec605a4319866f0afa037c7b688830aea3f0402c869525722f645eb88890c822eca06fc0031f22002c0c48fb50aaa00144c39440800703b4005818906ce001400484432646261c02a876502d250b42b8840301be49dc441859b0006102477c8efd1dde1554a20400382d2002c2b888830312001400189871f1e0654b2d8f65100a017c449418f84720e4a076c005010a002c0c4800908860fd400484432646261c02a8059172502c691d8f6c80b3002c0c48367000a002422193230eca05a40ed81cf1f6a3dac20180df0b4649da005c005010a002422193230006261c02a8f8b00163e741f780b11f3e50b477a840900b102c60018f8b00163e740048443000a02141f79323130e0154203805983b62e4a005c00500063e2c01a80850012110c99189870ece1d940b4856b01623e7c2ad8407253a20ec44c800b041a01647d085910a9a0fb44f640598cd64c62005c0031f1600240588f9f080e001401a89870ab64a7441b856b06ba01543b3876502d20aec81d80190a9a03b47d182a51ef1001600484432646000c4c38767063e1d941898169000a15ac0c48f8b1db2027400580b11f3e08ac203818f1f42162c0748058831f1d9c3b285910a9a285c3428fa68163000c0c4800908864c8c201868b1f4d002e00180050312002422193230cce19e42018f9e800b000c002800b1db1016621d8f0e8017000c02a898700123e2c7ce80591f3e002c07a8ef4801719d42aa93e50fb6002c7d080af1e1d01660018f8b0aaa00242219323130e0154a16840301be3bd4333820d00761024581883b24361f5c44493e71e1e002c0578fa10afa16ac7bc92db27764bea005cf672da6065a002c00908864c8c02a8169000a002c02c8edf1dae50b42b8840305ba3b2444186670afa065c7694059831e065416e8f49031e065416e81690eca1d9c1b38fbf0b3615342ba8fc108f601642aa800908864c8c3b184091606486c44487fd02d21d943b383670b3615342ba8fc100ea261c2d5858301623db216ec3670012110c99180550ece1d940b4942d0ae2100c441854d0cce15ec2cd8efd1ede065e0e8814c832b0d9c3b3876502d23e447c985710b3615320c7c00908864c8c001898702d219bc0c78f910ae2037c441965b041a3d9440281d104722b6a0c7c57d001219bc4c380550aaa01642d5888924362c0c41a818f277e0924756418f930e15f4004866f0aaa01642d5888924362c0c02a8169255200047a4942d0ae2220ca228eee80b30d9c004844326461d940b4872f14c21cdc39a8fc11fa2100c06f859f24ed002e00283670012110c991898700aa1d9c18f8765063205a47da8f8f285a15c477c88830a9a10247b5859b1f6e093c11c8ca5073632dc2548cb4800b) (ReplayFast.packedGroup 6 0x841b587a3111e144c38581330945108e08c815487bf0da41b284f908c20f660628428829f053c1ec8a710652275a1ecc9d70bce1d840a7830314ce150c29e85350052008400c8547004a0c94193899712b218145088a3d12120f6453a83df14aa1f2446f8a290fde43dc9ba85f487bf053c17e8a672ab651bc4da87ef0542237caa4897887b3144c51486f114a9053e53389d707b2053c27d833b07be265c36a84230186055413594e52af624f2211c73b14cd0f7e0a789d7050e0cec27d8a670052006408c815501861cea0a7c14f050e29c41ef85430a6a00a400c8547147a1b8c360854b0c4e108c08c90ac8a97150c29a802900320da41b284f9018a10bc314811929a1053e53883d914ce0da41b2814f2626285427c80c5085e17cca6f8a3c829f28f44cb88d30f8a275c53885ab136a231c46a8a670f1a1ddc17680210cb64b843b1854b00420094289814e8f1b0ccc1ef85430a6a1bb43138423216212a43d683d714a90f664eb8a6d0f9629c41ec88d30f8a1e323e5ca670bce1e3441588d50f922954a7489088f93144c3bbc77714e91e369ef89088eef5714514473b84d22572393c65504a51c064eb89090652518c362c87d27bd0f7e3628111147a044c4cb83330dda285407a815513ae242426984fb145229c43ad86f114aa0f7c37ac4bf14d90f7e1b3802900420dac1ef96868de3143c0a4846928d65a6a376c4f9018a055236fc32529d118ae1a2862a8d8b04441b38365083e280c1f6845f08c628f408989970666051433a85430a6a0d94313842308fa4042358c4fb01f21aa619d81548ceb13ec07c81548cdf0d5c902466b865253a2334c4f7280d196e13c83552b0519068ae83c1079a454a315c3252bc65792095c2750de204aa302c36906ca189406392108beb25e415089b48bcf1d8427d91ea8b5f1ae435d89908b570ca4a9f458b8b9e1a6a2bac6032339149608d86e7093d148e1aa95548a3b136494290f713560a844b8451b895e274228cc41f1386118c4e689d7083e270c1b3836507d6173c25c89e4894307b40cc448d8aba5b0a23cc217288511d60908125120510e61df83d50796462a219c3b1077a403a212c0f304a1108e2a1853d0a6a151c5318a150bf229c220fc4bd098628f21ebc51307ad10361e4901688070aac11443e98a0a0d2491a43e78b9e0faa1efc36706d65a821ecc8031479059e1e6956682cb05940b387b287af0d9c1b593ec872b117c2154391898a0dd62578a5c85bb12ec2628a4685970b2c504845514550b2e223844f142d0aee25d89f6843315fc1e485550e6a0862158c2cb248d0a962f485eb04a508ce29785390c5507a6039937a8347016c1e98088832f018401987f4831f155c2d74189acda249a0b1d43f28b20552094c32f0bf613bc3b84099881204a202cc695045230ba02ac55703ae24a2002c04106f5000e00280591ef601540018577208e28dca68852880b3015400190470a52107c18f8313281d002606e8f3a800b00242d3805900aa000c823820d2db215dc1b289870ece1d9426f876309c612843ee8529000a4b0c2d0867b29ee126404c8bbf17b22ecc5e480ed0c8e129c56d409989be000c2bb80590942138cb6c80050b42126402a90470fba00242d385290ece0d943b292c329ee19ec04c81631d0a06247c0927d146e3f2c23f8f2e8313000c2bb80590942026421a843b2dc5058e26f84e3093203b421a8f791f4a122c9c48f3e8133137c001857700b2128427196d9000a168424c8055208e1f7400485a70a521d9c1b28765258653dc33d8e6f013203b67d084871f99026600480030aee016425085292db200142d0876706ca1d9496184df09c6126433d8055208e1f742d394f71cde39942028987013208c425390408133332412f8dd0800b000c294857700b21f7425080090b4e5b6402a9047063e0c64002867b049e1694a7b80ed0dce1d843b18bd917662dac04c86470e1e487c5ea87371f9503b602a8003208e1f7400485a70a520014a7b867b0aee016425081d1032a3d9c7b7927d146e10d47b880ed1e4102663ac87610ec62efc5ec8bd717662dac5e484f30a1a191c1a784691f423b1c3c684330ff5001626f80030aee016425084e32db2166424c85290012169c0028055208e0c643b1831d0132058c0c48249146e09b417087530cf606545ea8bcb170a2f6c30e86f9002d026626f80030aee016425084e32db2166424c852900120154823831f062642e404c416389be000c2bb80590942138c24c85290012001402a904706320c7423c847f031e49f417081630ec21d8c33d819517922e0c5ec8bd70f7247e43b5419583a23d8a0c4cf271e5a3ccc0c48f20831f3e8c7e08fd11ee2062630e867b090e07445e440998cf62efc74281d10d623d9a004c059000a000cb6c80550aee411c1b2809900120f9c7da818924fa28dc7dc8f2b0a5211fc30e818f032a03bc0d441959ed60c7c18c824f1f6e19cc11c8cd0831f3e743b3876509be138c96185a11f6e3eec24c8435090e39820c4c059000600241f38f7c82c718747bf409980060f6c0f44059800615dc02a805902c628dc0c4809924b2000cb6c857b130e3e7479385910b2e00c47d0818f1ecd02660c48055000615dc0b18a37209e0a9402c84432db215ec823820d06ca261c3b3876502d202647d18f270aa6))) (q (ReplayFast.packedGroup 6 0x493c03f83a91dce00cc43888351eea05ac441856f0de920d60018f611faa3ef42ab93f1110e198c2bf805f028a4cf49ca8f3487533e1c0018f61114e3dd4965926f1e3a03a47814241901a3f544128fbd0e6a15fc7c384df09c60f541e78ee71f6601d432483e5056e0ea47e78fc91e3a1274b7a88a7110e3dd4331824100ca0692412c7670eca15a49669244901b167c406928f1dcd203682481431e95201691d8f74900747a479a47fd8eca1d842b386da8feb1d943b1955c8fc700640b587670eca0ef41d88fbd1f32165c2b4854c8fc3000c7b083b7077a0ec47d98fbd1f32441c1f28f0302f23f222f3c5990eca1d8c8fd872d090a0e5c1de82711f7908b60e380031ec207540e48ee703d23dd210ecf991f92000c7b0831f09ca0c4c26c8f03045a10bc10e96688a8f0c6c18882ac8183075c10a92828173006405c80c0817b006405e92528a4b14945de84af1775149625d84a9178d123e6ec8368883f00642b893f286ef00d41bb808887db005497b43699bb612a46f243678976316a1b2c47123b243da15dc82b27bd053e8ee88d5239e149492e4029891e3f5200cc019029e00a423182ba85bb47d4165c30d246500a600c814f0a8e0b72010c3452ccd006600c814f004212ec4e64021829e00a40108366805313ac3f0841f13ed008601484fb0bce053c01082cb10e6477446a87e30a290b2e28b82bb08860b2a014c14f005259fc4f489df11e249d44e34029829e0d94010836906525afc15d84bb005228321b4d67f14fe246493a8a3086cf12ec528436589762902165c36506ce0fb43f083690a2e0b2c07a84288fc70d141b3925d0dce127c08d91cf11f6445c48747e1ace200a622f80288fbf075477042c784ea0b1a3edc50323c11f661a794d28fab030c112473188c61cc215dc41f05751f2e1a8946e8f934e9c0eb81c9226d1cc62e786988e03000c7a8847b1eb91bd610b8fc88c6b000c10b800686eb0c7c1ba45e387720f4c80545af83aa07240eb8ff28a97437c0e78fe48a8f107c49f82ba8a8745a48aa83b322b514f689581d121e114d61a5889e87b3404c1ec901c8a37155402081d7073114660689074895756d498e402986d20d940144475a30a45dc398918687b30ecc81443d7a59e1fcc23c4391818605521bac003044d0dae19a92b28043140c282891c8033053c00c836706d60e442898021093100a627c83d88043053c00c8367005200841b5839109361c7c0994019804200a41eb81330c6a16bc00c85470f3e0dd429a851b0dea146423a91dd131a269c41583252a7d11d62278021005204cc23a851921ae477407d8873290612bc2558a0e87af16bc00c85430a7a00a401083550e1a0f5c12a8797026a197c28e83750a9612bc49c454b8a96277c4cc86df14b1152e135851a8a3b0bbc9b943d78b5e00643cf83d70a961474194832d1315147637a85e30a6a5afc28e45e386d20d9406284f9085e10a42f98443245d16be00c8029004216bc3cf85e300520084176865b07ae04d22f1c1330c6a151a2d7c5e305da008401485ae8bc700a401085e306aa16be09985af0c6b0d9c1b585130e16128a23ac475135a048c47645e38052008412a81350cb616be00c95970a8f1bd42a385e30b5e477c28c45e3921e113c47d45af8b5e277c4db85ab14ed16be22789c7134e16ac51845478dea151c2a5c4af14bd151e277851710e621ec8ee87c50a3223b42d588f08a334a1428c8343134514d62578a5889570d9c1b284ab08be0fb228cd28528de26b227ec3370c690f7e1e0900c804b1e7ca2f401987be00942a58019067613f200cc3df0032179c27ec3750a0a14d427e4019803213f62578a22806f05cc01b401989fa0f7c01287a30a320064357939306ea14d6380851d088e146401287a3095e297cb28851701a20364439887512e647744648655245a51cc43786e5181d14762578a0e80330f7c1ba8019141e12a4506401989fa134c27684470a2e13b4014801910e621d48ee8851119254f428e9539271a04642f9815501524ad228ed69b14bd0dd62578902804b00942f38513072100961ef802482a719549cb4025804a286425c8a0c804b1c043b1802523d6144c0a98a2f095a288a0a9c763004a47ac28987c906e900962d784d30dea0084012936f01ce14d42a386db0a32199c1b3836502a614745188a2f144225bc35c8341233e46b483087912122178c28b45af8b5e1314517479186525292393c3570e4d16be28c87630a3a47ac3c885af0f931d8c8f585130a321f242568a5e8f931404223851710ea23241949463120214043c685168b5f111c2808a7b122a594428b80d101b221d44c188c90b5d147622385010a32147453d89152ca2145c06880d910ea260c46486550b5f21bc91689628a3b134c22385010a32145c439887523ba23243e594632a7a1f24480851d0b5d1f2e1b3836b12320d0cb4d947302b6297c4df811b28691f26a31886f12a91e361a194a48eef111c28b473b81e207d2380c4ef09da286a37ac5010a0a23ea33ac61b257d190630c92be8c0b0ce430d877c87cf0ce485f414f87ce0cec27d814f0cea055407a836706ca107c1f68a02829f053c00c80290231053e0a783e72a721bd451e43e78c0a29b451e814f06ce0d9425e8a0308c60f9a302ca3d0e0229c22fac64122ae3ffa2a5c3670052) (q (ReplayFast.packedGroup 6 0x171caee400b80063d947c88ed71ea23e4c10b800a828307240ea8ed28053006c3a587610ec600a434287a880d71a4450e4029803600a4035874b027a07bc3b18761063e0c6412781410f51072e001831f0626089c27184df09323b8407681a5077e30b20d3ce0f12fe329a0a0c01909c6137c24c87670eca1d8c34885bb0b8e3ce42a689fb140e27bc4b5864701d904f627184df0932000c18f83130632177c342868b0d22093c113813d1ed23dcc7b783b7086a121c704413d827a05040d2823916c62d941c78b66834b000c7ad82171f7d050600181c904b2001c7af8487076e32aa09ec003027a07247ad8f5f090e08e45f3413d96ae2d4c1c78b5a80d700a43a58003063e0c4c18c8f531ece3e942c6806b0bbe1a14345824f1f42089c7cf8239042e07245a7406b80063d4c3b387610ec6071c0f78ed90066017c01e8f9f0aba085c94b87f30cc6069489382311f421a14aa7403d8e961a2c3d440298e96137c27181a68037000c7b08f8700363e9c01e8fbd00d608b479a813d1f32158c1d89093106e4a640148f7500da4b1c99d848507ae04b47ea40299f0e006c7d3803d1f7a01ac1168f3500063d8409e8f990ac60ec4849883725320504773847d1eaa07649dd8f4b005238420a0c0031ec2072c28f8f751faa09c4392413d8032006c7d3803d1f7a01ac0e38f870ad24d2c7ea822d1e6a000c7b087670eca137c2718499090e04f44fd854d0b2e3dd40e58ee700924c240a08f4a827b01ac00d8fa700063d843f181c91ee901ae01e8fbd00363e9c7c384df09c601ac09e874307ae12640e683bf07623b9c7cc81ef00924c2209ec06b007a3ef400d8fa71f0e137c3b184e3027a09041df8ee703de4cfc5ed84c1093212c4753424187623e6209ec03d1f7a006c7c384df09c604f40d3c7f5025a0b4424d413d8036137c27184991faa04f4035803d1f7a006c7d38f87034e07367a58fd506320c741df87e31dce3dd417481ef057e2dfa0d3c13d00d600f47de801b1f4e3e1c7aa8f75034e2f2c377911f0ffe493c1df87e11dcd069e01e8fbd00363e9c7c381ef077e3b9a09ec03d1f7a006c7d38485059e04b63b287630b261c8a035c03d1f7a006c7d38f870ec601ac24283d7025a3dd40f2813d17465c045cf412d80323e1c00d8fa7007a3ef403583d70ece1d943b1812d1f9e16440d381cd0a9a090450343d78e860b3e2438fd4848312143b287630e465c0450241cd8b22000c7b087670ad215942e38f9907ae3f220d3c019007a3ef40968fcf0b2201ac242801b1f4e3e1c0018f610ece1d943b0876312562e845d193070a9a3f4c2a785691f3207343ff911f05721be43968fd4825b04b4319819d063e0c641279352825b0064319819d007a3ef400d8fa70ece0c7c3b283190ec6093c11c920b12d632cc31b9561195d01ae01e8fbd00363e9c7c381a7025a3f3c2c3806b109a4ee40ec8f7500da449a0ecc4df09c63d5424d406ba58e0e5c7ba806b1eaa3d2a096c019034e00f47de801b1f4e3e1c0018f610ece1d9426f876109c61644096892b17424c1c2a68fd30a9e15a47cc90991e6a073442292c71eea3d540f484a31b721c920e6c0412436493c00286c102f504b6001812d1ec1069e01e8fbd00363e9c7c380031ec22e64096c1e503de3dd477392c700661f3a01ec01b1f4e0d7c7c380031ec2058426f876309c6155c1de81a71f9e00f47ea8499090e1cd47128e2104822e6409682ef0c6e18f499b8d6c807b3e1c0018f61007a07340ec8f7527763b9a01ec1a71f9e006c7d38f87007a1c947ba801b1f4e069c7e783bd00063d842ab93f6807b0ef42c080031ec2155c397873d0b623f4c4448887249e4a6401e80dd22423cd47a58f1d020a0b4403b88bd02723dd424293bb27ea3b9a0d3c01b1f4e0ef42c08f8700063d843b284df0ec6138c0d38f750b3a11dc45c82cf27761cf43968ee71fa612140ec93f52636224223bc0190eca1d9c00d8fa7034e3dd496183bd0b4e3e1c26f876109c63f5424c84870e6a388c710874d0dae1abc2b98d131c223e6423b847d1f8e3cd413a822d1ada0bbc5cc41a7877a000c7b08557039a01b40d38fd527e24c6c99d41a780da000c7b081cd077a16042ab85992e061cbcb5b81a7110e0ae494c85e6875315b436d42418006075c7b0401b80063d8400d82411f7a07344024241803608b479a81c7101a3f547c380031ec20c4c3b0831d0b2a4c1c7e982b5051609047cc84811a7a263caee85651f921a7c2b087332d7234ec45985c30f8234e42fd817c8483006479a80031ec23f4c145831d06260ad43b387650ad2153423f898e843b08e4060401b901a3f5426f8319063a138c1208f99043a3d2c24e848b11863dd417482bf1ada0f241e58fbd00363b9a10ec241101a3f5410e910f1f7908760018f611f3201047c387650ec215fc39a83c9032622d49458fd31e6a22241538105052a012cb17821c848309042ca8fbd07520f541e796e91dcd0ea640682410b46165437a807f00063d847de85571eea3f549f888351112221c773924f0cc60ea237acfd51f7a1cd47ba84df06320c742718f4b093a0ba424582bf1b3e0504401874c848320347ea80031ec2137c27188251f7a155c12093f1110e198c37a8f4b093a4c0c4618f748deb20347ea88251f7a000c7b0855704824fc444386631112) (ReplayFast.packedGroup 6 0x4eec78f82191ebd00362be83c50aaa000c0258f5d0e021cdc5cb800d03c6228c7a6404b8eca1d843a383a8806b15f41e2867b0ece1d840eb80990a36063c2028889249e510c106862f0ada03d402081931dfd001600d803f01c20f142aa867b00060c7c272831309b21d840028429044a18b4340804b006a076c06f805d0afa438c0a68ef524763bba02ec0031eb6026477e404b80963b82002c01b005200fc07083c50cf61d9c3b180b5000a012c77086812b81012e0018ed103ae01043b387610afa4e3c28d8889080a493ca21820d0c5e15b40c98ee2800b006c014803f01c202d40b583c50aaa000c27284df09b2138c01a81db000a012c3408f5b271e438c444932b2436220c99c856d0e01012e3b088e30035001600d8029016a0f1433d87670ec6087c00295c1247638347d0843b01d63c3a002c0190cf6087c0ed803502d60f142aa8681021e4e3c444888d2436493c985800502f6068c044811300ba48ec7878f3f1e4e027c0259070821f48ec7d040b5878a19ec001831f06321d8c0fa810f1e9a3b4c0eb8b9d1746087c3408f67016a3dba087c3c50aaa19ec001831f063207445ce8681049e2d8c11c8f5b1dc2010406f40e18cf6000c7a8855701c20854779810f1eca050476b822f87a600cc06f41419eca000c7a885571be65b040748f0c821f000c7a880e1042a3bcc08780f51dad043e0018f510cf6087c16840e180063d442ab867b01c23b5c1e9803301be087c1688f6481c30c7c189800301c2089433d81411f26010c7b280e91d363c32021c01900860c74271816b03c607a40399309021e47220a0c019063e0c4c00182250086138c3408a57028216740f1841b03d201cc05b93a882833d940018f510aae0c7c18c8231049a1cac7c596ed2d8903860018f5103ae19ec0708ed71be60c7c18c8c2f16a61a040f18f931eca093c11c8be081c3000c7a883d3006630bc4388681249e3e4c444857d031d00fe014801b00060c7c272831309b21d843b18227084e00fc7c68f511f1e3e4433d81610aba085c0eb81410af21d1c1178c33186a309c4a88b53186217dc2058ef301c207d476b872500663e5c438857f0dd214b2070c1e301c108be6f98f8e82833e3c6f980191f1e000c7a881d71f22085c2ae8f8d0cf613642728427063e0c4c11387670eca309c617894f16a6102c34a854d2d763bcc96180e181d23d94b608f0c807f136427284270052006c00181410ab600fc2bc822f059e19dc07080071f5e18d402081d710e2493c39b959281c30b3c00183c5039a03847ae42cf8032000c18f8313044e1d9c3b28f571f52085c2038679184e30f44a983af0d2a5b742a6422f80321364272842700060c7c18982270ece1d942bd854d045e3d5c7d48217080e254a117c16b0b0637cc7b4840713d500fe00d802902821364272842700060c7c18982270e8e08bc01f857f0b0637cc1208407184e085c7af87251e9909067d887251ed108be001831f0626089c0148f571f52085c20383c3184d00fe2ad84d909ca109c001831f0626089c33b803f07660f14b7683cd000e18d476d804103ae21c403a87f30fee198c44c822f081e3bdc07480431e22025c3af81e31ed108be31a8b552632078c359875f1ed100fe33b855b000607340038407184e086c776803f03b603d4768403f80061d841cc803f212e3c7a0e6c6770ab6010410b822e8283000c3b08fab1eb23ed433d80410ac6075c1e281410e8e073495c8889249e05ec1438630839b15fc2c180170e4a3db20a0c0191f6a000c3b387650af23f040a0857b0b0615340b58f6c8283000c7ac8041032500a600c801b00061d9c18f84e50eca0c4c26c874b005205ac2cb81e51eaa1c942a685df28124c1c2b486850d22089c21381cd298a0ae412082cf07ae3efc7ac8fc1002e3d142c2848b02810f5e00183d7000e3d747af84070e66380a1ebc21716a6309c0ea8407081e3b6c0748ef6859f000c7cb8f511f223e5410b87331861090603c82cf04822ad4168d23b1f150b3e00c87650ece05ac2a6854f0e4a0f0c7d58faf1f621a7c7d68003000e05841ae85e50b0a1ed444a87f3110a11e477b81d501d23b6a120c31309b24dec0748154845b086c77641cd803200a42cb81e500361d2c2ef831f0d0a0c6412981bf05724f840398691247650243b2876702d615342b493070e4a0c7c18c82530ec632c40e6803d00d6075476c8ee31dca161c2438ed70283010437e406b9962138c26c800309ca137c99580070e0248ac703403d950e2e8c5b18365172900a600d8767063e0c643b18029028201ac01e41d980063b4c7688ee11dbe08e4336821717d505062ca872b0d0a093432e403d8b2a1d2c01e9409260e4d8481b800b863e0c6412780030626089c00581cd02820f2c1e18eda82830764116821702824d4c7b6422d80063d343808239195107665a98c2b02821c020e6c003063e0c4c1138f5b0fbe3b847d681a507a22d4a01ec003063e0c4c18c87610ec607bc01e824f044e07647708fad1f7e06941e88679129e073461741d983b2000c0038f691f56085c11c866d04590766001867303b23b4c7688edf0472085c116cbeb128e07320ecc1c700060f440ec8f6d1eb208e42c4805f21ce509a0ecc67309ca13640ec95dd0ad2171c213843100150766001894f12d6085c11c8f4c839b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c3a08031005e221c331803f1ee64b2c0798f1a807f138c26f849900ce017401f40678006075c0e88f4c80bb1cbc001802f1112221c927805d1ea6018693780f71de9017694c8003090e4b1c7a680f724de3bba01fc00303ea00fc76c84871731010e00084430036000c01a80fb007e48ec0218ed11dca3b640b085570afe0d7c02d92d90e5e1d1c9758ee31112221c34f848725324d9c43f86ff0df60e5c94d834b00ce18f41fd8fc480b70ef476c4043a4760f54021819d00b6000400d8003063e0c4c3b08763143a4b6434782ef05e2089c02e8e311aea36ec68c8329024a20ba02ec05d068a4bb41ad882b11aa1ee42578d6e80bb33fc96b8d5880b7006c00080350886137c3b0876309c612647128e231b6a170470e40438ec6006c00080fb007e48ec02183d517461d845d0805588862e6c2e08b88808700fc001831f06263b6450e868f044e01641de8b52807f000c0eb81db1da100d63a087248063000c2ab85531eb900beb5b85b10afe3dca002d653105900060028001009246a400280010092139426c80f5085a0e12000c005001a00a400d8003005e00c401f8001000e44947ab8f591da23d4c1e98c2f0aa2076c4948b530d2a221c0fa92990b1e00d4783400180061d8c0218ecf03ae155c61a8b5303ea01544448887249e4a64438800100663b6c76c845925a60fe4770405583ae01547d58f9b0cee16040c7405583ae19ec02a85b5031e1cbc37587251f49010e7d48fb51dba3e742ae81d50776065a01fc031001a1d9c3b0856f06f218a43178681007e010c7d48edd1df23e747db81d52201010e00c803f0cce000c3b287631d9e075c4a78c3516a630a49eb81f50af606bc0c78be11112191c927926f1df900fe00180428063003400187670ec200c42b783790c52199c340803f0087001c7ab8ed11ea63bb47ad81db220100fe10a8ef91d92087c77a4031800600fc02c80311eb23ed47cf867b043d00c600c80590096013c00182170cf23d5c7a983d303b61544494858100c24464443845908b600c40d284371e3e3c1c04f803503ea3d344958e1f20e23cda01ac7670ec616741258664805f0014014801b000600bc01a805900863d5c10b8fb480b3000c76882171dbd010e00d8029000a00bc01a803f00060f4c0218f590aae00cc06f80b0808700fc1e981db0cf6000c2a88217247607d47a68b9d2d821a543958f06807f18d47d54035805e0e34001803f0086001c7d58edb03ae155c019867710e21fcc9278663111200d47b4816b110615cc7d787370b5a15fc02e4043807e000c006802f00b23b440eb867b00b61cac34a804316bd016e01f8003001a016476881d724763b2c001831f063207d412694171da5016600183d303b62d4c021d23b03e900fe01f802f00061d9c3b18f571f523ed476e86790aba075401992970fee2264407826f04620b2420293192dbe3eda01fc02f001a139426c842d009600fc7d48fb51df219e42058c3d27f61a5201fc02f007e19ec0258003079e010a025c003009608b47ac404b842e085477d4043a7f6016201fc38d0006001c7d58edb1dee15740eb867724de03043f9924f0462198c44480351ed205ac04085a3216e071444182ef0ae609047d7857f256d00d602f8866805f003400187670eca1d842b783790c5218bc33386812cf207d401a802f000e3bdc7d6821d1ed100be18f8319049e00fc0e8802e807f000c7698f4d1ede49a4777402f8006160c01f80431da23d6c77683d3047200bc1c940438aae08541178ec8807f2d4c5a783d304723b8201ac0031eae3b7477c8fb71ed616bc10a92ac801b000c18f8313044a0de41ba40058052000c0028f571f523e3c2b1800d041a00d476e83c703aa50a40cb805f1f3a48ec7b54035863e0c4c00180f50449003601480051f1e3ea41e18029000a00fc00d800d00063d5c0ea8edd038e07247b581e91e563e3c18f831908fa30ac133821504b200d477c8ca90d022292006c029000a3e3c1ae80031eae158c0208fa9007e006c3b387650ec200347db8673006a010c3178405221a20dc41d884110c21f040bd828700b63ee423d804a80b71d1c36e404b80320a1c33980031eae05843b387650ec21d8c4f986e31c32386c2a68fb90d6e15ec3da863d08ad010e01480031eae158c0208ec50eb21d843b1856d0c2a3ee4954847b108241945cb8dff1c32386c3e0820f042621bc0bd88c705124d3c4118e1706960bbc6b540358ece1d841598fb908f63852006cfa900063d5c04c8ef90ece1d843b186812b7618b415984051f7200d423d8edd172e07d41bb824b00b63c4a002c03f0036000c3b38761000a001c7c6804103ae00347d6857d0ce2010c6f9851b080a18bc2b681931f5d010e3388003000e075c7c68041063e0c4c106822510e21fdc927880f11124e3c1e68edb00863da411c826e801b3e3400180070ece1d843b18681001a3b6c1e6804b041a18b4add82b3080a08c47d7910d106e486c33188891092513c02ecfb10e820902025c3cd0d02000c00380410ece1d849098871080a1fe431392510ada4d647d7400d806a000c18f84e5062613643b0804a800b00fc00d8003063e139418984d90ec20384002800d0d0200d4025c42927fd00d607481a8801b0f14001800d1eb6075c07a805c801b19ec0018035001a071c0e88f4d03d2) (q (ReplayFast.packedGroup 6 0x1414288850f1cf509be303826f0f36134c26e921d062217c2137c30d062e487426b85f084db037c933424b8e3607320ecc3530402094c19b832104fe0a0402a81d884831124870422f8caa1e72116c1ab24c502c612980b10499088e219900a844300c40c7859107d5087e389963a843b50740ad41df83be554210cc75b09e61f42109c2092c65083e6ca84bb1b4507de8ef90f683d31c6c38a803083b3080412691f5083e08920e6c5130f29072e27d938d27260654b1f41a9a3ba43da0d3d08d21ed069616694b08347073c893419780760dea044c53905da09e429d852f0111065619c960f27ba487430780308327166490e85e9007901ee03d83a4831f17a42cd8030831310ac88e800682f721f42d5404f809e50fc1c585730f05006600c94ba82f30064b3741618032543a0a6c01929ad050600c965e827b0064a7640db8032036a096c0192b3d049600c94ac821f00649af40ed803241aa070c0192a61037e00c94aa81bb006486d40c18032148205ac01928f102c600c93f2813f00642734099803249da044c019292501ae00c945080cf0064a45406180324f4202ec0192791016e00c93d680b300649e3405580324722025c0192769010e00c92d0807f0064961403d803249fa018c0190a9900ae00c802a805f144c385879480530ee4944858e80370bb4931400d808e1282005c0f502a900265ef8bf701b22a62000c0090016000400181d71e9d0026006923b000200c400087650012006c2b9876100060c7418991e9055a1b8a00dc0190016155c000800d007e002400d816b033a169c00187670eca0c4c26f8763063a138c15780290ade15342bd85a10b6212643a988871c422e7c7178d17253214240d98f7901ba35cc243834b058d00a60008f7f0002002c2ab800d007e006c0148f79007a4bac444924f02f2052c778402980060c741898001055e006c10b837517e5002600d800d0016000401480311eee00fc7bc81d70b02155c99792eb116a3b5444488871e4600bc94c8008807f1d9426f876309c61cbc45c8ce8805f04140228294805348ec006401b8002002c006923b2d9900360058001001a006c1ea8ed48037002c2d38001000600340fb819506261d8418e801b055e00a200dc001001606542d38003001a07dc0178b9f0ec22e8400d8319063a1abc39c82e116f62e6c5c484ef006b0ca4a53953c805f002c0008003001a1d8c3b0801b06260c743978ce904da00d401787a8806b47a415692e4805f199c67480031e9e3b547b18f770aae08842c1805f288a07341188f81286e3dfa006c0010006002c2d381f309ca137c26c84e3001a200407a9214801b0004001800b0b4e07cc0ca83190ec21d8c18e82df001a2dec5d08ba3005e2e6c5c486e72d1a0ca447087c52a7d003607d8001001a002a018c0031e9d00be3b18ba306320c7416f8b7b09be138c24e96f1173100a63618f82801b0f3c7bd400b805200bc3b087650036000402d803f0ece002c01a800d0ad200c43b08f8300c21b0a018c05d1da900363b28767006a000c18f831306325ac4006816b0a7e56b42ed868b044e00c402a805d1da100c64908188801b00643b28767006a5ac439f87612bba15342cb85b700860034018800d063e0c642cb824f0b6e138c26f84990eca1d9c01a876303b201649559107009601745b08b4f16be2d6c31c80ec80bb000c0ea8f4e80b316dc2cb831f0632093c3b28767006a1d8ca068f791c1e072a021c31f06325ac412787632dce010a01ac0192cda00d2005c761003600043b180590016171c3d4400b8ec21d9402d803f00b215a42b285df0d0a1a4402e923b001501867bb83cb1da90176001831f0626089c3b284df0ec6138cb73800b11723de400193a11e9e1d8410b8bf318624d3c7c140598032000c3b3876500b1016e0018313063a0abc3a287fc80b30164aee854d0b2e016c0f885de80b7165c2c985bb027a3de202cc53f2d3100fe3a286ca807b000c7a78f8305163c8a018c565007d00be014801b063e0c6401780310b2e079ca7880ef04a61a140d440318032006c017800100620c7418c82e10e7e41242c980f50ece0c7c272876509b21d843b187a70d0a1a2c348824f085a03bc9148cb100b215342b385c700d6015401e4059940a13144ff4031a5b21d843b192f900e2025c2e887ac805f000400d84df06320c7427180310e7e00bc09682df2476126a018c00106320c7417180310b2e079caa8403181de00c202ac1c91ec500c626f84e3093a00040184043834e3e0201fc68b0c5100d62df82f680630c6418e82df1e760c7c18c824d1f0a3c2c7b1848b046e5052017c73f0fe900a67be8001803600a4000802f084200c401a8fbb24763e740018f5703aa00cc95740319ed64b643a387411f723eec34f858d00621a2450e403180063d5c2b08f6b00be02140fa81d502c20c7c18c824f1f6e08e48938b6312461ffc1e5924f10fe3e3c88985e51df20de47da402f805e0f540218003005200bc04281f500ce00043b08763174201545d1402f80860004014801b005e088c07d831f0632093c033800306263b4c0fa8ee10ce208e45b5868f044e01645a7402f8086000400d802f007e1cbc3a3803100b65bacb69806700060f941de8f531f3e19dc2d68889249e018201fd2d9003500be02180010052006c96c80670e5e) (ReplayFast.packedGroup 6 0x65c3a2874b07a616f42df85930b2e16442ca913d2276098424386730cda44d489c855b1fde075428f90df108a50bc90d93592261156e400849f01e2094465543e580a2573a0cbc5950b2e0f4c3a581970ab63fea0cbc7450e960f4c2df85930b2e16442ca872f226607248b0916322ca43d4339866d0d3e00348ad915f050e0f94a16915320a6157c23d96b90f7a065a2adc1cf22650f4e2de85bf0b222e6c5c4855d17462a1c2ad83d30a0a0d0c5d084b104d205745a980d1245a2d8c87b8b948abb16fc2de8a870b7e16f45cd8b8907a649d45ca455b8b7a16fc2c985910f3e0734135939e8aaf16f42df85b716f635c41358d588aab431424390d0857f0afc2458d6c834308dc03281a0880f1ab426a84e1085a14a200fc01f080d103e00f840e84db007c136418f803e063a0f4c01f03d1088600f82208327007c0c94195803e06520e5c01f0395022600f8088817b007c05e40b9803e02e20bcc01f02f1058600f8160827b007c09e4459803e116206dc01f01b504b600f812c824b007c09240e1803e038206fc01f01bd030600f80c0816b007c05a4099803e0262035c01f00d5019e00f806680c3007c030405d803e017202dc01f00b5016600f805880ab007c02a404b803e012a2a9c01f110100f600f803c8063007c018402b803e00aa034c06926ad0bde1ab8355037d05a608c837a804f17cca82401f85ee007c1328026803f154c0b4801e8aa724d449d4551864e56f201cc09b0071152646a91dd0a2215240ad454da3ba2354adf8549a33651f22a2c3292b7914fe27b87828a6f1a642f4869a8a5b1744293c1f9008e07ca16cc2d905a60c82290c27f2651139e383828105c5138e27a83f709a1137e3a882710ead136619d968a89af159c2b2877a898f413c21541d986a64f3c100824d036e07641a987650ec648cc3b38201049a00fc189861724011306289870b0f3e0d5c3cc44b18fd247744648873099e19e428b43d3ad2613ac1e984a116b212c430c8269177d12c627584e907a60cec90e84a116b209a45df87a5098a2f02250c0cf29a2126e31287b709030924114447d8c3210ce2308386878b0d54971412d85da04b20d1c3bf0865059e1e2816680bf017c0d1426f8f4209ba23cc67f241108be1ab822e88ef0bb432d417d8ac605f20afc51102bd03b618b80ec86eb000c83d400d8ad60032189c31306e9116e30894a888b31d84a9144578a1a1f1a21bc3372c5910d61ab95b0825b0d4c096443186565852213c3492c3910862b2958a81c30bb4070441f8aca20a220dc3492a8903b618f80ec881f144c939821303d1101e28981e90f310fee14086ac87f3572c41543d78f42547a1e9c4ef09d62f0a1c9c2012c2506a60d4887286970ce431290ae85bf031ca9342ad8696423c11b915082db1d84b064027804e05a60b6816902dd0a561ab832082df0cdc3ea4027929a007c48f826b04be257c013894682d70e4c9ef4027929a009c16f896711d205ac0b6816f12c20ab41a9824f049a18cc28c416f87a6255c288816b02de0a54ade821d1296046c3898398852b2594a9c829487a753a48888965052a54e44b043b9a8fe509201cc03925224a5a0ebc1c903ae45321d9c2752c4d009e0b5816d004d0ea615382f487330d4c17443978d060942013c357004d00a621b8028845b0bac11643939056477446a8318870b0ca49ef430586521b1443542c7858e0c14af943798a0a4a121bbc4ef2a790c66a1295b326390ab64a588e9229e259a013c655049d007e013801f120a1314488401f86ee009c00f837912c20c9c1a18a690a0a0ab453c84ef27be08744168121119226eca9e82eb06310ab61938343055a087409089bb06a6096c4c04379897e131451c4377804e274c26289e0804f009c17bc9d309762722013c01f05e20bbc01382f7097626a217bc01f05e20a541778027067e54fc415882d23ba2354464947311d20e640b582f712360ddc28192a686ef05ac0b480ef03ea23dc2e8911712150bde0b5816d06ae093c1568655122e04a44854295864a0c9c4a44027932626c4a648905064a048410e850f1449007eb36801f004e02544e04027852a0ddc00f80272cda556429f853702d6025407785d7140a096c4b5825105ee19544d28a07229e23ca14ac377003e009cb3695590a7e14dc04a80ef0bae0a5412d896a852b05ac0b6854904a20af432a91fa804f59b404a894e803f0ddc00f84c712c1007e14a8379064e046cb36801f01de05ac0b6802702de04d409982bd072e0b84373871f05be0ea41c984c7070a29f21d4c4c712210e5e1aa83970733096c4754397867a0c9c12d8393930a144410e4379898e278214ad66d01ea0a54263837886f713ec354437982d60b940b48378852b59b407780f502da1b9c1bd82bd052a1c7c2638a7d122226041c2d59114590dee0b484c706f324444dd8121216a085481e4377acda55640b5816d0ba20ddc077824d04a20d5c2a2437786ee251c4b4826912f90dde1bb894d04c6257a1bbc25b04ba276a1a5c23b0472420218cc31914f2267435e8a4886330c644c786b913350c7687d821520a90c6635d86c114850bde0b5816f0a4d0b7e1a1834512350b4613a95f2859f0d14163d2570567234c3e295f0855b1d8419d91f6852b14fc0b5854902de0b7c17283550e450a2e3d7921c8513))) (q (ReplayFast.packedGroup 6 0x141437c46c38d861b2a37dc4ef0a2e485c43746f98a022c6202bc38100ad1bd627984ce8dc71434a8c46c98d9222bc36246dd8eca499236dc6ff10d21b1210cc50f296d003e10c800e8d97086443146c7843221fa362c219104d1b0e10c87ba8d7b0d0c1a08ab88d6f43dc73746b399ba43dc73845b989e61b043b941bb8b7206ec2d246a987d6167ca59468b898a39c232dc32d2d7d18d632a94ff1b0d17c6a398da08bcf143c736451f8132147a2e0c7e90fd61ecc40f961e8b5b143c2bec63b01b243dc8f1824085a7586c942413985a6042c09c457b8c8e546226dc4ef09b504e603e81388ac7113c31b96888abf113c9f5455d869a113c06c924c89b721bc90b8776895b09e41759516891708041a982a12a9652fc18981b90131120e18b82da883b0d8401844178b8a1a6a1c8c70d25fa136c1c8813b0dca1944326805d2a7600c21c8c28128050d8e387870500610d8623694dc86bb193413742218e3e08ba10cc22104320d74535435f890e0bea1aec4bf147508661108a3b06ba29bc483814906c60d844ea83430652289c287821910210d761108a3b09f60cec1ae84bd0952280452986ed08be0d7c1b580db0b7a1c3c1cd83eb11ae127a1afc22106ba289c4ea864114ca241c3cf8a730a220d9431b89772a3254541928327024226544ad80e113650d761108907029228ec1ae836306be0d84509857b009e105c529850b083a29cc3cf9393271a0e4436686d323ba204c7c4818f0dca52644d9441d8442105c52989070a1615ec3ae848a882f08845098907082e1e943cf8a6514e6157c51344178af60884509890714764e341c88857082e29cc12a81cb005e0d5c51385810c6625dc2878a6501b2090220bc14906c60d843ae856287234e342f993930d5e0d741b18361109e219420b8483015204441bd42bf8a12546215dc33707210ace15984ce84430aec25682bf0442107426184bb095e27d451a857d147e157450f457d86ba0d7c32087a500c2013c1cd918c883b12ec4e54221844212ec5274221857612b420e8220894b1e7c017938d0b36072a20ec41d097612bc51a441d883a12941cd82bf03970cec3cf802f01b601842f481ca894b10742be82bf0f3e00bc12a85e9094915f628987a10c0e184c9c981e9039a166c0c792450d4a41e2252c3570b36197a20ed38d0f3e0afa110c33b09f6088425294070f3e4e4c9c6857d009e10749d9943f01b616f41bd87090eaa0fcc91e9261020e025417983550dca1674174457d86ba0d7c8c64221844215f42c7c33b0b5a4ecc2c7837a8afb0d741af82bf0f3e4632110c5c10a2615f402782bf0f3e58849c9938d04aa00bc36983570bd208849b68b6e8b83144c23784990e160afa2bec4fb0a260cec15f94070f3e1c2c06d92fd093e16f409992f900e2046435883f289a31e3c0c944ad8976292a15fc4bb098a291215dc2bb057e12ec47f42bf89de1d6c1b1836102921414409882b070a14143ad84ef02920afc42c87e90a0a279c26284af250a278c4e789a10a26223c3c087a30c6627142be89dc894b129452d84b91469129625684a51489122e1b1836102921fec1a8848a8577130c25d84c5057613bc1b083630eb6140c28b88731026052447f42bb8886140c27784d1057617042ae88f889a3140c277875b06c60d84477814906a21f444e288d90fd213443c545c18a0613bc1a283290576244c47a890d0b9e16d6a8c802727a916c62f986948b5f11840cb45ad80a647a48d484d88b47228437f45998be613f22cac0f90d2a1dd434c458fa87e13622c3c6510495160e31291f48b031944017457d86be0d84227843e8af715ec51d84f1142515ee27584ed14151576227855c8af31954afc404f867613ec027837b00a651641c5856f09b115ce98e84d1887650921fec3fd10dd122e268848b28f91576286835f06c2157215dc32906c20d8c3ae81490575158e28888128ac318dca8c455f8a220d7c1b0855e8abb1574ae2455f889248842aec63710b513460a4836306c213443f8815a8ab720ac1c242bb90260aea0a5c14b2c4a04622abc4c51ba5152e13c91bf056a0bac44e451f84020c3c13f822723ea01340154487835605aa1e0c3c123320ed48d343c1879a0f048c643b9a3ba23541dc447f840201aca8886c687a7186c3d0938c857f0d841b187d0833f580c6a58e8f0d823ada0cbc0c509f618649d8842c81ef122c24390c4805b067c3a2874b07a616f42cb802d04d644f4851847f1b6500b60cf87450e960f4c2de85930b2e16440168261039e401c853917f230611fc339916f01e20944654402d832e01b40cf87450e960f4c2de85bf0b26165c2c88595039e0724130933b108a486c016854b200640147ef86730cda1f347fe9001285e44c2016c4870a3e00b48be867322da03c407b9083213e415a016d33b108a486c04b802d25520afa28fc06f00e2094424f8caa857f011c02490f2833f15740cb851f0e8a1d2c1e985bd0b7e165c2c8872f033e01b40e781c9200640142a5933b0ce619b434f83e5108a3ff48008287115a50bcb5c9130833f157428f81970e960f4c2de85bf0b26165c2c8859510020b9424f8557057e067c86684870ce6156c863455d8a3e065c3a583d30b7a16fc2c985970b2216548bf8261039e19cc803916f1002156c24490d08a3f1d2c2c98597227e) (q (ReplayFast.packedGroup 6 0x98c5498ad105e21b54874486d84c60c062628b42814b0294b30830119322ac4282851710e647749428c87111e23943d1886c91cb14146518c9f0f625afc32d82fd18ea056c08d84768fa71414b30851710e647743e9887511924a1445acd6710de301a3e9d2851ab511ce3e980ac86030294b30851311ca145c439887523ba2324239888f0f021c7c1aa8301069a43dc417815b1baa36f4068811b10de306c45a87a30d12374c9988d0321de201488588e3818603f245acdd51ba21ec432d84771a050c06b3088e515da2bbc57d830115ee1e8c4754473814a5984472851710e64774474928510890c063ad83f70a2e21d446488510bf24c4c897929f06021f442398af0814b029464c8ab10a0a13b428b887323ba4a14643884b10db1314650424b84960c3422c44418f3e00ba052c441014a223c3d088f311ca13b428b887323ba23bc87b8dd104ba306a052c0a515da356c090968307d10296478835d0f42239428984ed0a2e21cc43a91dd10a223a49428aef09f64e349c985f30c264ad443681e9015214ec368928d039a0dec45a80a526b6238a478c8f111e7306412e8dc291e32394276851710e64774474928511df2bdc12e8a9c88830f4c220884b11de13146e248ef87a6110442588e509da145c43991dd11d623b687b855691d7131457c463b86aa1c7c28987810ec609e49408117022a418c021859d02622012220c8e511d636f45768d5b1b86048487b80d90c760fa43f684cb088123ae47284ed0a2e21cc8ee88e9250a2bbc42b83f715ee18ec21f838d0672144c27d80c3098a2be43859407084523a656c90f71ab92396280850515dd21de1a6887691c7422c11b914a91c316ac10748d7864e5792465cc4b0fb2313a462c3272a7d230619a86d90ef9162e231858a917b12ec6e548bb898a3952013c0272a3122e6ab586d70061066e09e837a809b066c028804d06f5147e100851e808f011c02285472aa50b3685b939b059a127a459d149000d16f61cd85bd116522d63da81c491671c3c2d241db83b6073c8a6488583b6075489540cfa9a2033c44241bf837e44a42cb86928f531ea486948af8a024382456c5c7006119762f485910cfe197215ac56d056922ae26288248847127c24c92f90845147e0db851f064122760dc889c850b131472d4181802a0604142451f850206e428f48a78976365a452c4c509762f02451c5652b911a76ab790b707e5197e34e865e9143144c3c0489f84561a5410296da913b1c84172483b82fe151c8f7465f9076197a44dc46d1135023e25d8e46810706c4098808f073a020a290c12f0a41226e38c83fa908f07e442381f083eb07d4b5d81c491330f2c8324897830607d244ad5d104550fae1f583f3009241da0e9d1772012074c8a045b38a5e16ca449d5130931224625d8e14911b19dc8d78671236519de336867723610f861f08228911705fca7191ee91130e84038849e910f2a5c54187d9152522161128a37110708ac2b88224910306dc0989304814f00ac02a80a690ff13bc2768cbe90fb171cb03486d86ba07a40188651039910461fb84ed10da47fc20843c987aa0f248064879898a37e243bc0d9105d21c634793c1013106a60d491d090d7144c9b748678d321a5c2db809890cb0e6c2d2410f8a26183c310810f03d249ca2c3c35d0b0e0162431c03f0385182610286088b3f167c2c983f290c307a40e6485f898a397242ec345067e2baa42dccc10ac632ea25cce39097238ca42cccd50042335a427ccc304c63992426c4f702f1103e092840e9097144c3cf92fc8443144c11048498fba08a2423c56b0bad156e8ee855a908b12ec578484189762cba41fc4bb160120f625d8b289077081411542958ec6080414a4835845608a40288042905f1414b2740dd821e0372052c5ed014920a6344888e904f04c4097802a904b12ec72145618876145a1ecc3250ac1065627d870f07b20652142c2850a7620fa411c33706425424100866490231354850480f85d643ba406c31b291d201613c82e88c47188c308803090070ffc21748018daa1eda3ffc42928c210b23fed50700310a66001829887bf4e8c0b383df231111be6878df9266237ea211c4d508de108a382c5bd0b9200c21ecc7050e721ff21e0c3c107b11ff639284d88ff70bbc0f847f588da1ab21f1c02308de0f8a0b4c01302d11f8eaf88d308fc3131425d8e9c8fbf57c46ab47c789d61f1a3eac4c50976399a3e7cdc71b7e495c68045f7a726136430d87ae8b47161426783770b5617dc35a85a28f9b13ac2768b0a8f8f13b472347c1962619d458747bd80ea127a3ddc65527550c2e11282290aca0c2a3bac17f23de08a43ba94e28f73037ca2e47b5803a004408c47a9827e42a23cdc4bb18a105b6100814b020e05b23c1c4bb1d151dce25d8e848eb3008c08391c28c0b5914acc8ea2873306e41cc447f8f4a0ce430d860527ba1b3423f426f8caa09bc9b784d328ba1c24381817700ba54ea39ed3dd018105de06096aa82eb05d40bb86c28e6f09fc015472d86761e7c9c995df01b61b3439647358f3e4f740ca960f0e5b049438496aa8e531e7c0ca47258c42183c018472385de1b54a4842418c760902380d4850caa0d5c2e887a3293a1e5c38180988dfb0d4c97a46ab85aa1aac394464b8a6648622d1c5a30c951be6221842c8d97) (ReplayFast.packedGroup 6 0x1f6601387cd898a2c42013c7cd0d6a002422387d908861f8c40785cf03ea009a3cac3290686141422185b4804f141427683eb065212ec7358cc32902009c26743eb897639a20fac5cf0a261c2c3d187950e9a1d5444785810c9a22e417983eb012a0e74907852903e9203e22a84470fa11f8e22388e88fb31f3400484470d6a110c36d84bb109d1f4625d8e648f9b002422387d48efb13148e544d5866a1b1c02c84d50efa184c02e81e929b91dfe25d8e328db7173c030804f27791b1e19a80590efd1ad600488bd088e161e25d8dbe8973161c9c9437386e6370c2238dd086e7113c22a8dbc860313b42758e40814b16143ae885102920fdc06a863d0fa21a8437f8371116e44bc30086c680130294004830106e621fc25c85050a2e21ec3e284bb10b118fe2fc84ce897321fc56096ad157d0dce1808009014a0dcc25c96810c7d191619295188c7f0d0c282851710f61f14af8863f190a5a24319864519021e9463d84bd0e6231da322c3430a0a145c43d87c52be2158c63c463f8686141428b887323ba056c08e965100c64a1446a8875067613eca9c86d52d2217cc31f96892d1e1ad4322885a8d6b1ad4664826917c51ad66648c8b0e4609ac5b246458b0a1d744288149222e0fdc06a912f0c7a25ec66887d10d420dc231fcc9719d60bb413c8269055e2fb40bf826b16d917fe2628cbc89730024220c4c50976334a201c0c30bee186c201437380121e42180c009049712ec64d4009814a002427584ed0f8e1f341b28e3280130c041a0824b014a00241b985032d121f6428b86470c7e1914439825b04be0ee4281851710f61f14af888751192110456485030a2e21ec3e2887511925a3c39784850972027c55044b995122a5454688e7099e54f42d586b50bfe1b6a220cb4515a22aa444384cf2a7a05fc17894fc86e700241808341049602941b988410a0a594428b80d910f61f1412d825f2be234cc627809f17710dce1a083730a0a594428b80d910ea21ec46487c504b6097c46595f10882098c6a944418186098c75f8bd9099e17cca97437384c62d1a004c3010682092c05283730a0a594428b80d910e621ec8ee87c5250a096c12f95f1088212e4a9c8675001112e63ec820f1a5a1f646258723176511061808341014a092c1b985050a2e21ec3e295f104b61104a9c8675180911061808341014a092c1b985050a2e21cc8ee887b0f8a57c412f825b250a594406c8d3311962ee43918d8e86e70d0442085032d121f6428b864710f61f1412d95f1163a54e433a8a98860302943f18441014a4e9428b887311aa11c445e424b814a092c3e384ed0f9a0d9425c424b86e6203c28196890a2e191c439824b0772140c28b887b0f8a0084590424b86e60d0440785030a2e097c12d88732d12191c18083b90a06145c43d87c52be22b24550824b15150c06281851710e61f641dc8300901f0dcc052880e8497186c125480f901e594406c886d898a3a02407c4c516950dce05283730fc713b45768dc906ca36f2220c0a508824e9428b887323ba43dc6eb4373888202949d2851710e64774476437186e60dc4361440388060dea220c0a5274a145c43988d515fa11c4577424b818654ba052c0a5049614141a184410fc621fc28b887310f647743e2815b023651ccaf8880f070a325423b8c82901f0e142628cec8fc71104b2480a504960d0c282851710e647740ad811b10f61f14b2880d90882097c436871f06aa1f8c194851710f61f1495147e38fc6203c5db486d8a0a145c43991dd28e621ec3e2965101b21e061c28d8c8883092c3c08441098a32f44258c8902425a041f444418f02092c052886d0f420f4c44788f5088218cc45d825b181123d63d0888f07a6073431988bb098a35fa45dc505250a048412d87ed07d230dc3e184cb1f8521b63c0824b014a21b442582631afa390409084eb07d121b6052878104c622ea3c0c0a504960d0c28284ed0a2e21cc43d91dd0f8a51ccaf8886d0f02212cacb8c728f0321b4052824b0a0a13b428b887323ba51cc28988f50f021c7c47b84c5199523de31983430a0a13b428b887323ba056c08d885707ee10fc1c6849e91eb1314649486d84961414276851710e6477405294732ca2036412d886d0f420f4c4478c0a90db0294125850509da145c43d87c52ca203641a195f110e64774a39886d1096565c67a486d814a092c28284ed0a2e21ec3e2825f04b60d0caf8887323ba51cc0ad811b10da23cc38f835504c62ffc4078b5e91e71314609486d84960294276965101b20d0c282851710f61f14af8887323ba51cc19c80c306f621b431d88f1898a34ba436c4c51b15092e12584bb1615092e125879189762ada125c4ed014a0d04125886d0f221e8c44788eb10f61f1412f88f104b62a6c2d58aac91e323c447748eb91d6145a478c32910ea21ec46487c5099e1dbcaf885ab0be61abc5619465150923be25d8b2c8f2313b41a088e5098a1e448e9851691cb13145a4486d91de21b4276834104c6097c5a28a930652239443a887b11921f14267876f2be217cc357946515a1239628b85011639092e05288e511de1e84478858100c107361ae87a10a260734125963491e3131412d8aaa91df096c1318aa891cb02941e988e511d71404474c4bb162d2396276851710f61f141a0825f2be221b43cf8255062a)))) (q (q (ReplayFast.packedGroup 6 0x21cc46a91dd0e5e0ae428284ed2b7e509498e947d0236047c08e851d063249d44ec8ddd014a308a18ccc1b1ba2099c5c5430789f64e3411986c685fb0cec3b0835301860a840b6837a84ef038c072873683ff0204282800904ee07fc235887310ea2324389850509da0dcc45e82fd1bf6144c9d58633060d0bf628284ed0df60bf418c8c2506660bb49409379078a4eaa17ec353066e080406186dd23ea220c2f980b10ee2034417e882e83ff0204282800903fe11ae2da94831ba107fe4398875247e23240ff43198df6308c32d8bf084ef020400487b1111e216c4398875119211bc004923f03ff1414276837303fe49d46fa86fb184507fe6e88dd50252306a040c50509da0024245855706860204a9c8061257e1e9432985b70be61cc434c84430a2e5944439887510f603448ee88510f8a094494295f1037233d46788cf706de44ba040c0810a0a07fc25d85b5068636140c68e6883ff1eec28284ed10e621d48ee88c9250a07fc6d8886f099e166460b41ff90e647748e7811d023e0d0c43d87c52be214140ae928510ea232442888d50e5e199c0a484ed046212143ae931d28fa161418c83f7088e035431e88130d421bfc45b88bf08d609dc0ff89bd19fa02941b88333082230520ffc8c9065221bc0ff87b2863313b46c285a31b1902063dd850509da1c4c34f85b50976145c735851f0102231c734886f188902068ee88d5029e0c6404081b9248a39a42e787948a3f0d4c19b820103b2552c0b780e30006147a34fc3430a0a21cc43d91dd0f8a473c0ae95f10236034409381d925de4f7a2abc55700c21e9432987312d45155e28285570b6a22f22abc7bb0e5e1414242887310ea477446a88c9250a155c6b488b5133e359c98e947d09fa16142f9929f0d3e1bfc4348d5f0d7e357431e86c48aaf21d446488730f76155c07082ed2b9637ec4378c248aaf21d446487bb09da155c6fd8d0f10de0cb461285990ee1155e397848510e6235498e947d0b0a4774adf811d0eba1414942814909da22f41fb88130d421bfc45b84bb08d5122e00485570916222423f85050fbe1f54282887310ea477494288bb23ba473c08e811f0a0a0d0c0ae928511aa121498e947d098a14142768d8b088e232a3efc5050faa0d4c23f833b09f60d0c282887310f6477429087c5239e057408d80d10f0209e49ae854b04a20ba432987198e3201740bc454b8ec20cec1a982790642081c9ae84fb037206dc0bc8059033604f4309854a8f030d0c26287de8917155c1a185050012122c11087810b6a131473f818d1b151e0632a83430a0a21cc43a91dd11924a140ae80d1245a1314407886f1b59122e2ab85050012122c3c0884f10e6477494288bb898a36ba3c0c0090aae14143ea848b0a0a13b4242887310ea21ec8ee88d50f8a4a148e79425263a51f408f811d11761e0422384c51197365c4dc80a5182522ee43991dd0a0a4a1443a88c909fa17cc26784c51b59122e1a185050916213c439887523ba23240ae80d103b221e62628ec110de31c2245c3430a0a14844158873118e57c42da84bb098a21e419b848b1a7521e643c84ad176a099462648799aaa21bc60045578a0a002443c851310d608bc11087a10e2a1c6c2ab887310ea47744649285116a22ae04c84fc90f322ac43c446f86a637ec237886f184a22be1009475053205ba455c0090a0a155c43991dd250a1484448c4c51ac911fe061847e8a432354a3e86e7263a18cc8ee95bf02365094068831906a6572c0db81ab2bea4f2c17d8311027a148405e881102a9155e28285b50aad0e361c687be824f0bb4093418d865252da087c35729f60d5c100810f20de475c05f80dd831a0372444c7a110d5217642e8c16910f12ec2628d3a90ff520c41e45818c661602436c4c51aa9217693a8c0a90b71414a4185b510b3131473e484f8b6a21b23eac5b50fa920fe22a8b1c901f131425d8c56901b2d344378aae8fb3145c24cc5010a062c8a233cb4510de2aa2183c85723ba05241fb843f071a126424f84670236204c183815a8eef185ca5c413380fa04ca39ec59d29e11c3e261883e8db7130c25d8ca88d6b130c44846798a0216d233bc327065231022ffc4c32c8d033e19b80ce873f1c3c44440a78086029a0c0c011030106ee1cf81ba89c71d6c27145b589da1dda166c2cd0379160622388ae855319e433b429985520a622bfc79f0e79157e198880c8ab714042af451b8686217223fc339244d1166a34847e84df1e7c13744518f4616021c8c7a10721078e10082bc834b078c0d2422d86a608b2044c353011108761a1821c829f140c0a741f586820d0c55e41cd86820d141a18ac0804f03ac0cd4009839a009c00484c31bf900260e68009004e112cb2341cd8012114401384470976381a013c0270efe073401386b50012110c2278501115611641a1851b0b9e156c65f81f5065216d4660455b8d6a0024227851b08860d9425d81f51c8d146e65d8e5709ab156c87b445980121ad401381cd115614042278ab3161e2c4c22c83290af511660138009088607d458a41cd804e1dfc01380090886073436d844f075b12ec72041cd8012113c01383ad0fb21df40e6885f06ca17fa0e6c51306ba1e840e683d3111e194426a82f506764e3402784590c2619fc8ac9187009a45dc87f857f0a3513563d0835d09a9) (q (ReplayFast.packedGroup 6 0x2c4cb3182b30a2e17cc26184430d2a173c57f43ad8976347214dc009043e0a6c26087bb03fe4eaa14dc0090186087c2ab800f08b20a6c17e8499064a003c2ab80090402189c1d68b151cb238ec090844f0f8e0fa21d6c00f0aae0024100865b23de1dfc1d685a30ac5196e5638d211a360484317c6372a29189e6c1820f1aee33cc2b191ef0b4709acb4944998b021da41ad8499105516666bc95bd161512668ee88d50932161cade87c1225a2c222c3cadd041e48846bb429b88b208040618337045617cc3d6829b0b024f542c38e57064a349413591ef17590a6e10080c3066e08ac28d85e90716000c1a987130642481414d82b10ea1116610080c3066e08ac2f9846b08b216049ea84bb1c89161e6c08b132b7a397a16ac88f04421ec2142c327064a2fd210fc557001e0024142821f098a0b5224ccd8328e62c5216ace5509320b5419282010186348c13591ef1755087e10f800f0aae0a14004847f098a0b5661f83270931087e0078557050a002416a885f0b32087c2c345998a2608bc38a871b1156161e33b84c50931160619f834315b912665888d7f0a0a11d61a194b685ab140c1a282d5065213143e694b71afd0b5672d8d81229e2c4a142c557001e002414282fd0b02126426282691ca90a162ab800f0b020b5433b877d001e155c3d8888f050a217a16ac7b100120d4c0078201066e030c1c584550a3608ac00195090bd20a8435392052bf20b54158957108ea20922c0c00f001211ac110885f093213142ab800f00122c44290882b2bde348c13284ad17550a162818285098a1e345884557801e161a28fd1d11c6512662628c3e88db0d0c19394b688cf2a7c9428c08850b145c277828482f31a040bc4185830a07ea208c09501f90f8e27d833b06ae144c3b1871f11424a0432b8207048e0f8c4028131045b02f40cd421f8f6258c40ffc6570a35062e2369402821f194cad040a586a64b12010c6970d321594317400f89da00240078021014a062c087822d0a2613b43dd822f10d61c5438d87a1115607fc2238adf1642590c55041ff8a2e13142808b1e821f13b4087418b814a008400784ed001221d443d88c90f8a062c0ff84672756130420886570a36126410f863f0a022c8228dc337018647d422a862688cf21ec3e2887311aa119a24cc20f118a2aa2233c4ed08ce54fc24c832715522abcae28aa08933146caf8849909da0e2c0bf883d04d62a2c2b18a9689332b5c56895c51591119e1078aeb0ac62b7a22ac3370402030c4414411888e20fa1c5c20102dd062e0528021001e0024b2c887b0f8a1eec28d95f10316111c56f8ac90b5654e4590418b8f76126443d87c50a3657c4333818b043e119ca9c83272bca2b5a10fc21f0b56236ca9f421f95361bec574418b8f76126443a88c910a221cc46a84ed066e080433a80c323ea220c2f984cf169a2b54590878b2ad6062c2088633165a0e2c1b78b0710e21cc2010c00f09da0024010821f045b21fc2808b1d08aa23aa10fc4ed0442043e3f187d88043003c276800910e621d443d885711921f1405280210c7e09ac28f8713043e0bf4425826915022abc116810e843f1c4c54a82ef043e4dac06885811641147e052802110ea2324276863f001e002447282fd04d25a72010c0a510f61f1443a88c9001e00240ff802105fa212c2338327090a57945a3448b845a1f92242c0610f4a194c2db81b908e70944079869888cf2aa45579539021d0086010820d064e119c11095e51019008641e822108d62ab4010880c88d70d4c19b8201018647d444186dd013201aca8541ff801e5962087d5ef1531029600788448103038c072802a801f141404081ff014a020428284ed001221cc43a887b23ba23243e29285041e1154087846b0686473c31f82692ca257c4135800f182a130442e400f823a047c282887323ba4a14107845510ea214419b8201018647d42f9847323de24940078b7c88e726240078cf488d7043c04080a50a0a21cc8ee9285041e115446a800908d61f4c260847288d7043c04080a50a0a21cc8ee9285041e002419b8201018647d4441846b0a0a21cc8ee9285041e235431385e9275611ce6b492211ab9043e04080a50a0a21cc8ee9285041e1214134810f11e5003e27680d5256a44bc01d800f08e5043e43a88c90a0a21cc8ee9285041e13b431f887b0f8a002419b8201018605bc8fa8003091613ec28f810f2aea17da28fc3432be214148ee9285098a33ea245c3432be221b413591ef170d1216052850510e64774942889088df046c9d8446b801208040b780c306f60cdc00184ed1aba49d46b48357021e05b2052c0810a0a02940ffc5b50976520c73240a5814a0d0c0408505001221cc43d91dd0f8a473c0ae95f1023603440ec81ff0e261474093837386e62ffc1358b5086e709a41328b7683ff002428280a5068621cc8ee815d01a207648e7811b06a602040ff876106760dcc13c935d06420c1c3d7871f1142091c40243738012020443980a50a4214141a191dd02ba03440ec91cf023621ec3e295f10f021c7c1b98269098a35421b9c35317fe09ac5a882bd83564c9c15e41ff8a0a0d0c43991dd02ba03440ec887511921ec4447852110f10296040850508d600240ff82fd010259344258713090a0dcc05283c58976378a18cc2ef03560254aec40a590ea) (ReplayFast.packedGroup 6 0x7de0fb85b48d3f0c54058c31b04fa02c2345d53324b912e63d0945d007a164cad7403d86ba51749b784d300790fe61fc835a815702ac36142858f4212e206fc35d0f420a1409d871d01bd19e6135826916b9189e3d786268cef48846e7465b993a18fe2d68dce8aff2cec67083651ce9120e18d8482844f1e7c2bf40dd8672080411391f506ae1d8ca7d80dc84830364120463586aa498c877873d0f39189e9c69203272515fe1ab873509a64d543cc86570afd184e73b85ad19c517fe62485ad17d117c6135826316d116d69ef835b06822aea2d1c4f50955161e28393768a8f18e41fb84490a8d158632a945d0e1253322abc7a325f9151e06c8fc48417004c105451f86a606ac17780672bf913fe2e186170d35138e3f884e280f701ec1d141818f420602276d1ed0525135e18a818a8933463c1e5901e80f701ec22c42238872088a22cc59b24760942223c01101cd10268ac9059081245c215ac3e106360ad21c8c337052902869c6861307a613ec1ae833b0ec60d54142858701410c062e18030850b1e841ae86c704db14bc13640df8e2e037c02e88c084db1944136400f8f46003a0a9c153001212bc142429b8de61bdc3644285897638f2137c6e50a461cf423b4169827a0552050c26d0ca227e402e86dd014205a4105421f8b2611ca007c27906aa1c34176945d001d06061ae865526de1ee4269861309ae1a4a0a9c0090602087c0a9818104de13fc0048301043e054c0c084af04de13b422c887310ea4774464829b0722147c3cf93930d9a1b4c09286e50ee609a414243919d5609a4631429b8c7e0a6a142caa528e6303a137c447105620b441891dd1192215433c84af16320a14a39839104de1262223c4af088e147c137865518c653fc193953f1b41147e35e95f10a3e565c5fd825b18f9147e631825b19bd111e36585ab0a3e18d432a844729fe1bec607451f86521af41ad418182a6087c18080090a3e060427d95970e6a12bc27f84590d7a21ccaf891dd18fa34a487b8acc89ff20ac41891dd10aa116427f969b10fd060625780c3066e13b4365856110e621d48ee88c90aae168c28d91f50cae17cc26781810ec60d5438681d901ca151a2d1ccdb0c7e337a2abc6cb0ac221cc8ee85568a3f054c10f830100121e8c1e984ed0a3e20b441888c910aa19e42578e73099e130c2f9858b1c11147e2c083d30a3e12bc66f83851571147e25783412be2097c1e9872f2cce147c6a341818be22cda0a9c181043e0c0400484af02a5136e175956482a7136c26281528b0f0d743d087b90c2648720a9c6cb09da318459a8e71064e0d0c22394b72ca2367c12d826904ca034466e8ea902a62f2a26dc6cb07a6158443991dd098a136a2abc2630d6e2cca26dcb3528e61acc17e8d9e830300240c084af0d96131475784db1ce106060c080092d3d060625781808a8f49cc2698201066e030c1c580e302aa0144924802a8303087c1808009030220c442a854683030cdc3b181810f62155c2d182010a360a5432b866f0d565aaa2abc587098a3aba0c0c3370ec6155c2d1820106ae0e2c22a846b029a0a5432a911b049e1c9c0c081990d4e1aac0d780e300560a0c45545a3898a33722abc34104be57c42628d450aae2f2c2018d448b33194401845878682599a2c0c7a30caa1c04a7f950c8193004c00880c90335151e33c868a829b1d8c1ab94fb04020cc4393911b01c601549f7814c893313b46478d8715c6111c43b44598d961582180c009060212bc3c1440381860bac0bf91ef0a8e080c09e808b03624712180c4af0602116410f80090806087c00484bb18a209a43b94403880620b446484bb18a221bcb3995390c09100e25d88d718a10c0622c821f001212642c084af0a06100c061859910e6477446a877304d61f6c180820123de14922c0c49908b2087c00484af0806030c17e859910e616042c345998a0615822c3c2790b0e2ae45b382eb090647ba2c3c8d50fb62f2439196448b03097c1358cda880751a420142a18ec20a822b0d4830ee5126610f8009095e140c2b0883110aa16d424c4561868a0d6c19496728aaf147c2d58d9f013e2dfa28fceaf013e2f3224cc4bb1cc1119e2b18bf688b3087c00484af08b212ec69a4459abde140c41888550b6a12ec2578e60875b4b74af381188603323c9428ab8853721bc62f4285988e21bc739421f8012123a047c08d01f9009e12880e5004d003e3aa82e305c217442db94f08013087c2ab800f00120a6c04784c10f7619dc14285812c921162142c7bb09820644142834316262c2c1638ac6850b592433b8458811f0a6c004821f0aae003c04782850602310c19384988603003c2ab829b06020c9c25d8c388603140c007855700120a6c047821f050a0eb41ad882b23ba235423385872b7a09a45874285875a0644142845909d60c041348c3888b30d6c41884bb10aa147c720408f801e002410f808f00c21e9432987310bfd023e047800f0aae0a6c33b845909330eb458a8d830a0a52da22cc00f0536155c33b84bb0b31023e004800f0aae0eb410f84850322023a1d6c34506862c520c8c71306a60ccc176808904f255ac093888126ba00c4097812d2b2a064401582af040e0a62047c21f001e0a6c2ab8677011e140c1d695ef2a3220ac418863323ba215425d8459284a59242b08e3288b3))) (q (ReplayFast.packedGroup 6 0x1944a708797067a1cc434c86b102221ed41d285a5033a123c0ba827526920eca01ec03d0bfd05d612d8c90807b0284026833b0256060425c843d007a05d4af444739a96453c6a7417586760bd40ba803d8f42195401e945d0b26168423944b98302109a21ec67915e9109e35586ca865704dc869418181420cec095818109720cac6a78d0719f21544567432b8256028419d804d05ea060425c81758656189c2da832b0c4e05d45728af5067e54fc377882b11aa54d20bac32b084e58642888d61135e546410e835b02d6047c08e882b1b12477446a863d0c865094a3e80d5087a10ec3748175000e43d4231923a8c4f1bcc6f844b985ea1e8401e84b901de043a2dacded090b2cf4ade8da48303060411fcd0704b631fa0e5c3ab01f61a620c0c12b009a028417a818127264f14ac785d32a81060609587a1030237b475c86271679060609587a10656060405081cb1ac2453c57a41cb814216d4415862715ca08fc55d41818396339a050c0a102561adc2428348814304ac35b81810da631ac0508485068a2ff419282fb07f22a9a369c32702561adc0c080a1090a0becb20867904ca0fe45e946b78d6e308405086cb993a09645c746b781421aac5f4825f16b91aae132825b16d119f61328bd28cf3099454846778d5631fa050c12b014219e433b83488cf306ac3d282ef0ba24df43ab4677814204ac24281ab0cee19e45fe8aa7064a05aa33cc327035619e40b58b3c8cf30c9c0b587348cef04ac0c084850c733ae425f8e92814304ac02680a105de1744a4d80608143028431c8c9d15ea196e1b28dce8c7318e455d825b154d18e605086278c4e333c25f8ce28c4f189c12d8c668c4f0d94abb45fda23a10aa050c12b0142339c63581cb84b637c2050c7a1014104ae09581cb1bd5169e28f8030825704ac0e58c208a4318e4af542bd857a37c2260cdf1229e37b20c9c1232a2904ae0e5812b1be22bd40c98d61057b13049ba4193839604ac6f88af50a42072c6f881930e26373c12e8c9d0c6e545408d851d04ce2e3a0c9c33b09f6072c6f887af1b9e097431b91db193a5454068811b04ce2e3c0d582bd03260942290caf51bca1f2c260c7ef11be19da095c12b0396565c1a4412b839630840e5812b04ba327439683498a4237b2119c4b51bc904ae0e58c2103962bd43138d61024237040268d070ed2196c0958ded24461304958938d272604dcb55823325e6434a095c3571ac209d409083490bfa1cbc09582f51bca144c1338b8f1b9e1124287928505a61fb43f586e71152207c3ce82c10c66067433e85a703e5196e0e583e28c4f072c3b485211bda488c3134521897e376a1f1c65b1b81072e1f18b3b07c6072c6d186b718ca154475a41cb87c62cec1f186b71d6a19e40e58e4d09ee148437d8e8d097e3ac2290c3e30d6e3ad41a28d492be20f8c35b8eb50cf214843698eb08a4320ac8ee87cb1d421cbc29046b787c6319419386b71b462cec73a86c58a1e11d235bc3e316760f8c6328265179e19e473a850f064e53a41a18ea10e3e4f7c10e882b02364774a3682bc8cf30f8c37f45e788be1042285c4b3096a389a245c2ed09150a2e19a96910515122e36a827900ce122a268c50b0bcd034e06a80d3198d0f8e1348aa709a231ac380851118220f8c62486372a320c9433c44d184d20cec0e58c3b018a1adc62e851309a21b1463395970e161ace252842289a309a40e58c3b154e1adc62e871f0d662fa426886cb17f91ade25a8c670e5a1ada268c3570a26134437b879c8e6b12fc5934727966212d459e464988be1924251471d8642091c17446f78cb2195c42680590c3e0d8420744d1867613ec38a871b09a2103c10982198c3e21320e5c6f716761bdc63283270432072c75a871d2b7a368a38ec2190dee072c369ceb509f61b4c37d86ff8d663382369ceb50a220d0c63283271a921b7caf89519043a3a84415863302361c4c8ee942501a21bfcaed86d28dff0c9c35f8ce0839710143cf938d1d1a08cc0e584a91d411bde13486f718d61bfc6088aa70e030484acd95148dff09a437b8c6b04322a9c27d851104c62fa437d8bfd064a566ca8c46fb84f21b5417684ad0fc91bde10c84050f3e4ac4629802f09523172379d5e10d932d046d48289296d1b0e59884a9164d189e95886e48433189c10c8b3a8c4f09a410c8aa686072aec0528ace84330c0c1a1862718ca368c19382191ce9189e13485ff8d8a319a183cc9103ee3622181c627080a0c0c3d785ff18ca352412d833504f233841a983068bff0c0c31385ff04d231ac33ccbfd095a19e21f1c26317d10c1e9ae83068607189c1a184050606319473a8d49064e0d6ca74882b1d4247741f190f719c10c0e31384050bfe0c0c13483e317f90c0e1348c4918ba53a418186f118a517fe13485fe8c4f189c192834306b620ac8ee86c304d2083ca758e748d8749049428c108d6f1acc5f44627880a0a1c31386b7064a1b0c38f86c906860c941ad882b23ba319473a850f043a057408d80d1057a1b4e1328bce857b0d4c15e46cb864a1b261a1835b105647741a9867904d206ac920821d02ba046c06886c7a69a0ba2362c4bf18a5013619d84fb25d20132361c6df1d4209a462e46bf83ee098c73a46b78d6633841348be88c27184c75846b384c6096c63246ab9a9e0d9469546a7864a) (q (ReplayFast.packedGroup 6 0x2c01e80270e4651a4028803b15e90146005803d0e4651a408e803b8be2338412f8bce804f009c028803a809f32746f58261171d00ee01e828700160834061837b080617dc02782a70492456482c90ff007605f43fb87d7016602b4204809b01e64212028c00b007a009c3d7861b01860dec20184810bed009e01e80df00160ce4061837b0c761c9c08084b5004d00f601e80511a0e002c23f82fd15ea37ac6b08063044e0af2031c00b05fa358413a8af5040205bc0b880c306f604446f684c106ae575c6e788150a1e0a4439982d280a3002c01e847f007a018c005822701860dec100816f00a211540cc82fd067247d406a810f1a922b3c6a781212a2a18dc695410f8016030c100816f02e20dec088832504ea0a3440b95c681ab089ca64820119f22b946d4832502d60d6c36f81af1056367439295f5032a135a031c00b007a08040b7817105fa5324061837b0222018c06a85f70d5e04ec2398ace81ab002c061837b06720d5c0b64063867233e4192835b027620b435788170bee0a341398294807b00f40318d6101aa002c33a83d31bda043c57a40d580c632746e08deb0c7e2bd2031c03d01aa347c67c8063001619d41e9847302c5018e63f8d4900c62b3a06ac03d2982002c0aa80d5007a002c061837b02220c94a6095f1105a205c0b283b30d5e4e4c3cf812b0d7e05720b2c30715c9057667395bd1921035606a803d001653040aac61b01860dec26c822902220552055c0ab0c090356095800b007a030c1bd8111064a5304af8882b105a206c40b830701aa0ecc20d87330c2500f601e800b0cea057457a803d02ba058e005861b01860dec1e985f7159e08a4088964102a9057601e815d193a002c1e9805c82bb00f40ae87850686002c30d80c306f617dc11481110d5e05c409d867682bb00f41a1800b0c36030c1bd83d30bee08a40888d4f02ab1abc0b8813b864a13b41ad403d807a2bd4095803d807a04ec6e08c9d1bd60d442a38dce827714442bf852104c654641928c7e807b00f409d8b4110961b0a09dc03d027637c4425836882770574386879f0276002c061815506f505766738eb51cf616b4729415582220ce43cf83550e1a212ca9587290f6a1b9401386af25c21674b4d82e90fd209cc40b96271a6d00f601e8af5007a04ae59d8263157500f601e811d87c637aa01ec03d0203184c727403d807a035671a8d1f0d4e32e201ec03d097e333a01ec03d1a92018e2d68d2a807b0c9425f81f71cc5009e73684d119b23a842be8e48801704ac01e800b09ee1864b4885ff025600f400584f70c325a441a48027064e04ac01e800b09ee1864b488063090a096cab6811d0e69018e0318101007a002c27b812b0c325a4419a958d08c2055437680c5054e10b412d840119c6028406a415582020c9c0138735068a04ac005835b105623542308511043a51f408d86e7032d04061938027007a002c27b812b0c320cd4230847d0dda0314065858f022a10b4817951908020ffc319802b109a02342cf81ba804f04ac01e8335001613dc30c969107ae37c4080825b004d0406095800b007a0cd41eb8df1064e547c12d8100823b00f409583350016563436886d90c32118403582130d2a21342cb816a81ab0cd4ac686d10db21864035889d0426213205cd1dd09061524a1281b101a202e4999802a801700f409595390016314c00584bf18cd002e095800b2a7200f2055c4b529dd002e00580ab1ac237b457a80d5021f453c6f840d5807a04ac14282328157002c031caf5007a376c27d812b04f20cd43b084a91bca018c64e83530a9602949ae820701420ba43908718814304c4097822c80c704ac01e80df00bb196c6f8400b8016096c01394c9064e0d6c242882b105a235405088d510a247743ae83270292453ca1295bf28fa4c740b28d7b00c6047437586e91b26362427883f7087603540554027864e00f4095810f004e4e4c9c686d90da20174035863928ba10d410f402782565324013410f99c6339c1428cd9094e333a013c7a10d91002e12d803d0256043c9c9938d0da201740058027025600f406f867c821f096c1938101004f04ac01e80df2c820c9c19a82870ec2043c1818b1b1576081c286854b2a3218cc013410f864e0d6c4168851105623548ee875d007a04ac0a48511043a509498e947d02ca047c08e810f0a9605aa087c58519c632e46678cc701a61ba427883f7087602ae31e8371225e104c30080aa820313ec095803d01be590413c83351682339ca7483530a964d741ad8ea710564774144815b02ba046c06882e904a21c840bc400b89f60cd417581b30b7607cc0fc93cd0015030627b87a50c321dec366951f061a577c1ae80c12afa00c2050cae50dde1a2a030c0e327950136a1f80fc807b0284095803d00c254dc357804d18422ff46088c53064a09d4089828f102a47742548c5d08a22a9c9ba8c6a809b04ac026803d00c21e9432987310202376c25e8db6820304ac026803d00c216dc3d286530d321cc4a9b833b0c8213ec95f8163014203ec079810f08b20bcc2fa82651735013611f803d025601842db92bf0c0e54dc026833b09f602843b0817506b204040aa80f50b2a01842db87a503025aec179410182021d64190820b0231060621381fb039607ca0bad5370d5e01842db92bf0c0e15b43d280c108a2) (ReplayFast.packedGroup 6 0xa3e26288a684470d5c3c78715051d086629785310431075e0eb853c814b09e40528003055d022604486d70d9e04b4076805b00d643f20d1c2230872068c20641af835e16fc0fc428f81da5332146c8852ad1076e0ed8ff6830b02440c2428b84a209342c880ec850b1ea48044243acee536a11fcdcb0c6e378a0a0c0cb0281089e100833127dd0656271810e82eb0ccc3764009895e0022027c6970d32010e2db805a8013054c0048181009e05d46ec84610666032c37680c5022a065430e90b92a5e062c02194af0a4a173c046869c832b096c3cd4175809e1812050c4ef09d63a22027c009009e06540ba80a10302065c25d822704b631120fdc1fb1cd1089e1b2825b06cd07ee1b28e9e82eb002402780a10302065c028c4bb03ed013eb2680090302013c02887ab066605d40fd405183020024b26805103f507de6e583651bc5069618b830d217102860048181034a028457941a5801259640c08845032a096c0cdc4bb1545065eab587a30e161144017864d117200c42e1874c832b031419986ed08c2187485c8777031608a410294af0b9e0aac1b1875282cb193401885c30d35028612f825b151e059455240518a261d8c19986ed018a1184304861d21720b7c29587770abe07a418b82ab080e0064328879c809f0cd4ac6828509ee1864230847d00a2031437691e9236a10b414e84e108020ffc0ca819b109a0d641ce87210142128a004c0090ee6054c004804f0302069413182271002065a0d2c26315e500260048181009e07dc116883d034a08fa11ac4ef046908fe11984d50fa108d62758e96846712ec74b41a5866655ac36a86690a7e187c306803106c6198435a845f07361c142de849f07e606943a9422d897637720fbc18104c607da109c4ef09d62cb20fbc1f70011082eb3b875283ef06040278845041619840fb83350daa14fc30f956b0c1a00c41b196a30e0a16f43a982f10599082e33481f7acea06a445e404f8302596410581f702a6013c1168263042508b66f382279bd215746e641f78666002437681f72c9a098c199885906ca43dc8ee882b0fc218ec10784c50b563af210fc4ef09d639a20fbc33300121bb406181f684271314754420bac9a07ee12d880e83ef1894a97849a839f2bdc2278aee831b17ccabf41898c9a22e20c1c5130aad06060c084bb18f502e605c88c6830311040c1815302c60ccc06587910a0a063412583430976060436d8cd70312335438985cf05da1d4c35783770dda231c08a8549029e02e485b418d82a61e442828163001e092c25d8189868632340c68cd48307054c2208183039e072c25d81891935073e40084bb193633441348be481730d4405c418382a60ccc22086690dda1e4428281810976326c66a818306860ca431d94b71919072e27784eb19a9013e0638625009d06ee0f985272c6d06d622e841683330bb43868634832f379c12e8c1e832b1394a65418b818e1874b3d82de8307060c661418999a2335c2b18cc28307334466a855b17c90606257817d897633320bcc0b529e6019a0bac61d08c2515c85c869b040a1644332417190aa4744734416d84d22fda0b2c61d2a85058e3d284f706d5057625d8c5482af12ec6934155829204842e08157046e08d440e413b88c21874abf412b88c2031c30e84c705bd042e0d5835305de1c34b35963b26e64dacb05812501c6039408585cb0a4e00aa08ec2c305b503361a680d908e2191c46e88df10161fbc12180cd021f0d3487541058f46195434c410181da093a06fc4612c7903560039311031103360ce9178819303241e4849881930f0c1e783d1201d02ce03b925f289102b680f83bd2029026ea6790768027004c223406381260234015403d833e4612013c50b28aa3a8a005c00b0672009c063862523ea13dca2f87b700a200f43d7828b0cc2555c3a3873900c61ed441a949f0942008c00a8105062e039c1d685e7106648449d894e12199018e005802709ee0aea01ec00b004e517c3cf803c80a3128427b82bb05be05fc31284610a560ce485c8203018e47d43db87b523d2039c2f3403d8016009c0638625007a013ea9784a0807b002c01384a10016009ca2f87a10672189427b80c70f6e03341a58229062e060c06391f5278a1b8432f86a30f3a13748da842f08be0e22016d5b71b6d009e005803d009e009c10080c309f64e4c8f78436804f002c0278201004e00f4061847f23de00b457a8a9104d62cea016c00b08fe00f4061837b29ca0e443d7820107160a6419e82a3067247d427d9575005a018c6b0402d86f653941c88111040247bc02881210136556cade962926ea0bfc3f5881f05820b140e786e7177a2f3c5e3818b0ea612f4016872481373ad41358bd280a3368c1358b80809f0144027800b007a51a401d4063857a37aa02cc317040a007a028c051009e002c27d83e700750146027800b01860dec02887af0bee186c2404051809e1e8401d404f807a002c02786d505e2030c445404f801600f4013804f02fe030c1bd80c9271a4e4c08a816f0c1e0ea402c8043011606d48e2404f804e002c01e817f01860dec064811502de54bc3ba83a9062e081402186210bee022c02786c30a2607a41b0879d2d761c92027c00b007a030ca97861b009e376c66782631d19013e25f8100804f002c01e82a1004d00ee01d804e804f))))) (q (q (q (ReplayFast.packedGroup 6 0x7d41438763095e036c1168357029605c426584c909d602841098235043e4eac23a93df043a113c3198d991056046c42b838d087d05c60b88b4504d22ab20b8d3df106208cc25d817082970cdc15d82012492052a116c28f2be220c442a83eb09763a5c11691d0847f33341318e8481b70a1c0a980c503ea1e7c19d80db0e121cb407181a90a26212c35941a98d7a57c441584bb23ba2c9466690f71cc106361aa84e681c7123c0a981f5050e038c23087bb01821e8c0c18255054e0cf40c640e38496038c125967502a6031419b8349065a12ec5788dcb1bba06a4227823f19350d26181824b83ea123c385851302a60a1c19d884b094a092a11fd1fd23e5038e25d80e283eb054c0fa823f098a0d2425d8e948693593419284c503ea0a1c0a9833b018a474c1a4858306961b7c23a821d023612ec74381071b2d0d2e1348aaa869312ec1318cd2843339842278e84820f228438f851306761bb43da80c50432041c1409261081e187c1c395130c9108661ab87630e3e1c7445041f5898a086425d96451bbe0d241a1833f03ea0b54573434982a6031425d832d09de13e41ad82b3106217cc42a91d30a2e110c21684e11656144c23a821d0236127438f8d96843313145a484c51bee0c9428286df08ea4f7c7578dad10560b5410c433989762cb423a8d98866b01d407e428f86860a3a190c7b1111d0c1e01a8bfb0ab634a2137c0351802156c697422f845e2a620cac149032900fe1aa94ff04de148c93c864d0ba2535401f430180e204d2125c0c5084506364228149117a0c04181875b049643dc3f482591192585c13a8d5f16f206342dc430389763782180c4bb18390bf612e8bf085cf0c3c25b416580b6059434b42db8c9a0c02169c7092af90b0e0638625067247d215ec6df0c562caa153c4610c3a55fc09541bb872617440d582ef03e606ec88e8432854308fc0a941d383a6358a00fd6310cae007a0d4cdcb0352377206ec76306ae02fca7d80dd0102188434f91e4816315ac058429d86a64d920d3c50f034d062e230818a836b18540da40abac8a02aa06fc12b01bd0a6e299851e844f5994aa040bf817e089a136c53904d90a660c08c7e80130a1c0044295866e53442948224852347d444f428f86822afa11fc33b07ad08be5688ac90ab62b52116c23504c6072a071cde101c630720b1c16318a9013e3d184610caa5174381804e8447477446a85728433477467690f71cfd081e08d821c83a70a846b441af869a0364225882e833706040d48d0282ef195408287a3028e15940bb417386aa0ba206acc1d171a05cc06a4179842e45aa0b1c44f188905763d1936e828f19543d18696825b2ca42ad8b168253144c117886b0caa528c34a85c50445038e6ee855b1b95033eab5870b275653e409240b183c20a2a052c23f1bb902261a988ae810b1d8c1ab94fb011100d601a80850ec60a1c004835729f6054c044c3910662080406380bb044e08ac44180b1005502160a9803506620a1c0048201217200d40a982870012080406391ef01c620043d684f9019e10dc26f403582a602141438009095e12ec261812d02ea05740b180350a0a0d0c0948329296e02941998d911c220d4c13c82ed0112031423085cf26ba05e43a940a5822a06446b5845d0176031403180a482530d0c62c8e89064e0644a5b8d98806b058c25d84c5095e0a1c0048213165a23f40948147065200d20aec12d010a0a1c00496592c8a203c2828343064e52dc14782210fc212b41484147965e1eec59241298e1e2b840948b24806b0d1428185ab006a4f54a8c882b0ab2179446a829b24b904b625d8085050e0024578964d183a123cb51812d02c6065c2e7845d02420de4b3a8de11bc654543f4832f0c6623242d88770825b123cb518d5f0253173c176808905cd029607e80e5027902160a98175022a04a40658333010a038c1438009028e05740cd820f06a609e4176935d025a02941578207005606dc94385230036046c91e87ad0dce019c8e381d325e2061c5ec419b825205d40a3815d022a032c199808501c60a1c004819b06a609e4176935d025a02941578207005606dc94385230036046c91e87ad0dce019c8e381d325e2061c5b082691721066e25784bb1b2105760ae848e828f04a404280e3050e00240c881470336083c1bc91dd097620ac2d58ddc83370a1c00480e3010a04a40c88147033606bc25d8c0c835f156c1348d5c833713bc282812106f20fa4258844f1179051e28281471bea36ac2368c6e828f066c0a384bb1b31066e28284eb2cea31642368d98828f04841f4844f07d504a641e80e3028e0a5414380090322066c094855b11a61f1457785ab15bd051e477808582a613dc0718219050e002419a86d50a7e1834245866902ea044414c8085091e05740a3820e82bb0d0c28294b7064e12bc3cd40858a0a55ac018822d0686021410794b7064e0572042c085028f12ec1348c0c810b0d0c2828121296e0c9c0a3826b097602145ac82f1035d08b6116829d1abe35a427582a1a4ea357214ec1210976378c11f95148533211441e8269155e2a8c275856315410a5625d84af1649038e07181528523203cb2682651149038e143800901760ccc376813d01ca0314b32808f88be023a02bc0bb00c6117c07e80e500ae00aa05dc20701c602ea058c0e50161) (q (ReplayFast.packedGroup 6 0xcdc0a7416382a60d4cafc815700d651dc08e85790502208a0abc6172c11054e07581e2829f0804b0291f482971c6ca96412d800637ba08fc06b01da094a08ec7650ece00c2083c56b280103fe186904a81bf0c7410b821b2085036e001958518d503660018c9104b6304206ac591053903060018bfd18d2495c62940a5800639e4b118d2a81430a24a50405d80ba4b248b9405d8d5e1ccc9649174807b000c318803c80a714342bd40518006327402e8af480971f3c92b95ed1bb900de38383fa806b000c73d40258e26546a004c05b0062170c34a4003806e000c01a802502a6002425d88871a7e2b2c693804b00a234f493a83291a7256f41c98cf717f206ec1328b728097000c01a84bb004a054c69f8887006e190402582691a71014627584ef1a79012e0a98009058600dc001803517f22ffc2758466806f000c01a811e8007012c028803700060c940a980530a060d14a8c84bb0c6659643878b2d08ba173c2d893d48097028400184bb00a2054c3208037006a0af40258b24814300d40a980510096009401b84af1671014605080032bde12ec41588d5006e0142050c03700a5014659495c5162d00de004815300a20e4c2828003064a12ec1a1964b01a211d436f8035018a118407e80a102d6030423083251b22314424380df006e2eea050c02502a60314028850500060c9425d84750dbe13e401a8d9b1d16012c74f80db0e260362028c50500060c949ef84bb1056235423a8051014a000c19293df10562354282805124ba1b9ca8c8633097600241a1964b01a2087408d86df04ae0284060c0030a0a0c940a983432c96034406293df1056235492e86e7043a046c27c814f276248ec22f80fd07b610a2050ce852b8a3982028c0510a0a000c19284bb0686592c068821d023611d436f802500123a646cd8e8b0e2614745e281d904ce316a028c50500060c949ef84bb1056235423a80a100a2029610795c51b0901460018505064a0284a8c8633001200d410e811b0686592c06893df097600943d7882b11aa4974373815300a203143ae814906a60764aed82fb2c7a45c487f811d20b208440b140a1804a1f82001c003014a0cb406084c50976054c27785031bbe123cb518af11b9603542f980a10ee103562e78461018a13e4219842d0d2a0dfc1ff863306c611bca8a40a58606000c0a986412c99000e00180c1014a2b6457b8af1039e2bbc31b84eb0a69029601280d50976048405240d5804a357c27581d280075934004803502a613e41a98003018a12ecb518ddd08be0c646e5844f01a90296052951481b300942628e9c8143231c06c88d080070e2c001814a80a3054c22f9664801301443c880a100a200240b6850309762c5c57886470c8902860288053804a2102028c0510142014a06cc2232cb90286257818109761314196850502a6333466980c509f2326c06d84750e263232029c05300a20604282800902a612bc05084eb03963334661804b19360f6466840a1895e00240a9817d09763354661804b24ea3342029c051004a12ec66b40518142014400484af06ca054c06284f902ae141401284c5065a12ec7338e6103ee11d406d87131b09014605083650012054c01280d900a2041c02584bb03f5012e23080c50c3211f419d864106f656343da8053278a03fc02585530b5d041e2578009035234a206cc05106ca098c3e84051804a0142050c009004a030405084bb1a7d030601283c481430d342828025064a592c06c84bb1cd5009601a8024807f1e8c386803e804b00940508153025a013c0cc8025095e041c0968153009e0304050850502e20ca426284751a8a088467d41718a0a00940508d4707260884977847519f9030605080c0825b02840c0812d02db12ec565412d825a041c01284af02a60284282816d0f460a9c977847502e2060c12d8bee82e3096c5fd416d8a0a04b401284af02a61184050816d09de0ca426284751a8a33ec06284f90a262284447871f11e21a040d78433085a345c1c084e10802209c24e416d820e0284436412d8142047e25d8d04820f0a84012c035014204b408380250142054c0ac822f0142041c012815302b24bbc08f8505068611d4257816d089e13140b8819b0ab64934183837317de0344385963a833702841348c0282e309bc6aa410782a6009405081711a5a140408f82c317fe0c9c56894e9043a11d46a1811b020e083a0ccc4c515a505c6012815305861cb408f80a1098a09a4600411f81423424012811f1a1a054c681855b17e205661ab876309f2052a08fc1710049035e08f80d702b105c605081530e5a0302012c00901420094096c4bb1a71009601280a104c60602071c331240e0662012c0a10302038c0a980091a122b140128d0d09de066a012c02505f9038e05080090183131468540a1818212ec071815303ea02843d18287054e013c25784f9018a06a438580db1546096c55b40c183ea054c05080c1009e12bc071832503ea06a41f581830a020ce2050c0a10976054c27c82870ec612bc0b883570296084c0968aa28427028425d80e309de054c27c80c5064a07d428293df1062215428b82190e16036a0b8c0e3014212bc25d815309f203140fa823f0e16036c5948263156d036e27783250a0a0d0c9ef821d056620c408d85f310aa4ec437c85168143038c0a984f9064a) (ReplayFast.packedGroup 6 0x8fe1ce84bf0825087e194832f06c5083e10080f301f20e5c07f824c82bb002c0ae4165a4f205920aec1fb043e05c4005812d085a04841078247055e0af4178815d08ce027c11f415d801619543dd815d28ba0b0c39883e3026e124c0fb838f21890af6005833904be0994233858106e50abe123800b085a04b40e5937523ba20ac090833f00160d6caad816d2a2a0c9c1f1819d0c6608e41b9956b08ce10944334247801610b42278247229e072a123c00b0a2e002c227812d08ce096c1b980c30eee103425383e300b247bc11ec25f0671083e005812d06f60c94216827502420cfc0b882472be20874107882b099a08f42334247801604b41bd8325085a56f40e5421f82e2002c096842d0242087c22787a3039656f40b6955b2a2a0c8c1928327033a0f8c319837b06e608e4ab580c3013e119c45591f504a202fc2db85bd0d1e46a407281f7012e032210fc00b085a04b40b8872f0f56083c233821f047f096c1b9421f801604b4216872f0f56083c233833f043e08b6a0f82c2843f002c216820f08ce048419f82ff064a0dec061840d094e0f8c289821f10421fbc258421f885a0b1416086e708fe54bc8f786812a49083e005820f064a0c9c1bd814d0995083e00584750a1e0b0a0e9d1e7018e47ba0b8c3a502e2074c415417189c605c447041d382e2083c1d991dd0a7a4a120c3c357024a04020b8c17107660e940c3821f09c60ca40e994e907cd074e005822d00fa074c0c8823f06ca0af20c3c00b08b101f6199827906aa4a04447871f1142070c3d882e30b3a091c2f7807d038222e40c382ae82e3138c0b88535074908b627183b3045a14c410f422d874a11dc27181d305da05c4167822c88ef0e942718329076611dc08d821d0a7b143c15e447788ee05c42718535858e08b223bc3b309c60ca400584770f6253a444783e688b311641d98531874a0d0cb2b822c848b0c6c122452b873621bc1c94527865a4a543b886bb09ea1102291c7f5050604d2290c36b2a2a06ba123c2470385147e1a986c68a2f21ac285c3e309521032282c12d04d61162281c6330caa072c37182c28a0316249a344fb8b7622b227bd15522b60ed47fe434f870204b420982d1086907360e68233069e07d2277c5b70b860472276c1810752109c0d482cf03ed0ace27a82b289d71d743ad81ca800b0c9c002835a807b1eac01e42b589e613d42114225866208a415a822489cb0de4371821287a3431c0a18ffc876f0cc413e86cf055d02b605683d1079e0edc80b443d846608d4233846d087a0ca436240ad815a0f541df91a084c30cec1d28261046503de07b916487bf0fb4984416789ca0f7c0b385e289cb0f7c27283c7075e405a272d00f0776462a271c00b08b10bf617e826b04ce0d8a26fc12d04c6119a26cc66709b1137626e846f04c60d8a26ec25d04d208ca145c1e705151366241862d08ca46dc26bc44d08a6111a268c3831091132e0058372899315b415744c78a5e5672262c437097a105a261c00b0f6110761ab820102b2030c19b814f29990bf619d834b04d20bf20c3c187083913062b4856f0d3512ee240835a89731ec401e42a985522234339867b237912de187955e896b17ec1b144b1a1ee0b0a257c7030d9e49e413e874f061a174412144a5846643dc1434159810a0562251c0c70c3a118421540d38dbe11b2001c00301a5128600194e6804f000c013402d800600b224ec0032aad00ee001803a8937000c355400b8006002a0cfc003033d00a600180288933000ca70448b800634da243c0032c81121600196188907000ca6c44818006532223fc0032a3911f6001922488e7000c6ce446f80062fa2236c0031575119e0018ce488bb000c4ba445980063aca227c0031d6d112e0018e50888f000c71a44418006393a21fc0031d0510f60018c908877000c67c4439800635ea21bc0031add10d60018d60885f000c6d2442d8006369a214c0031b51109e0018e128847000c71f441b80062c9a20bc0031b25104e0018dda881f000c667440d80063a42204c0031d25101e0018c5c87ff000c73643fb800638721f5c00316610fa60018de487cf000c75043e380063a921edc00316090f660018b0c87af000c57243d380062b3a1e4c00315e90f160018b3c8767000c59d43ad800637021d4c0031b6d0e960018dea873b000c6f6439b80062ff21c9c0031a3d0e360018d408703000c683437b800635321bcc0031a9d0dde0018c1086e7000c634436b80062a9a1b4c00318910d9e0018c3a86c7000c61043618006314a1aec003178d0d660018b74869b000c5b4434b80062d721a4c00315210cf60018b808677000c5c7433980062f4218ec00317a50c1e0018bbc8607000c5d342fd80062f3a161c0031cf10af60018e74854f000c73142a180063622143c0031b9d09be0018bb084af000c65c424b8006336211fc00319c108d60018cc68467000c64e422f8006338a116c0031d19087e0018eb08433000c58d4213800634aa108c0031ced07ee0018b3e83ef000c71441f5800637c20f1c0031681074e0018eb4839f000c72941cb80063aea0ddc00319cd06be0018c6a8353000c715419b8006382a0ccc0031c4d06060018d1482fb000c6564171800635220b6c51106860484ade928505fe56a20b1c2f1291101fe03f807107dd054e0a995f902c6))) (q (ReplayFast.packedGroup 6 0xa6c80e42cb859622c2149c06b0df905360a6822e82230ec40888439067e595c211411187620d9c08880890806095c12f830282230f641d983930d76030c194872f2be20c1441684e9102e232415d852702220a4a1d9c34307b10a4eb0082928763002c22543a789320e9a1d7c7ab05590e9e1d3823b046e430a1d3d067047241a207bc555091203da1d0c00b03f50e3e10f81710bf60d8c20394e906d50e2612d840e868f103c23882a6832b11a40ca828683930c5cae980fe814b22cc13980a5228e07248824335805e101a093c3cb024d0c56226812685ab111409342d3878e049a168c4b3024d0b261df812685830ef409342ab8776049a154c3b5024d0a6e1d88126851f0ebc093428d87aa049a139c3cf024d052e2d481268253052c09441138f46044a126d243049909863d184ae804b0d4c012425d805e0b520cac50f03290956005851a84830b2426840d78a1e035a032c0650a01041e2cb810684271e8c169420b8a820a6a0a5c5130295060e1a883f882ab0d1c0aa4129844204a2089c3570ac1006608e8018814b0f0c093402f830602949d587bb0cae00bc089817100160d3c10581590a35082e194820b07a610ec36282128417074c134837683a70ca4168841b0d8a0a9a089c183014a00bc08581d307020cec20986c124ae044caf988cd04e620641c8931706c5074e052810b03061eec01781bd04d605c20dec307058e0d620cbc13101ca06dc28f418981024d0a0c1c0a50f76002c0c1800b03f60b0c287812d005e0dec19284750859060e0858124814b002c052812d005e0dec14784670586002c0968325283e07ea052c189014a11b40cb818304c605c20cbc0a5005e0f4c1eb82d1083502960c4802f014e062419484a1001600bc1c2941f105a23240524189805e0e042099257118e477425283c8821f09d409081132c22043a071c60307b1033e92b8412814f07fc14c402f832e00ba03ec49b08de097c1a5402f805e0bb4178807d02e2029c1358348814f05c4240800b024a0ca41ad8269014e021401d40a790564774920928506ed01f60b8802f05e201f41c7825480fb00bc178835704c100be06780a7005e05c403e800b0a26137413180e30879033e017817100fa55ac06741258a0a0ce2053c02f02e201f4ab580a7019f4de49d581252a520e3a017c07d0f4600bc12a81892a05029e03e817104c21374061883a80fb029c0cb8171019e1c2ca7c800b0a2601f40e9879d062e10f4131843507920a1c0908233079255ac287810f0fda1f0c12e824106c60eb4061845b23de00c438281bd10c9074e053819702e21c2c005807d019e0454199843d03a610d41e482870242143c08787ed0f8609741208363075a030c22f865f0b361644adc9563093d074e0058171031f098c21e40a7814e144c0a593ab0cae22e4ab581250e16074c3d1875302e2172c1c740a783a61e8c14681270a261c2c19984f9018a029c0c783150f260aa407d820b058205c42fa874509ba43a401d420b866605c4ab583a1041600c422d84dc84171b5c10542a98ffe13841d9833526c5063e14680c509f2045c0e987a32ad6144c385879d26d20e24154842b0ffe063c9b142a9a6d2031427c81272ad603ec15485f526da224a154c59b2862200c01840a7818a13e408b811502e204f420087ff01e6029c26e428d83a61e8c2328127051a43941558465024e05c426b800b24760aa41d391c500750e9e3168483232246bc1e69020855705c426b854285534a3c2d9859b05510a360e987a302e2119409384d700161c2c872807d022a0a34822910f07a10a3624f95630519074eab5870b005e4de412a8315061a0e9c0e982ab0b224db401885ed0d0e119442180f909f25484afb42ab805e1c2c9bc888f0e9e0aac0c4954d00750e9eb3b94d4831311440c441d384aa0c3418a802f024e002c38581970eaa1d440b885912cee47a445c83a70bb617a488781d31022473426c43b7897a049a187c1c300360b841878894876701dc9c540df841a17f406f42bd88d20af21d4c26f0c6e0c7217cc2f905e90e9634a82a902e1007624884950831005600a801d012d07560a181d511324352011c023003a039a064c0c907ea049a1cbc453024d0e3e00586670f5a00ec04282fc849b4b7c9c8824c83a705fc18a831728e2541c0e9436f871e049a191c68521f202b2146c4f7273a3fe41dd9152843b049c1e088070519047e36b86cf023d021e0438126815b0fcc056812682cf0fbc0b381268347068c09341f786de049a0d4c7e702b5066e13a8343064a05520ccc8cd0226206498b4169866605a2093c12707510606305864d0d2d05f61a2923f2619049e00581f706520f6c0be84270336049c0d4800b03ee0b1c0c0819903060bb403e419987b60d0cb2b8198833710dc00581f706520f6c23a850f0335049e00581f706520f6c093817da9d20fea093c32307b6002c0fb819b06ca05f419495bd086e1c4c2888785043a046c09384ec8647002c0fb83450332595c213409b813652ca038c13707da01c4177809685ff17bc43142c58b6e1c4432981b90b490b063ee89fc800b0d1400242bd8eb60fdc40492e6855f118c20841ff858e103a0a6c2330942595c20740dd843211b423881e2817f05fc1db4085829a02fc3b1835729f6020406e808503fe48ca123c5110439) (q (ReplayFast.packedGroup 6 0x962019c04f06660174019808305da008c24c82f10eb60c6c14b81130dda04ec03e83c90826043c19d406d88260fa4253839c809f0174011804f01564aec24780af024e12a4069825b080d013e01180ab004604dc24c805d00661da43d1806d05e6123c03e8655009e044c398805f0412021c0bb80fb1fc101b602e8033004603ac24780d90532036403640eb804603aa06cc75b01a6036409fc3eb0952106a06cc19b01b1034e069824a81d71e8c2e8865505be013ca2e81050e620e0c82f80ea80bf0d240a4805e821f097c087413b827e08ca087c3e9032a0eb202ec05d0106160409d802300661d6c2478329027e097c292809f0916043c20d819b082d043e25486c107d60ffc0878472827f092c207846d04ae1bc411a412983021664433405d80ba008c247405d804611ac061805d04da020c2ab870d007e134c15d87b5206a4b8407381290b160abc04c81c1050205ca094c05d08d6020c01f855709a60aec3da903501ce008c970826d246253fc326813b0186090408884ff01fa00c4022809705de0632088c68701d703ec0d14083804602aa02ec0230f4611ac01984a1065202f4041941f08360f1425383ea8067008c014c00b0a15008e333802302ba223c45082210f4211f434084670052096c265402983f6119c25080c3047a08b4a97832506f5008e017803300ba128405e8329004600a4a0f8082817b103cb2b822e81070a9cb2b82108047008c019805d01061284194835b105a23243b784f3015f0e241b04083894200bc10680830be6187408884f5099e1284b2a408381861ddc19483330a2654bc114822b01fe0c6c10281e90f3a0d6c328882d006223243fa86af049254f427482ba80bb00bc11f4033805e08fc0118085043e0884017848106b620ac8ee80330836105ca7582a68067120410f9657078a10bc23a850f042100a620d86b90789008e3b4802f033e008c110834f044e0ca423181290be61db446987c50975008e3b4802f033e18c401482f5044e118c0119083029a08dc11d913d22fa0eac894883901fa0aac2e980c50065008e00980230232561c85290cf027e03bc80240338a52059a014c88f11421a141e083550ed200bc3b18667015e00a411382af0106054405e80c313f100a638f802f0c62067c17d9173044e45b4841802922c642dc89e805d006502be0178769033e18c41e088a1111e1a143408651113619340188013004603bc08c814501d60bec057956f037a0cea0a2c72b015903ae0758157028a0dfc1ca414581de03ac0d08145215642b40bc903883433f5c811902d02f3086c205836682cb09040d14127853201b612d839a80d3019c174406586b20c1c167833880bf0d64181826f060e0ce41a5835d0a0e13c436082bc80730c94196812c80674b2c0e89380800f0bf40b840018002171c2e584c2800315ac1608033000e00042b485650b8e173429781c700be07c494791b7232e452c8d18039042e01b43f9970b0cc608c48dc405f858200cc2b485cd03ce48ec020c165232d00e60bc9442806703ec2e380010ad2172c019800b0f624562019c5cd007248ec0008032807300042e385cd0b9614bc4234033824e0a6c7fd4017860a0b24093918c8003075402f8039006607940f7856b0aca159c2e685cb038e443c00085330a9e049c7f58ff51fc640b4020847b06fa20dc3318065034201a481582b9002e4b5481841d58b8e172c26181d5007207bc2b585670a9e071c7f682d32065075601c85cd024d017e01c85cd024e00e402f803307ba07bc2b585650ace153c0e38fd91fb60b4c7ee40398b96171c02f80330986071c1ee856b0ad215942a7919d2212422410b800b01f2228c82d8483080a00e2019c00b0b8e00cc2e587b0806717342b285690ad6017c0ea838703de071c154918d20264424019848d0fe603cc331943921110e1e0f2914303de0b247f841d58b9a049c0f7856b0aca159c2a781c703aa3f9c80d901905a701041c341d58b9a0a6a02fc56b058207bc2b483cb000e07942b285670b9a153c0e3805f05a607548108387891a11ec3fc925100020df20eac12700bf0e1c8c8900d228a123410b87f30cc6017c8c9872b210e1d7c2c683b7232a41240ea4387870e40341649188870f049c14d9014846341f4118936885a7049c81140018b9617342e383870002159400582d3080a0b042b587b108ca10148db85f90906137ca389466870f0b042b385c70b960e1c005819f00161ec48dd43878b9a10142e3846485a7171c0b842c18b8e05c422185690aca0e1c2e683970b960eb4134811085570254ae1428d834649b4146428f85820a3c155901285834074169918c851b0f34160828d20310f3681382c923490aa681891ab055246721e5c0072d4e010480643c7846a103c12b82d503ee45521e1c34904de0c741b2834c81bb477446a80a101b90f0641488a0877f0aa480443bd882607dc1d643bb89ba05c21dac07d046609661b1825906750ece0538466847b08f423343b18dfa06ac9cb820901da13ec34986990ae21cea190c36b0cd6101a0d2c02f064104ee0d2813a807f0bb401f42df8caa1e8ca88427b83f60484216413384f604ca109c54120a254220b2d0250552468a09dc4a305be1e8c1098461027605948274111875a0444220427d83c61b8c10c424384fa1b3c1214305a026) (ReplayFast.packedGroup 6 0x13f421e404f81f605b42868113020a0ca4005804f032a13f4029843c809f0414194804f01d6021a027c00b04b610f40b68113030a0044082832901f6031402780df0dc60bd431985d1074900ae05d84f9018a05d40b482f1022a022c015411381f605b4286818d020a0ca4005817b032a044c12d843c822705b4082804f022610ec16784168227013c0828329022605da0cac36b08ea0dda027c0bb09f2031407d816d0a1a0614082832902d20394027808f08ea13120bdc5f302f506362f981850c3a05ee0828329010e13d43b888d30f8a05ec1c283d682f70ca40bd8770830b041419480fb02e247540b640fb81f60a1a0c0c78b0c660e942f9877109e6104a0bcc4f3083505b608281f503c605b42144121824210d20bbc1d307a503ee082832901f505760828349067a0cec2a2831c824b03bc06441058016072c0fd82c3020a057413d862e820b002c09681cb058604940fd836508ce02242568105099505ce3898754824b002c1bd80390586072c096812523aa0572092c00b0586072c0fd817300160dec01c81cb03f604b4092835f03050496005837b025a00e416181fb02ee049419c846b04ca132a0bbc2ef00160d940c183b282e70d94233402b83f20614015416d8652044a0b2c6812c5e1d320aac28705aa0eb20a9c48706860d0419f846d25760f5a0a8c0ed0525047e17f822a805706b4015411184c6014207cc5df00021782020c28f008103c613a815481d721bc0758435000a10a2075c8d30f8a231c8ee953f03ea4dd41e4408787b2044c21c40118046004433380f9010e057410f80eb06c60ddc089836a81d7008c07c80870022199c0ae821f01f611842318443022203ac08980f1075903ae23084630886106c07583d882270a2423a4111882e03ac21c40fb806a0a1c15095bd043103e6011800b08c20044231844301f2027427a80fb0c0621bc46388cf11aa214c02e81f7225e08d412d828681f706bc1b4846f06ca0daa07cc373025a096c233409d84ae0d9c12d83ac810f118c11384610016008c008846301f2021c1b0836b06e606bc10f82cf07360bb40c1408788c611840058011004603e422180870d12027407d841b07b20864075c1f701d503ee0058327013a121c132835b105620b48ee88c9014221bc0689397060502761db840c810f118c230800b0022008c04380f90886027407d869327d24fe41d8810584ca0ce207dc00b0886118c2308023010e004407c809d064e140a04ec327013a17cc3018693088e073c31986e2813b0c9c04e81cf08460f642798771058e231c1c982ed2b95027604e80050209027627a83b7013a0a9a07cc44306c60a1c1d6812d01e30ef4075c4f50c0602761fb83fc810f1184008800b08c61a3434890bb044e174404e8087017b0edc209409d86060ce407585750695021e008800b010e09941b08373058e0e6a043c46308c242ec348868706a609e417695ab2496044c2db8687002203c404e8253023e538a008c0230021005e19c826f06760d741a683290c8e0afa008c46108c603e40438229100e03ec05e923b00221a440d1401181f2021c11480f3017a005c2308463088605440a986870b2e15ac16e85dd037e070400895cf05da04420a9c46108c603ec05e923b043905460058339067606f48378152810f03ec07980f908c602f40ce801708c21a0c346868f004605cc0b29233100e0d4c0a8808706760c7419e816d069105460a880eb202505ce2308463002e02f491d80fb0d1a1a3c0118443043a054e181826f069a0fdc0a94165abf60b2a05ec0fb017903661028067038502f60b2846308c2083c005817308ce08cc25081ff0532090405e80d922620bb421e417382ca118c230808702e6097c12083bd1fe105ce0b284610886097c14383c904be0eb41fb8239034d05962308017060609bc1fb820f069a110c0118153863a191c0d3834882a3087491d81da829b121424383c8822309e4346859709de03fca7884e70ff9005e01180f9002e1a0c19b822b063611841148463100e03fc18988230b360442087c4e50701005e07d80170ba2043c230846302c9049e0fa82870c8e08ca00bc00b00461eac087846108c6090407d80168227459c1df9158821f002c231923b022603ec09381f90ba20f7408741278226049c17784632476083c231923b01e6002c156843c824f03ec231923b024e530c0bf868d018608a2093c11308c648ec005846105ea054c041814d04da049a0a6c46324760e8c15b83c1075d049e07983ae824304841e4411381f603cc231923b0d2207e4005825102260a7c09382ef028b0e9c21e412788c6009a089c1f90016044c3d588a105f1044e12881f90cce1e8c17781cd02ba0144194835b076e20ac46a805c821f09441568082820b10240fb81ce81d70c1c0fb830281b3095c0fb840e81070534233405d868e1022027c46107420ca400580c502ea032c10c81e3022a1434a8c86330c8e10f405d8081027a506412840238046003c2318033876e0b4421f400f809e0174007803301061e8c13086970d36194416d40d3a1ee01f612d8368801f013c011807d001e02aa03ec023015600cc027805d04c201f43d185d1020a1a6429b84210b3101f603e80af822617ac0bb4033809e020c1788333006601f41ab935d02ed01f602e80af00fa08ca057c05d00fa)))) (q (q (ReplayFast.packedGroup 6 0x18601a92bb0036007431986810bd219fc027865306a6004403d874d015a15b40388031050201a2027c035001200443898067098215c43548025814a0cec04e8348803b006c01a8011003a1d0c3a08698803b00741288353049e0c6c01a801b00220ba4012804f0d321d1c44d80ed0ade0492027c3530e92226c030402584a20394127831b006a4e4409a810d004a1d243568060804b0c6c01a80110d321d1c05686ad009e01c200ec25101ca0d4c127831f06220c6c902803500161c4416293e90732007497086ec803b00d400885b7003a049200dc03500361c44329829c803700d41a9804300c2009400d8713053901862e1867f0201006e01a835300860044012824f0036013ea5a80ec80871c1cafe40258c6600d495d81050be6002404c805b00d6087c2b887c906920c742d18302803701ec1a980090022093c128824507be02b2004c0350ba2002402782ef00360c6410581ab004a01ec0f982c50ae2054200dc0430046041401a8005009e0bbc00485f30ba2006c38881b300c202042a688c725421abc3a94061806a013c177801b0e2206cc172811b0086008c082800502a600242f9861d061201841ec82b307a5006e0218023020a00d4002804f05de00242f980910c3a026405f80a70042520400d40918086008c0828329006a00140a980090be60d6c415882d1192133c27980810772103a040c36b04b611b2030c329048d013e0218011001e013a021c0110086011600780528087123c01a8025006a00bc0284009806a1744008957f074a1e8c319810500860f240fa931d11b2232400480cf0701002601a80112afe1e8c0298009008607d41e4802504661c4c177809f050e0d8c0fe80cc808700d4008957f0f46014c0048043004b1c4c1778025035658ec13f852d0101010e01a80112afe1e8c2e883a50086014c177846d264201840224043806a0044abf87a30ba20e94319809c801300d4008957f0ba20e9431987a3006e001408281530012027431983eb0a121e2c46c88c902f2133a004c035002255fc3d185d1074a18cc01b80090086024404ec0050a32000a048c0350f46014c1778279023651ec236809f0089010e01a80112afe1e8c2e883a50c6600dc0029515027d00de1e481f503260fa2004c009023600dc1e4812307d100de01a80112afe1e8c02982ef020a17441d2863302a60014194902f0f16236446480430d5e1ce43b7851d05ce00dc27a9321012a018404e80c52785010e01a8153002255fc3d180050ba20e94319902f0f16237c3f7805305de041401b875301221c1c02180a700c2034c0224043a8f609dcaea4009806a0044abf87a300a60bbc08285d1074a18cc005804301720d4c32786530356169c0f981f90aee21f4180827f2c161b9c247815300121e1c46c88df000623243f780d101d203040af842b01c502e60218035002255fc3d18087816601f6028800380060012030c01101860cdc0ab8291023d0176061822a808b096c1b54043806a0044abf87a300a60bbc2e883a5006e02548638273219100de9ed8322806b08fc0088035001e001201ac785020a0ca41a2801100060d6c068882b23ba02841e29657083500861e982c70835006e15a84ce800b00d400281bb03c60414194848700a60d6c41591dd014203440ec801b063a09940d7401b80a600d400281bb06a6078c1448105065206ac00482eb040e5592004c379058e1022002c1e309aa0412001c10506520014001821908da191c13e4003800a0414029800302e200ec13184dd0806029a001c289020a0ca4a8c8009000a041419480530c66000c00d8779074a17cc01082ed02ea032c08a803706ca103c279877101720ed201bc235054e520437a402180160ecc1b2807c8037002c2e883c30036097c1d9401b8b9e174419982ed0196062c8768243008610ca001c633004213d400182352902096c26783690be6030c07f8229074a1a5c07e83750e7e006c0064003804213d4319828902920ca4243800b09d6190c31e83f706ca117405382ed081e00dc1d285f30ee2231c46791dd11aa088c40988530142056c06b947d225e1a84081800306e100de2e790bb078d008612b8365088d00261448005020a0ca4243800b0f560d6ca8c882b105a18cc24e88d511921a5c2f984cf09e60172002c1050652121c029800b06a60764043828903060d6ca8c816b105618cc0d581b72bea018410480050f560bec09e81750042001a002c353090e0ca41ad882b2bea20b446488d502d606ac144951903b200140b880db04ce0ea2002c32903060bb4188816b036e06e40d595190c66076400280c50dda002407e937b0e8e1cc2002c32903060bb429582c708460b1c00283608013082418880c50dda002407e80450232042401b40dfac76575416b9516810f014c0828329010e18cc13e408783b20dac9cb82650691014e027843503ea0f24029955b07d1014e02780bd009e07d407d80530c6e05c400881270c6614341e48435029a04148a79375073a1fa43f785cf0e62232446f83a50f1217cc3738087075a13d443787710ed60d8c19686af01860e2c10083810ea60a8c14a956b10e1021e21a83c926ea1fbc46f87e91192453c1ce85cf0022187410f818080a7013c09083c92a2a07d2027c113020a0ca407d816d0a1a014c027815c80a7002c132825f032a) (q (ReplayFast.packedGroup 6 0x6c2ea800300161eb40178032802b0b8413f8300801f000c0078007001e002600180090075004e001803a801300240018353003e13f491c9204801f0054004800105de008c19b80c301b208ac007801f0025003e01180c3066e002400a800105de036411591c50b7e1754001800b006a1eb432e8037001e08ca01bc105000600dc0b8403f820a000c0b88051006f098c05340358006002c0d2870d2cd60b9431180b308ca03f2011c0230063000c1dd4023801200543fd85bf0baa000c00583530416042c05887ad01e60adc3ee8040802b000c0b8801500461372012c00b0061008e00a80090006002c01181a5004a00c61b9832106c50096001800b0012008c0d2806d000609a40b8402380120d4c00a80030016008c000802d004a131c23c864b020100960018171020a17ec2618025206209a40018171020a0f241c0839d03ea10c41a88511028606a2016c105043e06bc1b1816b06d50096001817105d6136c8bd811b0cda17ec2904023802a006e0018006802b002400180c3114600541a9801f09fa481400992a4802b000c0058009015606940b881110105002600d80ab0036000c261801500a605c426e83370186228c02c816f04560024308936d10c10026001800b0012479c0f5800f0105006e029802f002a000c01d85d5000605c401682d104c6092a00ac053003e006c00b85650029005e029802f026e1264001800b0046120c06280250e9640fc003821b002d0096001903d000e086c2ea82d1080d008e86e874b2195007e001800b09fa0564337845523cd006e00184c300a6007c00d8001000d007e00184c300a6126409b90d3000e00040f58015218243741c782170995007624c801b86ae007a00bc36b05de0bc41cd805306c61b7c19a40158006002c263864b030d004e00192392bf10046001800b098e000c00595892b46192c2f581870dfa014a007d18104724502004c003001616cc95e40038022003c00d8105039a0024194930d0006034400d80dc8013006c02840038006009400888e2800700d40128011002a000c4338633002e041400d8051013a0ca413e4003806e00c400d8009006a1c4c00186810026007401181310f79008e01880350e260094011831b062e080c174812f104e0154836402380ba009200ec3370049004e039912280070024001801b006200d43898011004a005400b812b0026008c03993e1074a573419b80c302de072425b820305c6209c0248093003a0f1a011c031006a1c4c00a80250012004417281c3026204bc02a802301320e9407f830e804700240128003006a00442db83a52b9a05ba009c009004a006c01a8011002a005c3a583a5059a02641cf85bd002500560188003004a006c00480350a760a0438396b3004600dc3fa80150e8e00fa00ac70705021fd400886990e621d2400a804305ca0c340988055039100fe01f8009000657340188035003614ecb598533004a011606c816e807f008c00d80090a765acc01880350e0e000c0128011074a1d2c187800d28e1008e011801b264100de24780090006006c011800b000a0ecc12f80648063004402240178f4613fc0944003802201140128331003600d40088279007e0bb4a8380310006173c00b80d9009e00dc99086cf0e0e0e9402682e4809f00d400d803f05da0044388808705c900de012809900b9005e001808d006a173c018801b007e0094004912329ee006c00584eb001204ec01b800504be005a01bc01b024e00da00ec01b0012014412f83c2800700c4012803505da011c00d803f04f2541c1988025001200d4008809700e601bc03a80d92172000c00e4031804a00d41768047001200c404b930900e64c12018c0352ad6006c01282ed04f2541c01f83310b9e05cc00d801100fa0234012801b01ce03a4051822b2172551c4384025803600241da4013812e004c03e401d80220fa4143815506de456a00dc0350022006c0a3801d004a06440294025806a00942e780bd006a004400d8147020a054c194800306b6034441591dd01420082012c0350022006c0a3810500a60e94319846b043e043c012809d04f9009608283c903ea4c7446c88c9019d007601a80110036051c029848f08d600d4008801b028e054c082821f06b620ac8ee800900060344050834904ca0daa00dc0350036004400480af00a5006e01a92bb020a007419481530be6006c9e9803525760414279846b06c1006e01a92bb020a00741948153004a006c0db81b906a617cc8f884cf254221bc27986af084602d402d82810a46139a00ec025006a4aec08283530be600240fa846b06c6104c27983c9041a0cbc00e877104f25a52012c03505da4aec08285f308d6087c0048035001600740a9835b105a232426780c109e60994183401d86760d8c1c084130b721b040cc401b806a006c00e8031257618cc33f86810bd2013c02b819727b200d4176800900221efc05695cd261201240124057806200d495d801b003a18cc34085e90cfe013c17683530022002c0b2828105d204bc02b80c9012606240314057806a0bb4004800b24c250fc827805708d64fe2018c0352576006c00e86330d0217a433f804f0ca60bb41a980110a2a018402f8031023a0a04174804d0d4a026c20c94b2809b0a0c291830100ee013403f405f801200d4008800b09fe06d42b881d700bd) (ReplayFast.packedGroup 5 0x5c410f93130eb60f240a488c707d2161c20940078006001c00a800d00620004005802b069e087c00682870792003c018800302e2042c177831903ea0c541a8845701a2037a00ac0c509f200c405d800d07920a1c2878363000605c4005839d04ce0cec008814b0bce034407291db02d207d41c08431118e47749429345086a06941f44011801a000c2618363000205c4133833b001e00c48e0917720ba085489581dd0ae20042007c00d000605c400584b50259002600580030c5a00340008171025a0f241d687ad03ea087c27a8009238100360018171001609a41b9836b043e00349208194801b000c0b88269001a002c0d28024801b000c0b88053000e137413481ab0059002633884aa80030004004800d03ca000c00584b9001e014c004800d03ce07942ea802f1186126409b80152189000600780090b2e0034000811d000605c400580530032006c26e81ad06ae005c3168629017608240a0401b801200340f0800f03ca0ccc099801900a6000400181710986434c00e84dc803300242cb800f00a602140e28079066200340f081e50002000c00580c302de12dc185808f062e006405f85d6802b0b247f0400f801e003400481ab000605c420184dc801f003400481ab000605c426e800d001206c40d5859703c20794001800b066e030c0b784b7061608a418b86ed0c46003c97084e705c61c5c01e400f8006002c0d2803e801b00242cb8003002600342ec8455000d003600980090b2e000c00582710036001c19b80c3001a05640a782f70f2d003600a80130006003c003838b07ca003419b82011f0e002402982d90509006e00182710026003c004800b0f5a00bc96f8007003603dc09c83908037000c0b883e904d60d7200ac0030036005401d401b801e00242cb80030bb2107c00340158006001c070808500a5003e001800f002600541768053010a001a00ac013001e000c0048597020e4af4a4b8006801f000c00d803b001e00242cb8003281613f2007c2f30012080417d85970b92047419b82b08013003c0048022801f003c0f78033006a005401781370046000c2df800b01de03d400f83370cbe051201ac033001e07b40f78001004601140294033801e025400080030016175c2c880350f4e014c019808301de0ab201ac0010006003c04a85d70b2214e401b4023801e000c01180350036000404a85d70a7216440298037804e000c2618860806b008c018801b0067003c001800103de02542eb80f901a9008e011800300660d4c1dd4033801e006c0f780230002010c01880ef051500563868355005e005417240238046003c00d81ef00a600bc24c832a8047))) (q (ReplayFast.packedGroup 4 0x60068001005e00a2006c009001a00841e4400d801a0004017800f0dbe0b1c21f400f800200bc247400d800200bc00483810cd60e32000c0010006002c0d280aa80030024001800b00020bd425c4001805e04dc24c8009000e000400181710016003400782f3219219c486686590839003e003800d040200bc1ab824d290a0d5c003820100120004001800b066e030c1c5845509fa056412a91e7054a084c902829503be03cc0b3400d800605c4005818f000605c400584df0eb600241e48233086a0e0401c80f08013000c004803b001a001c000817f291203d4009400d8022003c004800706620004001800b018600340bf82eb2a5e08941f085f3022e04f42b7808b112e20e41f880010519004e00880070662000c0058229096e13241f04011801a001c008840300a5004600380c7001a47bcaff800f00020044009816305e200bc023808b026e0582009c0070002000c0b884c300b2126409b802721b2117c33d90d68023100c003400f800e080c05b91ef001b004c004c007010a02240294007801a002c096800f00620034000800302e2002c143821f000e18b400483ad06ae4c4c27a844907ee233c429912f082a0db4054801504ba00bc289812109860e74008879921ba46dc0a5849716dd00560068007075a13d414383f70006) (q (ReplayFast.packedGroup 1 0x7d41c08337001a08041a9954b247e13f436e81b9118e188c025400d80020144002c001001200fc000810500120084000810506520014029817d000d) (ReplayFast.packedGroup 0 0x2000c02981050012001c00580050792)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40702 : (runProg 6 (evenMask 217) (s40702,get4 s40702 0) p40702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h44 h64 h72 h76 h78 h80 h88 h103 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s40702 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R Z6834 u28 28),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),(R Z4571 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),Z5440,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2753,Z5757,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z130 65),Z3771,(R Z7106 u64 64),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),(R Z5193 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z5517,Z2156,Z2156⟩,⟨Z2868,(R Z5836 u103 103),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4228 u79 79) u106 106),Z7522,(R u1 Z408 1)⟩,⟨(R u29 Z1471 29),(R (R Z5270 u79 79) u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2384 45),(R Z5599 u96 96),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3024,Z6096,Z3024,Z3024⟩⟩,⟨⟨Z921,Z4410,(R (R Z7729 u28 28) u64 64),Z921⟩,⟨Z1751,(R Z5358 u112 112),Z1751,Z1751⟩,⟨(R u49 Z2578 49),Z5678,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3208,(R Z6520 u28 28),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3578,Z6858,(R u65 Z27 65)⟩,⟨Z1138,(R (R Z4624 u103 103) u106 106),Z1138,Z1138⟩,⟨Z1967,(R (R Z5459 u96 96) u112 112),Z1967,Z1967⟩,⟨Z2778,Z5776,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z226 65),Z3822,Z7213,(R u65 Z226 65)⟩,⟨Z1345,(R (R Z5214 u79 79) u103 103),Z1345,Z1345⟩,⟨(R Z2240 u108 108),(R Z5539 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u49 Z2907 49),(R Z5853 u112 112),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z518 12),Z4258,Z7544,(R u12 Z518 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5290 u79 79) u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2494 49),Z5621,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3045,Z6184,Z3045,Z3045⟩⟩,⟨⟨Z957,(R Z4471 u96 96),Z7770,Z957⟩,⟨Z1811,Z5380,Z1811,Z1811⟩,⟨(R u113 Z2616 113),Z5696,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3292,Z6588,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,Z6946,(R u1 Z45 1)⟩,⟨Z1167,(R Z4660 u106 106),Z1167,Z1167⟩,⟨Z2001,Z5479,Z2001,Z2001⟩,⟨Z2803,(R Z5798 u106 106),Z2803,Z2803⟩⟩,⟨⟨(R u72 Z286 72),Z3861,(R Z7319 u64 64),(R u72 Z286 72)⟩,⟨(R Z1381 u28 28),(R Z5234 u79 79),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u44 Z2259 44),Z5558,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2965,Z5872,Z2965,Z2965⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4300,(R (R Z7587 u28 28) u64 64),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1555 29),(R (R Z5306 u79 79) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),(R Z5638 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3085,Z6264,Z3085,Z3085⟩⟩,⟨⟨Z985,(R Z4514 u96 96),(R Z7836 u64 64),Z985⟩,⟨Z1828,(R Z5400 u106 106),Z1828,Z1828⟩,⟨Z2664,(R (R Z5720 u96 96) u112 112),Z2664,Z2664⟩,⟨Z3328,Z6680,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,(R Z7035 u64 64),(R u1 Z92 1)⟩,⟨(R u24 Z1208 24),Z4692,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u72 Z2072 72),Z5496,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2837 u103 103),(R (R Z5817 u103 103) u106 106),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z325 u8 8),Z3886,Z7491,(R Z325 u8 8)⟩,⟨Z1408,(R (R Z5251 u79 79) u106 106),Z1408,Z1408⟩,⟨(R u109 Z2322 109),(R Z5577 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z2996 u106 106),Z6016,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4358,(R Z7701 u28 28),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5326,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z5658 u96 96) u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6400 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1019,(R Z4542 u96 96),Z1019,Z1019⟩,⟨Z1854,Z5421,Z1854,Z1854⟩,⟨Z2680,(R (R Z5736 u96 96) u106 106),Z2680,Z2680⟩,⟨Z3390,(R Z6768 u28 28),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3525,(R (R Z6838 u28 28) u64 64),(R u1 Z8 1)⟩,⟨(R u93 Z1083 93),(R Z4592 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,Z5445,Z1937,Z1937⟩,⟨Z2763,(R Z5762 u103 103),Z2763,Z2763⟩⟩,⟨⟨(R Z164 u8 8),Z3794,(R Z7136 u64 64),(R Z164 u8 8)⟩,⟨Z1316,(R Z5199 u79 79),Z1316,Z1316⟩,⟨(R u44 Z2198 44),Z5523,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2874,(R Z5841 u106 106),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4236 u79 79) u112 112),(R Z7530 u64 64),(R u65 Z441 65)⟩,⟨(R u29 Z1477 29),(R (R Z5277 u79 79) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),(R Z5604 u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3030,Z6120,Z3030,Z3030⟩⟩,⟨⟨Z925,Z4421,Z7733,Z925⟩,⟨(R Z1762 u106 106),(R Z5363 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2588 49),(R (R Z5682 u103 103) u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3234 u64 64),Z6535,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z6873 u64 64),(R u65 Z32 65)⟩,⟨(R Z1144 u88 88),(R (R Z4632 u103 103) u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1972,(R Z5465 u103 103),Z1972,Z1972⟩,⟨Z2782,(R Z5781 u112 112),Z2782,Z2782⟩⟩,⟨⟨Z247,Z3829,(R (R Z7247 u28 28) u64 64),Z247⟩,⟨Z1350,(R Z5218 u79 79),Z1350,Z1350⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z5544 u106 106),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u113 Z2933 113),Z5857,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z528,Z4273,Z7555,Z528⟩,⟨(R u29 Z1504 29),(R (R Z5294 u79 79) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2498 49),(R Z5626 u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3049,Z6204,Z3049,Z3049⟩⟩,⟨⟨Z962,(R Z4486 u106 106),Z7789,Z962⟩,⟨Z1815,Z5386,Z1815,Z1815⟩,⟨Z2645,(R Z5701 u112 112),Z2645,Z2645⟩,⟨(R Z3312 u96 96),Z6608,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,Z6951,(R u65 Z65 65)⟩,⟨Z1192,(R Z4666 u106 106),Z1192,Z1192⟩,⟨Z2033,(R (R Z5483 u103 103) u112 112),Z2033,Z2033⟩,⟨Z2809,(R Z5802 u112 112),Z2809,Z2809⟩⟩,⟨⟨(R u78 Z290 78),Z3874,(R Z7347 u28 28),(R u78 Z290 78)⟩,⟨Z1388,(R (R Z5239 u79 79) u103 103),Z1388,Z1388⟩,⟨(R u45 Z2297 45),(R Z5562 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2970,Z5956,Z2970,Z2970⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4318,Z7606,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),(R Z5310 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2519 113),(R Z5643 u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3093,Z6288,Z3093,Z3093⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4526 u96 96) u106 106),(R Z7848 u64 64),(R u24 Z990 24)⟩,⟨(R u44 Z1832 44),Z5404,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2668,(R Z5724 u96 96),Z2668,Z2668⟩,⟨Z3351,(R Z6688 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,Z7064,(R u1 Z102 1)⟩,⟨(R u24 Z1216 24),(R Z4698 u112 112),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u45 Z2084 45),(R Z5501 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2841,(R (R Z5821 u103 103) u106 106),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z380 72),(R Z4194 u79 79),Z7496,(R u72 Z380 72)⟩,⟨Z1412,(R Z5256 u79 79),Z1412,Z1412⟩,⟨Z2329,Z5581,Z2329,Z2329⟩,⟨Z3000,Z6032,Z3000,Z3000⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4378 u96 96),(R Z7706 u28 28),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5335 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R Z5662 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3158,Z6420,Z3158,Z3158⟩⟩,⟨⟨Z1029,(R Z4552 u96 96),Z1029,Z1029⟩,⟨Z1863,(R Z5426 u112 112),Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R Z5741 u96 96),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3462,Z6798,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,Z6843,(R u65 Z19 65)⟩,⟨Z1101,(R Z4602 u112 112),Z1101,Z1101⟩,⟨Z1945,(R Z5449 u112 112),Z1945,Z1945⟩,⟨Z2770,(R Z5768 u106 106),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z179 72),Z3803,(R Z7171 u64 64),(R u72 Z179 72)⟩,⟨(R Z1331 u28 28),(R (R Z5203 u79 79) u112 112),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨Z2230,(R Z5527 u112 112),Z2230,Z2230⟩,⟨Z2883,(R (R Z5845 u106 106) u112 112),Z2883,Z2883⟩⟩,⟨⟨Z459,(R Z4242 u79 79),Z7535,Z459⟩,⟨(R u93 Z1486 93),(R Z5282 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),(R Z5610 u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3034,Z6140,Z3034,Z3034⟩⟩,⟨⟨Z929,(R Z4444 u106 106),Z7743,Z929⟩,⟨Z1786,(R Z5372 u96 96),Z1786,Z1786⟩,⟨(R u113 Z2602 113),(R Z5687 u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3245,Z6552,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R Z6877 u64 64),(R u1 Z37 1)⟩,⟨Z1148,(R Z4644 u103 103),Z1148,Z1148⟩,⟨Z1976,Z5470,Z1976,Z1976⟩,⟨Z2786,Z5788,Z2786,Z2786⟩⟩,⟨⟨(R Z270 u8 8),Z3848,(R Z7286 u64 64),(R Z270 u8 8)⟩,⟨Z1356,(R (R Z5224 u79 79) u96 96),Z1356,Z1356⟩,⟨(R u44 Z2250 44),Z5548,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2947,(R Z5863 u112 112),Z2947,Z2947⟩⟩,⟨⟨Z558,Z4280,(R Z7578 u28 28),Z558⟩,⟨(R u93 Z1531 93),(R (R Z5298 u79 79) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R Z5630 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3054,Z6224,Z3054,Z3054⟩⟩,⟨⟨Z970,(R Z4494 u112 112),Z7804,Z970⟩,⟨(R u44 Z1820 44),(R (R Z5392 u103 103) u112 112),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2652,Z5707,Z2652,Z2652⟩,⟨(R (R Z3316 u96 96) u112 112),Z6624,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,Z6957,(R u65 Z69 65)⟩,⟨(R Z1197 u88 88),(R Z4672 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2041,(R Z5488 u106 106),Z2041,Z2041⟩,⟨Z2818,(R Z5809 u112 112),Z2818,Z2818⟩⟩,⟨⟨Z300,Z3878,(R Z7351 u28 28),Z300⟩,⟨Z1396,(R Z5243 u79 79),Z1396,Z1396⟩,⟨(R u45 Z2312 45),(R Z5568 u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2979,Z5976,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4331,(R Z7629 u64 64),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1569 29),Z5314,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),Z5647,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3101 u108 108),Z6364,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u24 Z996 24),(R Z4532 u96 96),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u44 Z1836 44),(R Z5410 u112 112),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2672,(R (R Z5728 u96 96) u103 103),Z2672,Z2672⟩,⟨Z3366,Z6704,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,Z7086,(R u65 Z116 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z4704 u112 112),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u109 Z2128 109),Z5507,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u24 Z2847 24),(R Z5825 u103 103),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4212 u79 79) u96 96),(R Z7500 u64 64),(R u72 Z386 72)⟩,⟨Z1454,(R (R (R Z5261 u79 79) u96 96) u106 106),Z1454,Z1454⟩,⟨(R u45 Z2334 45),Z5588,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3009,(R Z6060 u28 28),Z3009,Z3009⟩⟩,⟨⟨Z883,(R Z4396 u106 106),(R (R Z7711 u28 28) u64 64),Z883⟩,⟨Z1729,Z5343,Z1729,Z1729⟩,⟨(R u113 Z2555 113),Z5668,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3182 u64 64),Z6440,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z1036 u88 88),(R Z4560 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1868 u108 108),(R Z5432 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2731,(R (R Z5746 u96 96) u112 112),Z2731,Z2731⟩,⟨Z3467,Z6808,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,Z6851,(R u65 Z23 65)⟩,⟨(R u24 Z1109 24),Z4612,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1956,(R Z5455 u96 96),Z1956,Z1956⟩,⟨Z2774,(R Z5772 u106 106),Z2774,Z2774⟩⟩,⟨⟨Z194,Z3813,Z7206,Z194⟩,⟨Z1341,(R Z5209 u79 79),Z1341,Z1341⟩,⟨(R Z2236 u108 108),(R Z5533 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2891 u88 88),(R Z5849 u106 106),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4248 u79 79),Z7540,(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1492 93),(R (R Z5286 u79 79) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),Z5616,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3041,Z6160,Z3041,Z3041⟩⟩,⟨⟨Z933,Z4456,(R Z7758 u64 64),Z933⟩,⟨Z1791,Z5376,Z1791,Z1791⟩,⟨(R u113 Z2612 113),(R Z5691 u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3260,(R Z6568 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z6914,(R u1 Z41 1)⟩,⟨(R u24 Z1155 24),(R (R Z4654 u106 106) u112 112),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1986,(R Z5474 u106 106),Z1986,Z1986⟩,⟨Z2796,(R Z5793 u103 103),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z277 72),Z3854,Z7311,(R u72 Z277 72)⟩,⟨Z1360,(R Z5229 u79 79),Z1360,Z1360⟩,⟨(R u44 Z2254 44),(R Z5554 u112 112),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2958,(R Z5867 u112 112),Z2958,Z2958⟩⟩,⟨⟨(R Z562 u76 76),Z4292,(R Z7583 u28 28),(R Z562 u76 76)⟩,⟨(R u93 Z1535 93),(R Z5302 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),(R Z5634 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3079,Z6244,Z3079,Z3079⟩⟩,⟨⟨Z980,Z4501,(R Z7814 u64 64),Z980⟩,⟨Z1824,(R Z5396 u103 103),Z1824,Z1824⟩,⟨Z2660,(R Z5715 u96 96),Z2660,Z2660⟩,⟨Z3320,Z6664,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3682,(R (R Z6991 u28 28) u64 64),Z88⟩,⟨(R u24 Z1202 24),Z4680,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2055 u8 8),(R Z5492 u106 106),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2831,Z5813,Z2831,Z2831⟩⟩,⟨⟨Z320,Z3882,(R Z7387 u64 64),Z320⟩,⟨Z1403,(R (R Z5247 u79 79) u96 96),Z1403,Z1403⟩,⟨(R u109 Z2316 109),(R Z5572 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2990,Z5996,Z2990,Z2990⟩⟩,⟨⟨(R Z746 u16 16),(R Z4350 u112 112),(R (R Z7696 u28 28) u64 64),(R Z746 u16 16)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5320 u106 106),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2527 49),(R Z5653 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3105,Z6384,Z3105,Z3105⟩⟩,⟨⟨Z1005,(R Z4537 u96 96),Z1005,Z1005⟩,⟨Z1847,Z5414,Z1847,Z1847⟩,⟨Z2676,(R (R Z5732 u96 96) u106 106),Z2676,Z2676⟩,⟨Z3382,Z6734,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,Z7091,(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),Z4722,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2149 44),(R Z5513 u103 103),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u24 Z2856 24),(R (R Z5830 u103 103) u112 112),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4223 u79 79) u103 103),(R Z7516 u28 28),(R u80 (R u72 Z394 72) 80)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R Z5265 u79 79) u96 96),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5593 u112 112),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3018,Z6080,Z3018,Z3018⟩⟩,⟨⟨Z906,(R Z4404 u112 112),(R Z7725 u28 28),Z906⟩,⟨Z1735,(R Z5352 u96 96),Z1735,Z1735⟩,⟨Z2574,(R Z5673 u106 106),Z2574,Z2574⟩,⟨Z3199,(R Z6500 u28 28),Z3199,Z3199⟩⟩,⟨⟨(R Z1040 u88 88),Z4565,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z1879 45),(R Z5436 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2748,(R Z5751 u96 96),Z2748,Z2748⟩,⟨Z3495,(R Z6829 u28 28),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R Z6835 u28 28),(R u1 Z4 1)⟩,⟨(R u93 Z1076 93),(R Z4572 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),Z5441,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,Z5758,Z2754,Z2754⟩⟩,⟨⟨Z139,Z3773,(R Z7125 u28 28),Z139⟩,⟨(R u93 Z1299 93),(R Z5194 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2161,Z5519,Z2161,Z2161⟩,⟨Z2869,(R (R Z5838 u106 106) u112 112),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z421 1),(R Z4232 u79 79),Z7523,(R u1 Z421 1)⟩,⟨(R u29 Z1472 29),(R Z5271 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),(R (R Z5600 u96 96) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3026,(R Z6100 u64 64),Z3026,Z3026⟩⟩,⟨⟨Z922,Z4412,(R Z7730 u28 28),Z922⟩,⟨(R Z1759 u106 106),Z5359,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2579 49),Z5679,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3209,(R Z6524 u28 28),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,Z6860,(R u65 Z28 65)⟩,⟨Z1140,(R Z4628 u103 103),Z1140,Z1140⟩,⟨Z1968,(R Z5460 u96 96),Z1968,Z1968⟩,⟨Z2779,Z5777,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R Z7216 u28 28),(R u65 Z232 65)⟩,⟨Z1347,(R (R Z5215 u79 79) u106 106),Z1347,Z1347⟩,⟨Z2241,(R Z5540 u96 96),Z2241,Z2241⟩,⟨(R u113 Z2921 113),(R Z5854 u112 112),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4259,(R Z7545 u64 64),(R u12 Z519 12)⟩,⟨Z1500,(R (R Z5291 u79 79) u103 103),Z1500,Z1500⟩,⟨(R u49 Z2495 49),Z5622,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3046,(R Z6192 u28 28),Z3046,Z3046⟩⟩,⟨⟨Z958,(R Z4472 u96 96),(R Z7775 u64 64),Z958⟩,⟨(R Z1812 u103 103),Z5381,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2617 113),(R Z5698 u112 112),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3295,Z6592,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R Z6948 u28 28),(R u65 Z62 65)⟩,⟨Z1174,(R Z4662 u106 106),Z1174,Z1174⟩,⟨Z2030,Z5480,Z2030,Z2030⟩,⟨Z2804,(R Z5799 u106 106),Z2804,Z2804⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z3866,Z7328,(R u78 (R u72 Z287 72) 78)⟩,⟨(R Z1382 u28 28),(R Z5235 u79 79),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R (R Z5559 u103 103) u106 106),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z2967,Z5874,Z2967,Z2967⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4304,Z7588,(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1556 29),(R Z5307 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2516 113),Z5639,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3087,Z6272,Z3087,Z3087⟩⟩,⟨⟨Z986,(R Z4516 u96 96),Z7844,Z986⟩,⟨(R u44 Z1829 44),(R Z5401 u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2665,(R Z5721 u96 96),Z2665,Z2665⟩,⟨Z3335,Z6681,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3699,Z7039,(R u1 Z99 1)⟩,⟨(R u24 Z1210 24),(R Z4694 u112 112),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u72 Z2075 72),Z5497,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R Z2838 u103 103),(R (R (R Z5818 u103 103) u106 106) u112 112),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u72 Z329 72),(R Z3942 u103 103),Z7492,(R u72 Z329 72)⟩,⟨Z1409,(R Z5252 u79 79),Z1409,Z1409⟩,⟨(R u109 Z2323 109),(R Z5578 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z2997 u106 106),Z6020,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4360,(R Z7702 u28 28),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5330,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R Z5659 u96 96),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6408 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1023,(R Z4543 u96 96),Z1023,Z1023⟩,⟨Z1856,(R Z5423 u103 103),Z1856,Z1856⟩,⟨Z2681,(R (R Z5737 u96 96) u106 106),Z2681,Z2681⟩,⟨Z3425,Z6774,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3540,Z6839,(R u1 Z10 1)⟩,⟨Z1091,(R Z4595 u106 106),Z1091,Z1091⟩,⟨Z1940,(R Z5446 u103 103),Z1940,Z1940⟩,⟨Z2764,(R (R Z5763 u103 103) u112 112),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z173 72),Z3795,(R Z7151 u64 64),(R u72 Z173 72)⟩,⟨Z1327,(R (R Z5200 u79 79) u103 103),Z1327,Z1327⟩,⟨(R u44 Z2199 44),(R Z5524 u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2877,(R Z5842 u106 106),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z446 65),(R Z4238 u79 79),Z7531,(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),(R (R Z5278 u79 79) u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),(R Z5605 u96 96),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3031,(R Z6128 u28 28),Z3031,Z3031⟩⟩,⟨⟨Z926,(R Z4428 u96 96),Z7735,Z926⟩,⟨(R Z1763 u106 106),(R (R Z5365 u96 96) u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2589 49),(R Z5684 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R Z3235 u64 64),Z6536,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,Z6874,(R u65 Z34 65)⟩,⟨(R Z1145 u88 88),(R Z4636 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1973,(R Z5466 u106 106),Z1973,Z1973⟩,⟨Z2783,(R Z5782 u112 112),Z2783,Z2783⟩⟩,⟨⟨Z266,Z3830,Z7269,Z266⟩,⟨Z1353,(R Z5219 u79 79),Z1353,Z1353⟩,⟨(R u44 Z2247 44),Z5545,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u113 Z2934 113),Z5858,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,Z4274,(R Z7556 u64 64),Z531⟩,⟨(R u29 Z1505 29),(R (R Z5295 u79 79) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2503 49),(R (R Z5627 u103 103) u112 112),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3050,Z6212,Z3050,Z3050⟩⟩,⟨⟨Z967,(R Z4488 u106 106),(R Z7790 u64 64),Z967⟩,⟨(R Z1817 u103 103),Z5387,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2649,Z5703,Z2649,Z2649⟩,⟨(R (R Z3313 u96 96) u112 112),Z6612,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,Z6953,(R u65 Z66 65)⟩,⟨Z1193,(R Z4667 u106 106),Z1193,Z1193⟩,⟨Z2035,(R Z5484 u103 103),Z2035,Z2035⟩,⟨Z2810,Z5803,Z2810,Z2810⟩⟩,⟨⟨(R u78 Z291 78),Z3875,(R Z7348 u28 28),(R u78 Z291 78)⟩,⟨Z1391,(R (R Z5240 u79 79) u106 106),Z1391,Z1391⟩,⟨(R u45 Z2299 45),(R Z5563 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2972,Z5960,Z2972,Z2972⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4322,(R Z7611 u64 64),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1566 29),(R Z5311 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2520 113),(R Z5644 u112 112),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3096,(R Z6292 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z992,(R (R Z4527 u96 96) u106 106),Z992,Z992⟩,⟨(R u44 Z1833 44),Z5405,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2669,(R (R (R Z5725 u96 96) u103 103) u106 106),Z2669,Z2669⟩,⟨Z3352,Z6692,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3738,Z7082,(R u1 Z103 1)⟩,⟨(R u24 Z1219 24),(R Z4699 u112 112),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2107,(R Z5502 u112 112),Z2107,Z2107⟩,⟨Z2843,(R (R Z5822 u103 103) u106 106),Z2843,Z2843⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4198 u79 79),Z7497,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1441,(R Z5257 u79 79),Z1441,Z1441⟩,⟨(R u45 Z2330 45),Z5583,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3004,Z6036,Z3004,Z3004⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4382,(R Z7707 u28 28),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5336,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z5665 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3179 u64 64),Z6428,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1030,Z4554,Z1030,Z1030⟩,⟨(R Z1865 u108 108),Z5427,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2714 113),(R (R Z5743 u96 96) u112 112),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3463,Z6801,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3555,(R Z6847 u64 64),(R u65 Z20 65)⟩,⟨(R u24 Z1106 24),(R Z4603 u112 112),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1946,Z5451,Z1946,Z1946⟩,⟨Z2771,(R (R Z5769 u106 106) u112 112),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z180 72),Z3806,Z7202,(R u72 Z180 72)⟩,⟨(R Z1333 u28 28),(R Z5204 u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2232,Z5529,Z2232,Z2232⟩,⟨(R Z2888 u88 88),(R (R Z5846 u106 106) u112 112),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4243 u79 79),Z7536,(R u12 Z475 12)⟩,⟨(R u93 Z1488 93),(R Z5283 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),Z5611,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3035,Z6148,Z3035,Z3035⟩⟩,⟨⟨Z930,(R Z4450 u112 112),Z7744,Z930⟩,⟨Z1787,Z5373,Z1787,Z1787⟩,⟨(R u113 Z2603 113),(R (R Z5688 u106 106) u112 112),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3246,Z6556,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R Z6882 u64 64),(R u1 Z38 1)⟩,⟨(R u24 Z1149 24),(R Z4648 u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1978,Z5471,Z1978,Z1978⟩,⟨Z2787,(R (R Z5789 u103 103) u106 106),Z2787,Z2787⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3849,Z7307,(R (R Z273 u8 8) u14 14)⟩,⟨Z1357,(R Z5226 u79 79),Z1357,Z1357⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5550,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2949,(R Z5864 u112 112),Z2949,Z2949⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4284 u103 103),(R Z7579 u28 28),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5299 u79 79),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2508 113),(R Z5631 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u44 Z3055 44),Z6228,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z971,(R Z4495 u112 112),Z7808,Z971⟩,⟨Z1821,(R Z5393 u103 103),Z1821,Z1821⟩,⟨Z2653,(R (R Z5710 u96 96) u106 106),Z2653,Z2653⟩,⟨Z3317,(R Z6628 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R Z6983 u28 28),(R u65 Z70 65)⟩,⟨(R Z1198 u88 88),(R Z4675 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2042,(R (R Z5489 u106 106) u112 112),Z2042,Z2042⟩,⟨Z2820,(R Z5810 u112 112),Z2820,Z2820⟩⟩,⟨⟨Z314,Z3879,(R (R Z7352 u28 28) u64 64),Z314⟩,⟨Z1400,(R Z5244 u79 79),Z1400,Z1400⟩,⟨(R u109 Z2313 109),(R Z5569 u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2983,Z5980,Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4334,(R Z7688 u28 28),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 Z1590 93),Z5317,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z5649,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3102 u108 108),Z6368,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z999,(R (R Z4534 u96 96) u112 112),Z999,Z999⟩,⟨Z1837,(R Z5411 u112 112),Z1837,Z1837⟩,⟨Z2673,(R (R Z5729 u96 96) u103 103),Z2673,Z2673⟩,⟨Z3372,(R Z6708 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,Z7087,(R u65 Z117 65)⟩,⟨Z1254,(R Z4707 u112 112),Z1254,Z1254⟩,⟨Z2144,Z5509,Z2144,Z2144⟩,⟨(R u24 Z2850 24),(R Z5826 u103 103),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4214 u79 79),(R Z7512 u28 28),(R u80 (R u72 Z388 72) 80)⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R Z5262 u79 79) u96 96),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2335 45),Z5589,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3012,Z6064,Z3012,Z3012⟩⟩,⟨⟨Z894,Z4400,(R Z7720 u28 28),Z894⟩,⟨Z1730,(R Z5345 u106 106),Z1730,Z1730⟩,⟨(R u113 Z2556 113),Z5669,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3183,Z6444,Z3183,Z3183⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4562 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1869 u108 108),Z5433,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2734,(R Z5747 u96 96),Z2734,Z2734⟩,⟨Z3488,Z6812,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,Z6853,(R u65 Z24 65)⟩,⟨(R u24 Z1111 24),Z4616,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1957,(R (R Z5456 u96 96) u103 103),Z1957,Z1957⟩,⟨Z2775,(R Z5773 u106 106),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z195 1),Z3816,Z7207,(R u1 Z195 1)⟩,⟨Z1342,(R Z5210 u79 79),Z1342,Z1342⟩,⟨(R Z2237 u108 108),(R (R Z5535 u96 96) u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2892 u88 88),(R Z5850 u106 106),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z512,(R Z4250 u79 79),Z7541,Z512⟩,⟨(R u93 Z1493 93),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2491 49),(R Z5617 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3042,Z6164,Z3042,Z3042⟩⟩,⟨⟨Z934,Z4458,Z7761,Z934⟩,⟨Z1799,(R Z5377 u112 112),Z1799,Z1799⟩,⟨(R u113 Z2613 113),(R Z5692 u106 106),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3261,Z6572,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z6918,(R u1 Z42 1)⟩,⟨(R u24 Z1158 24),(R (R Z4655 u106 106) u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1987,(R Z5476 u112 112),Z1987,Z1987⟩,⟨Z2797,(R Z5795 u103 103),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z282 78),Z3855,Z7312,(R u78 Z282 78)⟩,⟨Z1374,(R (R Z5230 u79 79) u112 112),Z1374,Z1374⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5555,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z2959,(R Z5868 u112 112),Z2959,Z2959⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4294 u112 112),(R Z7584 u28 28),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5303 u79 79) u112 112),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2512 113),(R Z5635 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3080,(R Z6252 u28 28),Z3080,Z3080⟩⟩,⟨⟨Z982,Z4502,(R Z7816 u64 64),Z982⟩,⟨Z1825,(R Z5397 u106 106),Z1825,Z1825⟩,⟨Z2661,(R Z5716 u96 96),Z2661,Z2661⟩,⟨Z3325,Z6668,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R Z7000 u64 64),(R u1 Z89 1)⟩,⟨(R u24 Z1203 24),Z4683,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2056 u8 8),(R Z5493 u106 106),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2834 u103 103),Z5814,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z321 u8 8),Z3883,Z7390,(R Z321 u8 8)⟩,⟨Z1404,(R Z5248 u79 79),Z1404,Z1404⟩,⟨(R u109 Z2318 109),Z5573,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2993 u106 106),Z6000,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4351 u112 112),(R Z7697 u28 28),(R Z747 u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5321,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2528 49),(R Z5654 u96 96),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6388,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4538 u96 96),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1848,Z5416,Z1848,Z1848⟩,⟨Z2677,(R (R (R Z5733 u96 96) u106 106) u112 112),Z2677,Z2677⟩,⟨Z3384,Z6743,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,Z7092,(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),Z4724,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2150 44),(R Z5514 u106 106),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u24 Z2859 24),(R (R Z5831 u103 103) u112 112),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4224 u79 79) u103 103),(R Z7517 u28 28),(R u80 (R u72 Z397 72) 80)⟩,⟨(R (R Z1465 u76 76) u96 96),(R (R Z5266 u79 79) u96 96),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5595,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3020,Z6084,Z3020,Z3020⟩⟩,⟨⟨Z907,Z4405,(R (R Z7726 u28 28) u64 64),Z907⟩,⟨Z1736,Z5353,Z1736,Z1736⟩,⟨Z2575,(R Z5675 u112 112),Z2575,Z2575⟩,⟨Z3205,(R Z6504 u28 28),Z3205,Z3205⟩⟩,⟨⟨(R Z1041 u88 88),Z4566,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1885 45),Z5437,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2749,(R Z5752 u96 96),Z2749,Z2749⟩,⟨Z3496,(R Z6830 u28 28),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R Z6836 u28 28),(R u1 Z6 1)⟩,⟨(R u93 Z1077 93),Z4578,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z5442,Z1924,Z1924⟩,⟨Z2757,Z5760,Z2757,Z2757⟩⟩,⟨⟨Z141,Z3774,(R (R Z7127 u28 28) u64 64),Z141⟩,⟨Z1304,(R Z5196 u79 79),Z1304,Z1304⟩,⟨Z2189,Z5520,Z2189,Z2189⟩,⟨Z2871,(R Z5839 u106 106),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4234 u79 79) u112 112),Z7525,(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),(R (R Z5272 u79 79) u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),(R (R Z5601 u96 96) u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3028,Z6108,Z3028,Z3028⟩⟩,⟨⟨Z923,Z4418,(R (R Z7731 u28 28) u64 64),Z923⟩,⟨(R Z1760 u106 106),Z5360,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2586 49),(R (R Z5680 u103 103) u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3211,(R Z6528 u28 28),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R Z6862 u64 64),(R u65 Z30 65)⟩,⟨(R Z1142 u88 88),(R (R Z4630 u103 103) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1969,(R Z5463 u96 96),Z1969,Z1969⟩,⟨Z2780,Z5778,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z233 65),Z3824,(R Z7245 u28 28),(R u65 Z233 65)⟩,⟨Z1348,(R Z5216 u79 79),Z1348,Z1348⟩,⟨(R u44 Z2243 44),Z5542,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u113 Z2927 113),(R Z5855 u112 112),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4265,Z7552,(R u12 Z522 12)⟩,⟨(R u29 Z1501 29),(R (R Z5292 u79 79) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2496 49),Z5623,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3047,Z6196,Z3047,Z3047⟩⟩,⟨⟨Z959,Z4474,Z7782,Z959⟩,⟨(R Z1813 u103 103),(R Z5383 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2626,(R Z5699 u112 112),Z2626,Z2626⟩,⟨Z3301,Z6596,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,Z6949,(R u65 Z63 65)⟩,⟨Z1186,(R Z4663 u106 106),Z1186,Z1186⟩,⟨Z2031,(R (R Z5481 u103 103) u106 106),Z2031,Z2031⟩,⟨Z2805,(R Z5800 u106 106),Z2805,Z2805⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z3868,(R Z7344 u28 28),(R u78 (R u72 Z288 72) 78)⟩,⟨(R Z1383 u28 28),(R (R Z5236 u79 79) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z5560 u103 103),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z2968,Z5930,Z2968,Z2968⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4308,Z7589,(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1557 29),(R Z5308 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2517 113),Z5640,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3089,Z6276,Z3089,Z3089⟩⟩,⟨⟨Z988,(R (R Z4523 u96 96) u103 103),Z7846,Z988⟩,⟨Z1830,(R Z5402 u106 106),Z1830,Z1830⟩,⟨Z2666,(R Z5722 u96 96),Z2666,Z2666⟩,⟨Z3339,Z6683,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3707,Z7054,(R u1 Z100 1)⟩,⟨(R u24 Z1212 24),(R Z4695 u112 112),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z5499 u112 112),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R Z2839 u103 103),(R (R Z5819 u103 103) u106 106),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z332 72),(R Z3946 u106 106),Z7493,(R u72 Z332 72)⟩,⟨Z1410,(R (R Z5253 u79 79) u112 112),Z1410,Z1410⟩,⟨(R u109 Z2325 109),(R Z5579 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z2998 u106 106),Z6024,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4362,(R Z7703 u28 28),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5332 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R Z5660 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6412,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1024,(R Z4544 u96 96),Z1024,Z1024⟩,⟨Z1857,(R Z5424 u106 106),Z1857,Z1857⟩,⟨(R u49 Z2682 49),(R (R Z5738 u96 96) u112 112),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3434,(R Z6795 u28 28),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3545,Z6840,(R u1 Z11 1)⟩,⟨Z1095,(R Z4596 u106 106),Z1095,Z1095⟩,⟨Z1941,(R Z5447 u106 106),Z1941,Z1941⟩,⟨Z2768,(R Z5764 u103 103),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z174 72),Z3799,Z7165,(R u72 Z174 72)⟩,⟨(R Z1328 u28 28),(R (R Z5201 u79 79) u106 106),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2206,(R Z5525 u106 106),Z2206,Z2206⟩,⟨Z2878,(R (R Z5843 u106 106) u112 112),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z447 65),(R Z4239 u79 79),Z7533,(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),(R (R Z5280 u79 79) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2396 45),(R Z5606 u96 96),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3032,Z6132,Z3032,Z3032⟩⟩,⟨⟨Z927,(R Z4440 u103 103),(R Z7740 u64 64),Z927⟩,⟨Z1765,(R (R Z5366 u96 96) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2590 49),(R Z5685 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3237,Z6540,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z6875,Z35⟩,⟨Z1146,(R Z4638 u103 103),Z1146,Z1146⟩,⟨Z1974,Z5467,Z1974,Z1974⟩,⟨Z2784,Z5785,Z2784,Z2784⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3843,Z7284,(R (R Z268 u8 8) u14 14)⟩,⟨Z1354,(R Z5220 u79 79),Z1354,Z1354⟩,⟨(R u44 Z2248 44),(R Z5546 u112 112),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2942,Z5859,Z2942,Z2942⟩⟩,⟨⟨Z538,Z4276,Z7559,Z538⟩,⟨(R u29 Z1507 29),(R (R Z5296 u79 79) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2505 49),(R Z5628 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3051,Z6216,Z3051,Z3051⟩⟩,⟨⟨Z968,Z4492,(R Z7795 u64 64),Z968⟩,⟨Z1818,Z5388,Z1818,Z1818⟩,⟨Z2650,Z5705,Z2650,Z2650⟩,⟨(R (R Z3314 u96 96) u112 112),Z6616,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,Z6955,(R u65 Z67 65)⟩,⟨(R Z1195 u88 88),(R Z4668 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2036,(R Z5485 u103 103),Z2036,Z2036⟩,⟨Z2815,(R Z5807 u112 112),Z2815,Z2815⟩⟩,⟨⟨Z292,Z3876,(R Z7349 u28 28),Z292⟩,⟨Z1394,(R Z5241 u79 79),Z1394,Z1394⟩,⟨(R u45 Z2304 45),(R Z5566 u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2973,Z5964,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4326 u96 96),(R Z7622 u64 64),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1567 29),(R Z5312 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R Z5645 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3099 u108 108),Z6352,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z993,(R (R Z4528 u96 96) u106 106),Z993,Z993⟩,⟨Z1834,Z5406,Z1834,Z1834⟩,⟨Z2670,(R (R Z5726 u96 96) u103 103),Z2670,Z2670⟩,⟨Z3357,Z6696,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R Z7084 u28 28),(R u1 Z104 1)⟩,⟨(R u24 Z1223 24),(R Z4700 u112 112),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u109 Z2121 109),Z5503,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2844 24),(R (R Z5823 u103 103) u112 112),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4208 u79 79),Z7498,(R u72 Z383 72)⟩,⟨Z1443,(R (R Z5259 u79 79) u96 96),Z1443,Z1443⟩,⟨(R u45 Z2331 45),Z5584,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3005,Z6048,Z3005,Z3005⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4384,(R Z7709 u28 28),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5339,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z5666,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3180 u64 64),Z6432,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1031,Z4556,Z1031,Z1031⟩,⟨(R Z1866 u108 108),Z5430,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z5744 u96 96) u112 112),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3464,(R Z6805 u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,Z6848,(R u65 Z21 65)⟩,⟨(R u24 Z1107 24),(R Z4604 u112 112),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1948,Z5452,Z1948,Z1948⟩,⟨Z2772,(R Z5770 u106 106),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z186 72),Z3810,(R Z7204 u28 28),(R u72 Z186 72)⟩,⟨Z1335,(R Z5206 u79 79),Z1335,Z1335⟩,⟨Z2233,Z5530,Z2233,Z2233⟩,⟨(R Z2889 u88 88),(R Z5847 u106 106),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4244 u79 79),Z7537,(R u78 Z491 78)⟩,⟨(R u93 Z1489 93),(R Z5284 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z5612 u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3037,Z6152,Z3037,Z3037⟩⟩,⟨⟨Z931,(R Z4451 u112 112),Z7746,Z931⟩,⟨Z1788,(R Z5374 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2604 113),(R Z5689 u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3258,Z6560,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z6887,(R u1 Z39 1)⟩,⟨(R u24 Z1151 24),(R Z4651 u106 106),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1983,Z5472,Z1983,Z1983⟩,⟨Z2789,(R (R Z5791 u103 103) u112 112),Z2789,Z2789⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z3850,(R Z7309 u28 28),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1358,(R (R Z5227 u79 79) u103 103),Z1358,Z1358⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5552 u106 106),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2952,(R Z5865 u112 112),Z2952,Z2952⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4286 u106 106),(R Z7580 u28 28),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1533 93),(R Z5300 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R Z5632 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u44 Z3060 44),(R Z6232 u64 64),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z972,(R Z4496 u112 112),Z7810,Z972⟩,⟨Z1822,(R Z5394 u103 103),Z1822,Z1822⟩,⟨Z2654,(R Z5711 u96 96),Z2654,Z2654⟩,⟨Z3318,Z6656,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R Z6987 u28 28),(R u65 Z71 65)⟩,⟨(R Z1199 u88 88),(R Z4676 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2044,(R Z5490 u106 106),Z2044,Z2044⟩,⟨Z2822,Z5811,Z2822,Z2822⟩⟩,⟨⟨Z315,Z3880,Z7354,Z315⟩,⟨Z1401,(R Z5245 u79 79),Z1401,Z1401⟩,⟨(R u109 Z2314 109),(R Z5570 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2985,(R Z5988 u28 28),Z2985,Z2985⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4344 u106 106),(R Z7689 u28 28),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1592 93),Z5318,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z5650,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3103 u108 108),Z6372,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z4535 u96 96) u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u44 Z1838 44),Z5412,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2674,(R (R Z5730 u96 96) u103 103),Z2674,Z2674⟩,⟨Z3373,(R Z6712 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,Z7089,(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),(R Z4708 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2146,(R Z5510 u96 96),Z2146,Z2146⟩,⟨Z2852,(R (R Z5828 u103 103) u112 112),Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4215 u79 79),(R Z7513 u28 28),(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R Z1462 u76 76) u96 96),(R (R (R Z5263 u79 79) u96 96) u112 112),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u45 Z2337 45),(R Z5590 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3015,Z6068,Z3015,Z3015⟩⟩,⟨⟨Z900,(R Z4401 u112 112),(R Z7721 u28 28),Z900⟩,⟨Z1733,(R Z5347 u112 112),Z1733,Z1733⟩,⟨(R u113 Z2557 113),Z5671,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3195,(R Z6448 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4563 u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1870 u108 108),Z5434,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2736,(R Z5748 u96 96),Z2736,Z2736⟩,⟨Z3489,Z6813,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R Z6855 u64 64),(R u65 Z25 65)⟩,⟨Z1114,Z4620,Z1114,Z1114⟩,⟨Z1962,(R (R Z5457 u96 96) u106 106),Z1962,Z1962⟩,⟨Z2776,(R Z5774 u112 112),Z2776,Z2776⟩⟩,⟨⟨Z218,Z3818,Z7209,Z218⟩,⟨Z1343,(R (R Z5211 u79 79) u96 96),Z1343,Z1343⟩,⟨(R Z2238 u108 108),(R (R Z5537 u96 96) u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2893,(R Z5851 u106 106),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z513 12),(R Z4252 u79 79),Z7542,(R u12 Z513 12)⟩,⟨(R u93 Z1495 93),(R (R Z5288 u79 79) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2492 49),(R Z5618 u106 106),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3043,(R Z6168 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z936,Z4462,(R Z7762 u64 64),Z936⟩,⟨Z1800,Z5378,Z1800,Z1800⟩,⟨(R u113 Z2614 113),(R Z5693 u112 112),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3263,Z6580,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,(R Z6921 u28 28),(R u1 Z43 1)⟩,⟨Z1160,(R (R Z4656 u106 106) u112 112),Z1160,Z1160⟩,⟨Z1996,Z5477,Z1996,Z1996⟩,⟨Z2801,(R Z5796 u106 106),Z2801,Z2801⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3856,Z7314,(R u78 (R u72 Z284 72) 78)⟩,⟨Z1377,(R Z5232 u79 79),Z1377,Z1377⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5556,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z2962,Z5869,Z2962,Z2962⟩⟩,⟨⟨(R Z564 u79 79),(R Z4296 u112 112),(R Z7585 u28 28),(R Z564 u79 79)⟩,⟨Z1553,(R (R Z5304 u79 79) u112 112),Z1553,Z1553⟩,⟨(R u113 Z2513 113),(R Z5636 u106 106),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3082,Z6256,Z3082,Z3082⟩⟩,⟨⟨Z983,Z4505,Z7833,Z983⟩,⟨(R u44 Z1826 44),(R (R Z5398 u106 106) u112 112),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2662,(R (R Z5717 u96 96) u103 103),Z2662,Z2662⟩,⟨Z3326,(R Z6672 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3689,(R Z7026 u64 64),(R u1 Z90 1)⟩,⟨(R u24 Z1205 24),Z4684,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2068,(R Z5494 u112 112),Z2068,Z2068⟩,⟨Z2835,Z5815,Z2835,Z2835⟩⟩,⟨⟨(R Z322 u8 8),Z3884,(R Z7391 u64 64),(R Z322 u8 8)⟩,⟨Z1406,(R Z5249 u79 79),Z1406,Z1406⟩,⟨(R u109 Z2319 109),Z5574,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2994,Z6008,Z2994,Z2994⟩⟩,⟨⟨(R Z748 u16 16),(R Z4352 u112 112),(R Z7699 u28 28),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5322 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z5655 u96 96) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6392,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1017,(R Z4539 u96 96),Z1017,Z1017⟩,⟨Z1850,Z5417,Z1850,Z1850⟩,⟨Z2678,(R (R Z5734 u96 96) u106 106),Z2678,Z2678⟩,⟨Z3385,Z6745,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,Z7093,(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),Z4726,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2151 44),Z5515,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2861 u64 64),(R Z5832 u103 103),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4225 u79 79) u106 106),(R Z7518 u28 28),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1468 29),(R (R Z5267 u79 79) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,Z5596,Z2382,Z2382⟩,⟨Z3022,Z6088,Z3022,Z3022⟩⟩,⟨⟨Z908,Z4406,(R Z7727 u28 28),Z908⟩,⟨Z1737,(R Z5355 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2576 49),Z5676,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3206,(R Z6512 u28 28),Z3206,Z3206⟩⟩,⟨⟨(R u29 Z1044 29),Z4568,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1886 45),(R Z5438 u112 112),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2750,(R Z5753 u103 103),Z2750,Z2750⟩,⟨Z3498,(R Z6831 u28 28),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,(R Z6837 u28 28),(R u1 Z7 1)⟩,⟨(R u93 Z1082 93),Z4586,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,(R Z5443 u96 96),Z1936,Z1936⟩,⟨Z2762,(R (R Z5761 u103 103) u106 106),Z2762,Z2762⟩⟩,⟨⟨(R u12 Z161 12),Z3793,Z7129,(R u12 Z161 12)⟩,⟨Z1307,(R Z5198 u79 79),Z1307,Z1307⟩,⟨(R u44 Z2197 44),(R Z5521 u96 96),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2872,(R Z5840 u106 106),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4235 u79 79) u112 112),Z7529,(R u65 Z440 65)⟩,⟨(R u29 Z1476 29),(R Z5275 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2393 45),(R (R Z5603 u96 96) u112 112),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3029,Z6116,Z3029,Z3029⟩⟩,⟨⟨Z924,Z4420,(R (R Z7732 u28 28) u64 64),Z924⟩,⟨Z1761,Z5361,Z1761,Z1761⟩,⟨(R u49 Z2587 49),(R Z5681 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3233 u64 64),(R (R Z6532 u28 28) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,Z6869,(R u65 Z31 65)⟩,⟨(R Z1143 u88 88),(R (R Z4631 u103 103) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1971,Z5464,Z1971,Z1971⟩,⟨Z2781,(R Z5780 u112 112),Z2781,Z2781⟩⟩,⟨⟨(R Z244 u77 77),Z3825,(R Z7246 u28 28),(R Z244 u77 77)⟩,⟨Z1349,(R (R Z5217 u79 79) u112 112),Z1349,Z1349⟩,⟨(R u44 Z2245 44),(R Z5543 u103 103),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u113 Z2928 113),(R Z5856 u112 112),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z524,(R Z4270 u96 96),Z7553,Z524⟩,⟨(R u29 Z1502 29),(R (R (R Z5293 u79 79) u106 106) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),(R (R Z5625 u103 103) u106 106),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3048,Z6200,Z3048,Z3048⟩⟩,⟨⟨Z960,(R Z4484 u103 103),(R Z7786 u64 64),Z960⟩,⟨(R Z1814 u103 103),(R Z5385 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,(R Z5700 u112 112),Z2628,Z2628⟩,⟨(R Z3311 u112 112),(R Z6600 u64 64),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,Z6950,(R u65 Z64 65)⟩,⟨Z1187,(R Z4664 u106 106),Z1187,Z1187⟩,⟨Z2032,(R Z5482 u103 103),Z2032,Z2032⟩,⟨Z2807,(R Z5801 u106 106),Z2807,Z2807⟩⟩,⟨⟨(R u72 Z289 72),Z3873,(R Z7345 u28 28),(R u72 Z289 72)⟩,⟨Z1386,(R Z5238 u79 79),Z1386,Z1386⟩,⟨(R u44 (R u12 Z2262 12) 44),(R (R Z5561 u103 103) u112 112),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z2969,Z5938,Z2969,Z2969⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4314,Z7591,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1564 29),(R Z5309 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),Z5641,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3091,Z6280,Z3091,Z3091⟩⟩,⟨⟨Z989,(R (R Z4524 u96 96) u103 103),(R Z7847 u64 64),Z989⟩,⟨Z1831,(R Z5403 u112 112),Z1831,Z1831⟩,⟨Z2667,(R Z5723 u96 96),Z2667,Z2667⟩,⟨Z3341,Z6684,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,Z7055,(R u1 Z101 1)⟩,⟨(R u24 Z1214 24),(R Z4696 u112 112),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2083,(R Z5500 u112 112),Z2083,Z2083⟩,⟨Z2840,(R (R Z5820 u103 103) u106 106),Z2840,Z2840⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4189 u79 79),Z7495,(R (R Z352 u79 79) u103 103)⟩,⟨Z1411,(R Z5255 u79 79),Z1411,Z1411⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5580 u112 112),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2999,(R Z6028 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4366,(R (R Z7704 u28 28) u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5334,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R Z5661 u96 96),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6416,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1025,(R Z4551 u96 96),Z1025,Z1025⟩,⟨Z1860,Z5425,Z1860,Z1860⟩,⟨Z2705,(R Z5739 u96 96),Z2705,Z2705⟩,⟨Z3460,Z6797,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z6842,(R u1 Z18 1)⟩,⟨(R u24 Z1096 24),Z4600,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1943,Z5448,Z1943,Z1943⟩,⟨Z2769,(R Z5767 u103 103),Z2769,Z2769⟩⟩,⟨⟨Z177,Z3800,(R Z7169 u64 64),Z177⟩,⟨(R Z1330 u28 28),(R Z5202 u79 79),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2209,Z5526,Z2209,Z2209⟩,⟨Z2880,(R (R Z5844 u106 106) u112 112),Z2880,Z2880⟩⟩,⟨⟨(R Z455 u77 77),(R Z4240 u79 79),Z7534,(R Z455 u77 77)⟩,⟨(R u93 Z1485 93),(R Z5281 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),(R Z5607 u96 96),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3033,Z6136,Z3033,Z3033⟩⟩,⟨⟨Z928,(R Z4442 u106 106),Z7742,Z928⟩,⟨Z1770,(R (R Z5368 u96 96) u112 112),Z1770,Z1770⟩,⟨(R u49 Z2591 49),(R Z5686 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3242,Z6548,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,Z6876,(R u1 Z36 1)⟩,⟨(R Z1147 u88 88),(R Z4640 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,Z5469,Z1975,Z1975⟩,⟨Z2785,Z5787,Z2785,Z2785⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3847,Z7285,(R (R Z269 u8 8) u14 14)⟩,⟨Z1355,(R Z5221 u79 79),Z1355,Z1355⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5547,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2946,Z5860,Z2946,Z2946⟩⟩,⟨⟨Z554,Z4277,Z7562,Z554⟩,⟨(R u29 Z1509 29),(R (R Z5297 u79 79) u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),(R Z5629 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3052,Z6220,Z3052,Z3052⟩⟩,⟨⟨Z969,(R Z4493 u112 112),Z7803,Z969⟩,⟨Z1819,Z5389,Z1819,Z1819⟩,⟨Z2651,Z5706,Z2651,Z2651⟩,⟨(R (R Z3315 u96 96) u112 112),Z6620,(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,Z6956,(R u65 Z68 65)⟩,⟨(R Z1196 u88 88),(R Z4671 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2038,(R Z5487 u103 103),Z2038,Z2038⟩,⟨Z2817,(R Z5808 u112 112),Z2817,Z2817⟩⟩,⟨⟨(R u78 Z293 78),Z3877,(R Z7350 u28 28),(R u78 Z293 78)⟩,⟨Z1395,(R (R Z5242 u79 79) u112 112),Z1395,Z1395⟩,⟨(R u45 Z2305 45),(R (R Z5567 u106 106) u112 112),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2976,Z5968,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4330,Z7625,(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1568 29),Z5313,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,(R Z5646 u112 112),Z2522,Z2522⟩,⟨Z3100,(R Z6360 u28 28),Z3100,Z3100⟩⟩,⟨⟨(R u24 Z995 24),(R Z4531 u96 96),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u44 Z1835 44),(R Z5408 u112 112),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2671,(R (R (R Z5727 u96 96) u103 103) u112 112),Z2671,Z2671⟩,⟨Z3359,(R Z6700 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,Z7085,(R u65 Z115 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z4703 u112 112),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u109 Z2122 109),Z5504,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,(R Z5824 u103 103),Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4211 u79 79) u96 96),Z7499,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1448,(R (R (R Z5260 u79 79) u96 96) u103 103),Z1448,Z1448⟩,⟨(R u45 Z2332 45),Z5585,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3006,Z6052,Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4392 u103 103),(R Z7710 u28 28),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,Z5342,Z1723,Z1723⟩,⟨(R u113 Z2554 113),(R Z5667 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3181 u64 64),Z6436,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1035,(R Z4558 u103 103),Z1035,Z1035⟩,⟨Z1867,Z5431,Z1867,Z1867⟩,⟨(R u113 Z2720 113),(R (R Z5745 u96 96) u112 112),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3465,(R Z6807 u28 28),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,Z6850,(R u65 Z22 65)⟩,⟨(R u24 Z1108 24),Z4608,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1949,Z5453,Z1949,Z1949⟩,⟨Z2773,(R Z5771 u106 106),Z2773,Z2773⟩⟩,⟨⟨(R Z191 u76 76),Z3811,Z7205,(R Z191 u76 76)⟩,⟨Z1336,(R Z5207 u79 79),Z1336,Z1336⟩,⟨Z2235,Z5531,Z2235,Z2235⟩,⟨(R Z2890 u88 88),(R Z5848 u106 106),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4246 u79 79),(R Z7538 u64 64),(R u78 Z502 78)⟩,⟨(R u93 Z1490 93),(R (R (R Z5285 u79 79) u103 103) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5614,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3038,Z6156,Z3038,Z3038⟩⟩,⟨⟨Z932,(R Z4452 u112 112),(R Z7747 u64 64),Z932⟩,⟨Z1789,(R Z5375 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2605 113),(R Z5690 u106 106),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3259,Z6564,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,Z6903,(R u1 Z40 1)⟩,⟨(R u24 Z1154 24),(R Z4652 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1984,(R Z5473 u103 103),Z1984,Z1984⟩,⟨Z2795,(R Z5792 u103 103),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z276 72),Z3852,Z7310,(R u72 Z276 72)⟩,⟨Z1359,(R (R Z5228 u79 79) u106 106),Z1359,Z1359⟩,⟨(R u44 Z2253 44),Z5553,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2953,(R Z5866 u112 112),Z2953,Z2953⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4288 u106 106),(R Z7582 u28 28),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5301 u79 79),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2510 113),(R (R Z5633 u106 106) u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u44 Z3066 44),Z6240,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z979,Z4500,(R Z7811 u64 64),Z979⟩,⟨(R u44 Z1823 44),(R Z5395 u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2659,(R (R Z5712 u96 96) u112 112),Z2659,Z2659⟩,⟨Z3319,Z6660,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3680,(R Z6989 u28 28),Z87⟩,⟨Z1200,Z4677,Z1200,Z1200⟩,⟨(R Z2053 u8 8),(R Z5491 u106 106),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2828,Z5812,Z2828,Z2828⟩⟩,⟨⟨Z318,Z3881,(R Z7376 u64 64),Z318⟩,⟨Z1402,(R Z5246 u79 79),Z1402,Z1402⟩,⟨(R u109 Z2315 109),(R Z5571 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2987,Z5992,Z2987,Z2987⟩⟩,⟨⟨(R Z745 u16 16),Z4346,(R Z7691 u28 28),(R Z745 u16 16)⟩,⟨(R u93 Z1594 93),(R Z5319 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),Z5651,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3104 u108 108),Z6380,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z4536 u96 96) u112 112),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1845,Z5413,Z1845,Z1845⟩,⟨Z2675,(R (R Z5731 u96 96) u103 103),Z2675,Z2675⟩,⟨Z3375,Z6728,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,Z7090,(R u65 Z125 65)⟩,⟨Z1278,Z4716,Z1278,Z1278⟩,⟨(R u44 Z2147 44),Z5511,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u24 Z2853 24),(R (R Z5829 u103 103) u112 112),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4222 u79 79) u103 103),(R Z7514 u28 28),(R u72 Z392 72)⟩,⟨(R Z1463 u76 76),(R (R Z5264 u79 79) u96 96),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2363 109),(R Z5591 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3017,Z6072,Z3017,Z3017⟩⟩,⟨⟨Z901,(R Z4403 u112 112),(R (R Z7722 u28 28) u64 64),Z901⟩,⟨Z1734,Z5348,Z1734,Z1734⟩,⟨(R u113 Z2558 113),(R Z5672 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3197,(R Z6496 u28 28),Z3197,Z3197⟩⟩,⟨⟨Z1039,(R Z4564 u106 106),Z1039,Z1039⟩,⟨(R u45 Z1873 45),(R Z5435 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2742,(R Z5750 u96 96),Z2742,Z2742⟩,⟨Z3491,(R Z6817 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,Z6857,(R u65 Z26 65)⟩,⟨Z1127,(R (R Z4623 u103 103) u106 106),Z1127,Z1127⟩,⟨Z1963,(R Z5458 u96 96),Z1963,Z1963⟩,⟨Z2777,Z5775,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z221 65),Z3821,Z7212,(R u65 Z221 65)⟩,⟨Z1344,(R Z5213 u79 79),Z1344,Z1344⟩,⟨(R Z2239 u108 108),(R Z5538 u96 96),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u49 Z2895 49),(R Z5852 u106 106),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z517 12),Z4254,Z7543,(R u12 Z517 12)⟩,⟨(R u93 Z1497 93),(R (R Z5289 u79 79) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2493 49),(R Z5620 u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3044,Z6180,Z3044,Z3044⟩⟩,⟨⟨Z941,(R Z4469 u96 96),(R Z7767 u64 64),Z941⟩,⟨Z1801,Z5379,Z1801,Z1801⟩,⟨(R u113 Z2615 113),Z5695,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3291,Z6584,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R Z6931 u64 64),(R u1 Z44 1)⟩,⟨Z1161,(R Z4659 u106 106),Z1161,Z1161⟩,⟨Z1998,Z5478,Z1998,Z1998⟩,⟨Z2802,(R (R Z5797 u106 106) u112 112),Z2802,Z2802⟩⟩,⟨⟨(R u72 Z285 72),Z3857,Z7316,(R u72 Z285 72)⟩,⟨Z1380,(R Z5233 u79 79),Z1380,Z1380⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5557,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z2963,Z5871,Z2963,Z2963⟩⟩,⟨⟨(R u12 Z567 12),Z4297,(R Z7586 u28 28),(R u12 Z567 12)⟩,⟨(R u29 Z1554 29),(R (R Z5305 u79 79) u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),(R Z5637 u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3083,Z6260,Z3083,Z3083⟩⟩,⟨⟨Z984,Z4508,Z7835,Z984⟩,⟨(R u44 Z1827 44),(R Z5399 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2663,(R (R Z5718 u96 96) u106 106),Z2663,Z2663⟩,⟨Z3327,Z6676,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,Z7029,(R u1 Z91 1)⟩,⟨(R u24 Z1206 24),Z4688,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u72 Z2069 72),Z5495,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2836 u103 103),Z5816,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z323 u8 8),Z3885,(R Z7490 u28 28),(R Z323 u8 8)⟩,⟨Z1407,(R (R Z5250 u79 79) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2320 109),Z5575,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2995 u106 106),Z6012,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z750,Z4354,(R Z7700 u28 28),Z750⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5323,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z5656 u96 96) u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6396,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1018,(R Z4540 u96 96),Z1018,Z1018⟩,⟨Z1851,Z5418,Z1851,Z1851⟩,⟨Z2679,(R (R Z5735 u96 96) u106 106),Z2679,Z2679⟩,⟨Z3386,(R Z6753 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R Z7094 u64 64),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),Z4732,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2152 44),(R Z5516 u112 112),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2867,(R Z5835 u103 103),Z2867,Z2867⟩⟩,⟨⟨Z406,(R (R Z4227 u79 79) u106 106),(R (R Z7521 u28 28) u64 64),Z406⟩,⟨(R u29 Z1469 29),(R Z5268 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),(R Z5598 u96 96),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3023,Z6092,Z3023,Z3023⟩⟩,⟨⟨Z920,Z4408,(R Z7728 u28 28),Z920⟩,⟨Z1750,Z5357,Z1750,Z1750⟩,⟨(R u49 Z2577 49),Z5677,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3207,(R Z6516 u28 28),Z3207,Z3207⟩⟩,⟨⟨Z1065,(R Z4570 u112 112),Z1065,Z1065⟩,⟨(R u109 Z1905 109),Z5439,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2751,(R Z5754 u106 106),Z2751,Z2751⟩,⟨Z3500,(R Z6833 u28 28),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40702 ok40702)
