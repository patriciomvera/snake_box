import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s21361 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918834390145351710) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 107762541953072) (lf 100617059360903) (lf 100617059360903)) (node (lf 22549241872) (lf 8560181053094384680996) (lf 22549241872) (lf 22549241872)) (lf 9408965512754617893054)) (node (node (lf 9739988966106397196292) (lf 1080973874617188416) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282405043) (lf 1071984265065775208) (lf 12282405043) (lf 12282405043)) (lf 17248821457) (lf 3178821)) (node (node (lf 783713206178758790) (lf 1071941932861472780) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564843) (lf 17181016076) (lf 1564843) (lf 1564843)) (lf 15503777959) (lf 95668451639342)) (node (node (lf 7896026205551489900690) (lf 1130537656955863062) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7822338331541218279556) (lf 114360215797796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1153054011597586640) (lf 7379472327789397770256))) (node (node (node (lf 1335435) (lf 918829993038299180) (lf 1335435) (lf 1335435)) (node (lf 1044936279761125512) (lf 891813891691561016) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14295916693) (lf 8560226100085774745656) (lf 14295916693) (lf 14295916693)) (lf 3211529)) (node (node (lf 13490069641) (lf 123159665279062) (lf 13490069641) (lf 13490069641)) (node (lf 134702322458773) (lf 7674512142180183867400) (lf 134702322458773) (lf 134702322458773)) (lf 1892515) (lf 3162467)) (node (node (lf 114908697043081) (lf 882790748645785614) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953559221) (lf 6125057700878335901710) (lf 12953559221) (lf 12953559221)) (lf 16175145161) (lf 900814494413422636)) (node (node (lf 10268876937) (lf 15570526312) (lf 10268876937) (lf 10268876937)) (node (lf 57729259987013) (lf 13288128560) (lf 57729259987013) (lf 57729259987013)) (lf 1103514964915290292) (lf 6641539518842936737816))) (node (node (node (lf 11074084997) (lf 7379508373079091216430) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651596) (lf 1130531062973005892) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 122609976533143) (lf 3473695)) (node (node (lf 112710479093899) (lf 747682759421771784) (lf 112710479093899) (lf 112710479093899)) (node (lf 135801968320663) (lf 17180983304) (lf 135801968320663) (lf 135801968320663)) (lf 6778560549) (lf 3252619)) (node (node (lf 117108525670547) (lf 738675560972320788) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575583) (lf 135249863294996) (lf 12953575583) (lf 12953575583)) (lf 132507057627309) (lf 116560313475124)) (node (node (lf 855771350710796430) (lf 1130504672546062372) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15638012103) (lf 127556503011396) (lf 15638012103) (lf 15638012103)) (lf 9372058511608756486326) (lf 15033630744))) (node (node (node (lf 2617434119) (lf 954873084245508148) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 1130534361642156102) (lf 61026049777679) (lf 61026049777679)) (lf 1827027) (lf 3178801)) (node (node (lf 1171471) (lf 16845471756) (lf 1171471) (lf 1171471)) (node (lf 12416639129) (lf 9076734907762302648328) (lf 12416639129) (lf 12416639129)) (lf 7047274535) (lf 774698305241579536)) (node (node (lf 47830836387863) (lf 10403102742) (lf 47830836387863) (lf 47830836387863)) (node (lf 140750441922744) (lf 7305649325995941199894) (lf 140750441922744) (lf 140750441922744)) (lf 1080995317913796782) (lf 15034056739)) (node (node (lf 15369347237) (lf 1130511269750145062) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082885) (lf 135255903092846) (lf 114912724082885) (lf 114912724082885)) (lf 1908921) (lf 112163609083976)))) (node (node (node (node (lf 155659) (lf 918844285750149150) (lf 155659) (lf 155659)) (node (lf 11208532105) (lf 114359611818032) (lf 11208532105) (lf 11208532105)) (node (lf 132505178579089) (lf 140748628820006) (lf 132505178579089) (lf 132505178579089)) (lf 17248952545)) (node (node (lf 9740205143287027277830) (lf 13691846728) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16308953267) (lf 1130538761970434152) (lf 16308953267) (lf 16308953267)) (lf 843843) (lf 3342661)) (node (node (lf 44531361898509) (lf 1107970729880502284) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466523) (lf 8707691942095406694412) (lf 1466523) (lf 1466523)) (lf 1621353597059760200) (lf 1335452)) (node (node (lf 1253401) (lf 11141341222) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 134151425392676) (lf 1630279) (lf 1630279)) (lf 16443662547) (lf 7379481334988652527632))) (node (node (node (lf 872488965) (lf 954862088592195628) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 1130533261190987832) (lf 11745468587) (lf 11745468587)) (node (lf 134704470204565) (lf 9076734940747651481668) (lf 134704470204565) (lf 134704470204565)) (lf 3195149)) (node (node (lf 1006739467) (lf 16107880534) (lf 1006739467) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 7305586267904576503816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1990851) (lf 3228009)) (node (node (lf 114358941237388) (lf 936833944174329870) (lf 114358941237388) (lf 114358941237388)) (node (lf 12684992669) (lf 8560027918612425900046) (lf 12684992669) (lf 12684992669)) (lf 15906726091) (lf 11544059948)) (node (node (lf 1302683) (lf 15973179502) (lf 1302683) (lf 1302683)) (node (lf 57729259986953) (lf 16509747248) (lf 57729259986953) (lf 57729259986953)) (lf 69826975031351) (lf 95667712540696))) (node (node (node (lf 13221601413) (lf 1008911881324724270) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 1098986071620747332) (lf 130303739076749) (lf 130303739076749)) (lf 1761493) (lf 3227941)) (node (node (lf 95118293082253) (lf 1130531058946473992) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076626847213796245654) (lf 7231952413996934955016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15638241445) (lf 3219847)) (node (node (lf 99516339626117) (lf 882790749048438804) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226783) (lf 7674737328758622568468) (lf 12819226783) (lf 12819226783)) (lf 1067481769849749676) (lf 900827140743299136)) (node (node (lf 303139) (lf 1044925283906158628) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 127556637229126) (lf 128107132035269) (lf 128107132035269)) (lf 17249001705) (lf 131955623657496))) (node (node (node (lf 10134560903) (lf 9371909858729212428340) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260774) (lf 1130538759688732742) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 2056403) (lf 3424567)) (node (node (lf 87420906365067) (lf 85221546786828) (lf 87420906365067) (lf 87420906365067)) (node (lf 1515701) (lf 1153056753664835592) (lf 1515701) (lf 1515701)) (lf 7986798663) (lf 900827137522073616)) (node (node (lf 47832447049751) (lf 1130494776001740822) (lf 47832447049751) (lf 47832447049751)) (node (lf 1614019) (lf 1107967979624464406) (lf 1614019) (lf 1614019)) (lf 132507192107241) (lf 1835203)) (node (node (lf 8412526040113556504708) (lf 1130517866820010022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871693) (lf 17181884534) (lf 130305886871693) (lf 130305886871693)) (lf 2056427) (lf 14228750492)))) (node (node (node (node (lf 1204357) (lf 123158993813534) (lf 1204357) (lf 1204357)) (node (lf 15637733513) (lf 129752774836272) (lf 15637733513) (lf 15637733513)) (node (lf 1080987069898621072) (lf 1107986671322202160) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3162371)) (node (node (lf 13490004103) (lf 15034024008) (lf 13490004103) (lf 13490004103)) (node (lf 31339638579221) (lf 1130537662861443182) (lf 31339638579221) (lf 31339638579221)) (lf 1892581) (lf 3260743)) (node (node (lf 26939175837705) (lf 698140415144149006) (lf 26939175837705) (lf 26939175837705)) (node (lf 2056347) (lf 6051207674188580175886) (lf 2056347) (lf 2056347)) (lf 16175145191) (lf 774708756708950046)) (node (node (lf 31337759285257) (lf 12349300792) (lf 31337759285257) (lf 31337759285257)) (node (lf 127008023060679) (lf 101166210285606) (lf 127008023060679) (lf 127008023060679)) (lf 2007157) (lf 7379508356586416799760))) (node (node (node (lf 1409392645) (lf 1008911881190506540) (lf 1409392645) (lf 1409392645)) (node (lf 15772016811) (lf 1130537659237564472) (lf 15772016811) (lf 15772016811)) (node (lf 14430134471) (lf 1153035867104346182) (lf 14430134471) (lf 14430134471)) (lf 3457297)) (node (node (lf 7453250302387237781643) (lf 131955758366806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 9127198728) (lf 31339772698647) (lf 31339772698647)) (lf 7315726437) (lf 3244397)) (node (node (lf 10134659219) (lf 1071941932995690510) (lf 10134659219) (lf 10134659219)) (node (lf 4362592287) (lf 7674521155976508391444) (lf 4362592287) (lf 4362592287)) (lf 7315742765) (lf 864786796906020910)) (node (node (lf 86321998758028) (lf 16510050422) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729796874249) (lf 114361557975096) (lf 57729796874249) (lf 57729796874249)) (lf 17114783975) (lf 1008905282778464280))) (node (node (node (lf 1105927) (lf 117659421818926) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674252) (lf 140750642962500) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1761433) (lf 3162407)) (node (node (lf 112710479093893) (lf 140754333794312) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772813337) (lf 7305793433487435923464) (lf 31339772813337) (lf 31339772813337)) (lf 16443547845) (lf 3359103)) (node (node (lf 7822122132367603810436) (lf 936833944576983060) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11806208975238779568176) (lf 10066722838) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 140203907735787) (lf 13422362659)) (node (node (lf 1400995) (lf 1130534359360454692) (lf 1400995) (lf 1400995)) (node (lf 128106595131529) (lf 134154378182736) (lf 128106595131529) (lf 128106595131529)) (lf 17248985321) (lf 123155906789406))) (node (node (node (lf 11208351879) (lf 963882482657837110) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 1130531063778312272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1126021966727823514) (lf 3391803)) (node (node (lf 96217938927759) (lf 882790748511567884) (lf 96217938927759) (lf 96217938927759)) (node (lf 516157) (lf 91268860657676) (lf 516157) (lf 516157)) (lf 16577798375) (lf 116559172468752)) (node (node (lf 87421443301511) (lf 882790749182656534) (lf 87421443301511) (lf 87421443301511)) (node (lf 1613893) (lf 7674728322658879438870) (lf 1613893) (lf 1613893)) (lf 132507192074449) (lf 6641512492847125954576)) (node (node (lf 10847144907794593103878) (lf 1071947981182058534) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886822541) (lf 891802890870849572) (lf 130305886822541) (lf 130305886822541)) (lf 210015244632126) (lf 123159664885846)))) (node (node (node (node (lf 1204359) (lf 1008923974879068190) (lf 1204359) (lf 1204359)) (node (lf 15637880969) (lf 138005084799024) (lf 15637880969) (lf 15637880969)) (node (lf 14430134419) (lf 140753863868464) (lf 14430134419) (lf 14430134419)) (lf 3326211)) (node (node (lf 10268778629) (lf 14362968150) (lf 10268778629) (lf 10268778629)) (node (lf 64325255864341) (lf 76974940848136) (lf 64325255864341) (lf 64325255864341)) (lf 1876131) (lf 3244369)) (node (node (lf 10035244958226898321416) (lf 738675560569667598) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4362575917) (lf 114358739402766) (lf 4362575917) (lf 4362575917)) (lf 16175145189) (lf 810742501865848876)) (node (node (lf 101715094462613) (lf 13288824902) (lf 101715094462613) (lf 101715094462613)) (node (lf 8486466154191170060422) (lf 134151559610406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16443662517) (lf 109960827043856))) (node (node (node (lf 4630683653) (lf 131955086950444) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 1130512371275055172) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430036119) (lf 1153049061915164752) (lf 14430036119) (lf 14430036119)) (lf 3424537)) (node (node (lf 9887652990688889487364) (lf 698140414741495816) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93694038668630720082395158) (lf 114358336749576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7315693637) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 1130538755930636302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243487) (lf 107762072190996) (lf 4228243487) (lf 4228243487)) (lf 132507057873069) (lf 131953073610798)) (node (node (lf 1302559) (lf 747687708499165220) (lf 1302559) (lf 1302559)) (node (lf 110514274869385) (lf 135252279214136) (lf 110514274869385) (lf 110514274869385)) (lf 16577650871) (lf 109961363914776))) (node (node (node (lf 4764803079) (lf 1008906384169156660) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060967) (lf 1044943975603830854) (lf 61026184060967) (lf 61026184060967)) (lf 1843401) (lf 3309863)) (node (node (lf 7527046280383705464964) (lf 1130484879725854732) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416639157) (lf 7674737322161552801800) (lf 12416639157) (lf 12416639157)) (lf 1892455) (lf 3539327)) (node (node (lf 7822230220957885309060) (lf 1130534358286712852) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1441187619047669808) (lf 114359276273686) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 140203907735727) (lf 131954818703432)) (node (node (lf 10773348923200854310916) (lf 91269867372582) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8560226109437932765320) (lf 135255500439656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2007225) (lf 123157383184436))) (node (node (node (lf 13356032135) (lf 16107618358) (lf 13356032135) (lf 13356032135)) (node (lf 35737416605713) (lf 1098992668690514000) (lf 35737416605713) (lf 35737416605713)) (lf 14967038111) (lf 3408193)) (node (node (lf 711647915559436422) (lf 936833944040112140) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1548459) (lf 127552744914956) (lf 1548459) (lf 1548459)) (lf 16040911047) (lf 810737553325326360)) (node (node (lf 100615985488007) (lf 936833944711200790) (lf 100615985488007) (lf 100615985488007)) (node (lf 117111747322053) (lf 11006246948) (lf 117111747322053) (lf 117111747322053)) (lf 1153054011731837160) (lf 116558702706704)) (node (node (lf 15503581351) (lf 1107976778201088038) (lf 15503581351) (lf 15503581351)) (node (lf 1062962225558880396) (lf 8560118002699601379364) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9445881521099734106334) (lf 1008901984646184990))))) (node (node (node (node (node (lf 90117) (lf 100066161770526) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 138001863180336) (lf 127005875364007) (lf 127005875364007)) (node (lf 184723389874192) (lf 1153049058962374692) (lf 184723389874192) (lf 184723389874192)) (lf 17249067249)) (node (node (lf 79791760533807327459983364) (lf 117660629778496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12148170899) (lf 1130534363923857512) (lf 12148170899) (lf 12148170899)) (lf 140752589668560) (lf 3195205)) (node (node (lf 1187857) (lf 1130534357749841932) (lf 1187857) (lf 1187857)) (node (lf 1564827) (lf 6789140486433576091660) (lf 1564827) (lf 1564827)) (lf 9076870068535266164902) (lf 98966986522676)) (node (node (lf 7896026202252887867526) (lf 1130538756467507222) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8412634141899923931268) (lf 127554355527716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1990771) (lf 918828891647606800))) (node (node (node (lf 1335443) (lf 95669054717996) (lf 1335443) (lf 1335443)) (node (lf 127555698213000) (lf 1130512370469748792) (lf 127555698213000) (lf 127555698213000)) (node (lf 134704470319301) (lf 7674737355146901635140) (lf 134704470319301) (lf 134704470319301)) (lf 3227913)) (node (node (lf 13490135177) (lf 139653010784382) (lf 13490135177) (lf 13490135177)) (node (lf 6936804533563976614036) (lf 8559955857719852957704) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1990891) (lf 3195235)) (node (node (lf 79724123619464) (lf 1130511268139532302) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953559197) (lf 6789140487533087719438) (lf 12953559197) (lf 12953559197)) (lf 1908937) (lf 900827139401121836)) (node (node (lf 12416393365) (lf 16846225512) (lf 12416393365) (lf 12416393365)) (node (lf 40136939708425) (lf 13959299120) (lf 40136939708425) (lf 40136939708425)) (lf 2023543) (lf 7379409281792660979736))) (node (node (node (lf 13221568645) (lf 1008905284254859310) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 1062957274601717828) (lf 130303739125925) (lf 130303739125925)) (lf 135804116066455) (lf 3490079)) (node (node (lf 86321394720901) (lf 882790748243132424) (lf 86321394720901) (lf 86321394720901)) (node (lf 7010591510958326464662) (lf 882780298319101960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15906709733) (lf 3277175)) (node (node (lf 99516339658901) (lf 1130493676355878932) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819292335) (lf 17181081620) (lf 12819292335) (lf 12819292335)) (lf 1080994218402152652) (lf 1144013272338382900)) (node (node (lf 999886538786652302) (lf 882795697320525860) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13490512009) (lf 135253084520516) (lf 13490512009) (lf 13490512009)) (lf 16577896681) (lf 16107372568))) (node (node (node (lf 4764917767) (lf 123158993993780) (lf 4764917767) (lf 4764917767)) (node (lf 131404458746023) (lf 1098987171132375110) (lf 131404458746023) (lf 131404458746023)) (lf 1827019) (lf 3211569)) (node (node (lf 25840603766799) (lf 738675560435449868) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515703) (lf 1153035862943596552) (lf 1515703) (lf 1515703)) (lf 7986864231) (lf 783715955024183312)) (node (node (lf 47832447000599) (lf 16845553686) (lf 47832447000599) (lf 47832447000599)) (node (lf 140750441906360) (lf 8560027923010472411158) (lf 140750441906360) (lf 140750441906360)) (lf 1144046262788374702) (lf 1736771)) (node (node (lf 12148056197) (lf 891803996086911014) (lf 12148056197) (lf 12148056197)) (node (lf 114912724082829) (lf 17181818990) (lf 114912724082829) (lf 114912724082829)) (lf 1153056760913526968) (lf 13423050824)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109961766567966) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637733541) (lf 138002668585008) (lf 15637733541) (lf 15637733541)) (node (lf 132505178546321) (lf 936849882931986480) (lf 132505178546321) (lf 132505178546321)) (lf 17248952513)) (node (node (lf 9740205143287027277828) (lf 116561924390984) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16308920467) (lf 1130534364192292972) (lf 16308920467) (lf 16308920467)) (lf 942187) (lf 3162439)) (node (node (lf 26939175854089) (lf 1130538755796418572) (lf 26939175854089) (lf 26939175854089)) (node (lf 2056371) (lf 81373390077966) (lf 2056371) (lf 2056371)) (lf 1621353597059760200) (lf 14228414620)) (node (node (lf 13745439023113) (lf 16845684774) (lf 13745439023113) (lf 13745439023113)) (node (lf 47833655336967) (lf 135250937036836) (lf 47833655336967) (lf 47833655336967)) (lf 16443662515) (lf 918829991159250960))) (node (node (node (lf 1409359877) (lf 1008905284120641580) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 1071957876786708536) (lf 11611234443) (lf 11611234443)) (node (lf 1098995421161226388) (lf 9076843027138708570180) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244301)) (node (node (lf 9597722763) (lf 139652339056726) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 7674521149379438624776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1990819) (lf 3309929)) (node (node (lf 114358941237384) (lf 1130517865209397262) (lf 114358941237384) (lf 114358941237384)) (node (lf 1564735) (lf 9002749776382260445198) (lf 1564735) (lf 1564735)) (lf 16040943819) (lf 13087637548)) (node (node (lf 1269907) (lf 16846274670) (lf 1269907) (lf 1269907)) (node (lf 57729796874309) (lf 2097200) (lf 57729796874309) (lf 57729796874309)) (lf 13798700558169410289718) (lf 6715425574329711493144))) (node (node (node (lf 11074183301) (lf 109962840309806) (lf 11074183301) (lf 11074183301)) (node (lf 846771849111306380) (lf 1130537660042870852) (lf 846771849111306380) (lf 846771849111306380)) (lf 1843415) (lf 3260709)) (node (node (lf 112710479126669) (lf 1062934733338279944) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651826838) (lf 7305739390291907379208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16443613413) (lf 3375485)) (node (node (lf 117108525670533) (lf 1130511268542185492) (lf 117108525670533) (lf 117108525670533)) (node (lf 17114325167) (lf 8560181044298291658772) (lf 17114325167) (lf 17114325167)) (lf 1957999) (lf 12886237248)) (node (node (lf 319523) (lf 1062939682415673380) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 135253218738246) (lf 114912455598217) (lf 114912455598217)) (lf 2105591) (lf 1008923974476415000))) (node (node (node (lf 11208302727) (lf 1008911881861595190) (lf 11208302727) (lf 11208302727)) (node (lf 1071952929991475342) (lf 140750777180230) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1728667) (lf 3178809)) (node (node (lf 96216999387275) (lf 137998104920076) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416622745) (lf 78074720927756) (lf 12416622745) (lf 12416622745)) (lf 7986798631) (lf 112163273441296)) (node (node (lf 84023517546404981246148614) (lf 85222217875478) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1630403) (lf 140747555078166) (lf 1630403) (lf 1630403)) (lf 141303419363565) (lf 17046986878)) (node (node (lf 1368103) (lf 1044926383417786406) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 7305658340891777351716) (lf 130306155323589) (lf 130306155323589)) (lf 208914994790460) (lf 14362574934)))) (node (node (node (node (lf 1335429) (lf 14228373534) (lf 1335429) (lf 1335429)) (node (lf 12416491657) (lf 138004547862576) (lf 12416491657) (lf 12416491657)) (node (lf 14430150867) (lf 140749836845104) (lf 14430150867) (lf 14430150867)) (lf 3187075)) (node (node (lf 84122371432581) (lf 16107765832) (lf 84122371432581) (lf 84122371432581)) (node (lf 64324987412517) (lf 1108016360619688046) (lf 64324987412517) (lf 64324987412517)) (lf 1925349) (lf 3293511)) (node (node (lf 44531361882121) (lf 1130485979371716622) (lf 44531361882121) (lf 44531361882121)) (node (lf 9224227824150015983770) (lf 90169483231246) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16175145191) (lf 810737553727979550)) (node (node (lf 1261038683667218452) (lf 16845832248) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1035945575462789314) (lf 108862791794726) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7852679221) (lf 7379562399781945344016))) (node (node (node (lf 2483134469) (lf 918844286689673260) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1130538758749208632) (lf 1417261) (lf 1417261)) (node (lf 14430134423) (lf 1153049061244076102) (lf 14430134423) (lf 14430134423)) (lf 3277077)) (node (node (lf 1155085) (lf 698134917183275016) (lf 1155085) (lf 1155085)) (node (lf 65424767508519) (lf 101164197019656) (lf 65424767508519) (lf 65424767508519)) (lf 7852597349) (lf 3244399)) (node (node (lf 14161191059) (lf 1130534357884059662) (lf 14161191059) (lf 14161191059)) (node (lf 8523358271) (lf 90169885884436) (lf 8523358271) (lf 8523358271)) (lf 7315693613) (lf 900827139535339566)) (node (node (lf 103364630364308) (lf 16846340214) (lf 103364630364308) (lf 103364630364308)) (node (lf 114912455614661) (lf 127555697705016) (lf 114912455614661) (lf 114912455614661)) (lf 17114783959) (lf 100065759117336))) (node (node (node (lf 1006706695) (lf 15033810990) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763625100) (lf 140754334285892) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1843413) (lf 3211559)) (node (node (lf 112711552966797) (lf 698136016963354636) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737953558553) (lf 7674728314962298044424) (lf 35737953558553) (lf 35737953558553)) (lf 16443547813) (lf 3383707)) (node (node (lf 7822230220957885309074) (lf 1130517865612050452) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11806208975238779568176) (lf 101165136543766) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 132507192090799) (lf 13423108168)) (node (node (lf 1466531) (lf 1098968479434702884) (lf 1466531) (lf 1466531)) (node (lf 14027399305) (lf 135253889826896) (lf 14027399305) (lf 14027399305)) (lf 2105589) (lf 810742501396086828))) (node (node (node (lf 13355835527) (lf 123158994010166) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622125) (lf 1062963871671484496) (lf 35737416622125) (lf 35737416622125)) (lf 17114603743) (lf 3506491)) (node (node (lf 96217938911371) (lf 1130511268005314572) (lf 96217938911371) (lf 96217938911371)) (node (lf 1414164371881738282) (lf 9395634188) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 15638257863) (lf 131952335257616)) (node (node (lf 100615985504407) (lf 1130511268676403222) (lf 100615985504407) (lf 100615985504407)) (node (lf 11953940559313576148996) (lf 8560172038198548529174) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 141303419363537) (lf 6715299469142098378768)) (node (node (lf 10847144912192639614982) (lf 1130534359494672422) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062963875027697860) (lf 1044925280483147812) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1720444884563640382) (lf 16107962524)))) (node (node (node (node (lf 1335431) (lf 1080981568916996126) (lf 1335431) (lf 1335431)) (node (lf 101166211170440) (lf 135250333057072) (lf 101166211170440) (lf 101166211170440)) (node (lf 16309182611) (lf 140753998102576) (lf 16309182611) (lf 16309182611)) (lf 3350935)) (node (node (lf 13490004101) (lf 1835212) (lf 13490004101) (lf 13490004101)) (node (lf 64324987297813) (lf 78074452492296) (lf 64324987297813) (lf 64324987297813)) (lf 1925351) (lf 3293521)) (node (node (lf 79724190736521) (lf 747682759824424974) (lf 79724190736521) (lf 79724190736521)) (node (lf 532541) (lf 134149948997646) (lf 532541) (lf 532541)) (lf 1908965) (lf 810742495423397932)) (node (node (lf 10268893333) (lf 16845946950) (lf 10268893333) (lf 10268893333)) (node (lf 1035945575395639430) (lf 135251071254566) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16443547861) (lf 1080973871395962896))) (node (node (node (lf 4630814725) (lf 117659287601196) (lf 4630814725) (lf 4630814725)) (node (lf 33538124849165) (lf 936856485035114564) (lf 33538124849165) (lf 33538124849165)) (node (lf 16577650839) (lf 1153051262549065832) (lf 16577650839) (lf 16577650839)) (lf 3359007)) (node (node (lf 86321394720907) (lf 10402988040) (lf 86321394720907) (lf 86321394720907)) (node (lf 93696104730989123407855638) (lf 127552476479496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7315693605) (lf 3195253)) (node (node (lf 1220629) (lf 1130485979774369812) (lf 1220629) (lf 1220629)) (node (lf 8523341871) (lf 108861583835156) (lf 8523341871) (lf 8523341871)) (lf 130307900154029) (lf 819754099167117364)) (node (node (lf 157234323775510) (lf 90170355744804) (lf 157234323775510) (lf 157234323775510)) (node (lf 14027399367) (lf 17181376568) (lf 14027399367) (lf 14027399367)) (lf 140204310421719) (lf 1080973871932833816))) (node (node (node (lf 1543626759) (lf 1080963978207084596) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060943) (lf 1130531063107223622) (lf 61026184060943) (lf 61026184060943)) (lf 1843353) (lf 3326247)) (node (node (lf 7527046286980976582794) (lf 698140415009931276) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416639157) (lf 8560181037701221892104) (lf 12416639157) (lf 12416639157)) (lf 7449944167) (lf 89620667826192)) (node (node (lf 1237015) (lf 1098963531162615828) (lf 1237015) (lf 1237015)) (node (lf 1441187618913452080) (lf 127553416003606) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 140203773485231) (lf 1671331)) (node (node (lf 10773348927598900822020) (lf 137999849750566) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15772262603) (lf 17181769832) (lf 15772262603) (lf 15772262603)) (lf 2105577) (lf 963870386285101110))) (node (node (node (lf 7305658333200028598407) (lf 1008923976489680950) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1369121227842879504) (lf 1130537660848177232) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 17114587295) (lf 3440961)) (node (node (lf 783705509597364358) (lf 1044920335097200652) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1548443) (lf 129751768203276) (lf 1548443) (lf 1548443)) (lf 16040911015) (lf 131952335323160)) (node (node (lf 118208171532423) (lf 1044920335768289302) (lf 118208171532423) (lf 118208171532423)) (node (lf 125908377247941) (lf 101166076067876) (lf 125908377247941) (lf 125908377247941)) (lf 1085498367919587536) (lf 131951865495568)) (node (node (lf 12282290311) (lf 1130538757541249062) (lf 12282290311) (lf 12282290311)) (node (lf 1062963875027648652) (lf 8707691955289546227748) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 9445881521099734106302) (lf 7379508364282998194206))))) (node (node (node (node (node (lf 90119) (lf 1008906382692761630) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 108862053597232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132506252353741) (lf 828753594659766310) (lf 132506252353741) (lf 132506252353741)) (lf 17249067233)) (node (node (lf 9740205138888510980100) (lf 15033958464) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16308936883) (lf 1099005862830047336) (lf 16308936883) (lf 16308936883)) (lf 843877) (lf 3227973)) (node (node (lf 9346855575561) (lf 1098963530625744908) (lf 9346855575561) (lf 9346855575561)) (node (lf 2056383) (lf 7674584201973245181964) (lf 2056383) (lf 2056383)) (lf 1908841) (lf 105564056289344)) (node (node (lf 7896026205551489900678) (lf 11007123492) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8412670170696942895236) (lf 129753378816036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7986913395) (lf 1008900884195016720))) (node (node (node (lf 7158066364012550996100) (lf 1008901985585709100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127555698196616) (lf 1130517868027969592) (lf 127555698196616) (lf 127555698196616)) (node (lf 16443416773) (lf 8560181070686570725444) (lf 16443416773) (lf 16443416773)) (lf 3293449)) (node (node (lf 7379382255801213173892) (lf 1835220) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 9002857885867424759972) (lf 82472499068936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1925315) (lf 3178857)) (node (node (lf 936828446616682632) (lf 891797947900542990) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12685058221) (lf 7231862345302922264590) (lf 12685058221) (lf 12685058221)) (lf 7449976939) (lf 112161730093100)) (node (node (lf 12416393353) (lf 15838961772) (lf 12416393353) (lf 12416393353)) (node (lf 57729796874311) (lf 15838576688) (lf 57729796874311) (lf 57729796874311)) (lf 69826975260759) (lf 86871619387416))) (node (node (node (lf 10000375941) (lf 7379517380278345973806) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 1071964473856475204) (lf 103915460010125) (lf 103915460010125)) (lf 9076798001593970114710) (lf 3178789)) (node (node (lf 95117487743109) (lf 891797947497889800) (lf 95117487743109) (lf 95117487743109)) (node (lf 9076653869361651925158) (lf 891787497708060680) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16443580645) (lf 3449251)) (node (node (lf 117108525703317) (lf 1130494775867523092) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819292319) (lf 140747420860436) (lf 12819292319) (lf 12819292319)) (lf 1080994218402152620) (lf 900827140072210486)) (node (node (lf 999903581552459926) (lf 891802896575283236) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128106595147913) (lf 17181474884) (lf 128106595147913) (lf 128106595147913)) (lf 2023669) (lf 139648178307096))) (node (node (node (lf 4765048839) (lf 15033860148) (lf 4765048839) (lf 4765048839)) (node (lf 131403384938639) (lf 1130537660177088582) (lf 131403384938639) (lf 131403384938639)) (lf 2056415) (lf 3244337)) (node (node (lf 81604190059559036492267526) (lf 1130493675819008012) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12953526453) (lf 9076842994153359736840) (lf 12953526453) (lf 12953526453)) (lf 7449927751) (lf 819744752043212816)) (node (node (lf 30238650327059) (lf 738675561106538518) (lf 30238650327059) (lf 30238650327059)) (node (lf 565315) (lf 747680004737122326) (lf 565315) (lf 565315)) (lf 1144046262788341934) (lf 1835171)) (node (node (lf 15369412773) (lf 1130512369261789222) (lf 15369412773) (lf 15369412773)) (node (lf 130305886871749) (lf 135256305746036) (lf 130305886871749) (lf 130305886871749)) (lf 2089211) (lf 123158725361736)))) (node (node (node (node (lf 1106053) (lf 7896107270340352737310) (lf 1106053) (lf 1106053)) (node (lf 12416508041) (lf 127553751547952) (lf 12416508041) (lf 12416508041)) (node (lf 132506252353681) (lf 1044936275599491120) (lf 132506252353681) (lf 132506252353681)) (lf 17248821441)) (node (node (lf 84122371432583) (lf 14228717640) (lf 84122371432583) (lf 84122371432583)) (node (lf 1482805) (lf 1099008061853302892) (lf 1482805) (lf 1482805)) (lf 942115) (lf 3211591)) (node (node (lf 44531361898505) (lf 140747891376140) (lf 44531361898505) (lf 44531361898505)) (node (lf 1400987) (lf 6051198666989325418510) (lf 1400987) (lf 1400987)) (lf 197919140266056) (lf 16107462812)) (node (node (lf 31337759301653) (lf 1269808) (lf 31337759301653) (lf 31337759301653)) (node (lf 12027736542807803314182) (lf 17181212708) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16577880275) (lf 95667175669776))) (node (node (node (lf 2483101701) (lf 1080962878158569516) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 1130534360702631992) (lf 15772000427) (lf 15772000427)) (node (lf 1761367) (lf 1153056757691367492) (lf 1761367) (lf 1761367)) (lf 3162383)) (node (node (lf 13624254603) (lf 1966304) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 8559964864919107715080) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8929278100447367282850) (lf 3342697)) (node (node (lf 114358941221000) (lf 1044920335231418382) (lf 114358941221000) (lf 114358941221000)) (node (lf 4362592311) (lf 9076536752677232869390) (lf 4362592311) (lf 4362592311)) (lf 9224444023324234301610) (lf 131952939393068)) (node (node (lf 1269899) (lf 16375832692) (lf 1269899) (lf 1269899)) (node (lf 44535120437257) (lf 107764488110136) (lf 44535120437257) (lf 44535120437257)) (lf 17114783987) (lf 98966247473176))) (node (node (node (lf 13221666949) (lf 1080973873409228846) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763674276) (lf 1107993270875504708) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 15101255833) (lf 3309861)) (node (node (lf 112711552868493) (lf 1071941932593037320) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515577) (lf 7674674271766769500168) (lf 1515577) (lf 1515577)) (lf 15906676933) (lf 3391869)) (node (node (lf 117110136348821) (lf 891797948303196180) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325151) (lf 8560226080294565445652) (lf 17114325151) (lf 17114325151)) (lf 69826438291503) (lf 131954281570368)) (node (node (lf 1351843) (lf 1130533259848810532) (lf 1351843) (lf 1351843)) (node (lf 15638012101) (lf 17181491270) (lf 15638012101) (lf 15638012101)) (lf 2023657) (lf 1144037460855996440))) (node (node (node (lf 13355786375) (lf 109963377180726) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260750) (lf 140754334302278) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 2056395) (lf 3211577)) (node (node (lf 87420906365063) (lf 828747552983023628) (lf 87420906365063) (lf 87420906365063)) (node (lf 1581241) (lf 6051171644292049518604) (lf 1581241) (lf 1581241)) (lf 6912794663) (lf 10939924496)) (node (node (lf 87421443301523) (lf 137998776008726) (lf 87421443301523) (lf 87421443301523)) (node (lf 1663171) (lf 7305739397988488773654) (lf 1663171) (lf 1663171)) (lf 132507192107217) (lf 16107962531)) (node (node (lf 10846928735012479320070) (lf 1130531060959739942) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724033677) (lf 8560036937906308562980) (lf 114912724033677) (lf 114912724033677)) (lf 2089087) (lf 1835164)))) (node (node (node (node (lf 1597573) (lf 117658348077086) (lf 1597573) (lf 1597573)) (node (lf 15637880997) (lf 130852286480432) (lf 15637880997) (lf 15637880997)) (node (lf 16309199059) (lf 140750642249776) (lf 16309199059) (lf 16309199059)) (lf 3195139)) (node (node (lf 9731907717) (lf 139651399532616) (lf 9731907717) (lf 9731907717)) (node (lf 31339638464533) (lf 1130538762373087342) (lf 31339638464533) (lf 31339638464533)) (lf 1990885) (lf 3342663)) (node (node (lf 44533509398541) (lf 10403037198) (lf 44533509398541) (lf 44533509398541)) (node (lf 1548349) (lf 9529851918) (lf 1548349) (lf 1548349)) (lf 1908967) (lf 10940039198)) (node (node (lf 1261038683667218440) (lf 13154607172) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 963880284776317062) (lf 114360350015526) (lf 963880284776317062) (lf 963880284776317062)) (lf 1675403390463279156) (lf 1008911879311458320))) (node (node (node (lf 4630618117) (lf 109962706092076) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 140749837656120) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967038151) (lf 1153056757825585222) (lf 14967038151) (lf 14967038151)) (lf 3162391)) (node (node (lf 24740152582149) (lf 698136016694919176) (lf 24740152582149) (lf 24740152582149)) (node (lf 65424767508503) (lf 107761266884616) (lf 65424767508503) (lf 65424767508503)) (lf 7047258181) (lf 3285391)) (node (node (lf 12013723795) (lf 1098963530759962638) (lf 12013723795) (lf 12013723795)) (node (lf 4228309023) (lf 9932505108) (lf 4228309023) (lf 4228309023)) (lf 1639370194860933164) (lf 11678277678)) (node (node (lf 103364630364300) (lf 2097307) (lf 103364630364300) (lf 103364630364300)) (node (lf 13490512069) (lf 129754720993336) (lf 13490512069) (lf 13490512069)) (lf 17114783927) (lf 1008906382290108440))) (node (node (node (lf 1543577607) (lf 1144037462332391470) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 936857584546742342) (lf 1433647) (lf 1433647)) (lf 1745097) (lf 3227943)) (node (node (lf 6346382602072256233604) (lf 1130481581190922252) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737953542169) (lf 8560172030501967134728) (lf 35737953542169) (lf 35737953542169)) (lf 15369543845) (lf 3441023)) (node (node (lf 7822230218758660702340) (lf 1044920335634071572) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1441187619047702584) (lf 107762206408726) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 140203907735783) (lf 13423370312)) (node (node (lf 1351717) (lf 1130537657895387172) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 17181573200) (lf 128107132035209) (lf 128107132035209)) (lf 17248985273) (lf 112161730035756))) (node (node (node (lf 11208417415) (lf 117659958689846) (lf 11208417415) (lf 11208417415)) (node (lf 26941189365777) (lf 1071971070926241872) (lf 26941189365777) (lf 26941189365777)) (lf 15101321375) (lf 3350935)) (node (node (lf 96217938911367) (lf 891797947766325260) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564861) (lf 101164465455116) (lf 1564861) (lf 1564861)) (lf 15638257831) (lf 131954482741264)) (node (node (lf 100615985488019) (lf 891797948437413910) (lf 100615985488019) (lf 100615985488019)) (node (lf 11953940559313576148996) (lf 8560226081394077073430) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132507057856721) (lf 83572547584016)) (node (node (lf 12282355879) (lf 1098969578946330662) (lf 12282355879) (lf 12282355879)) (node (lf 936861435992506508) (lf 140748494602276) (lf 936861435992506508) (lf 936861435992506508)) (lf 141304358953199) (lf 139653010391166)))) (node (node (node (node (lf 1597575) (lf 9371909846634584522782) (lf 1597575) (lf 1597575)) (node (lf 127555698213028) (lf 138005219033136) (lf 127555698213028) (lf 127555698213028)) (node (lf 8929188018558074372242) (lf 7674728341350577111096) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3547567)) (node (node (lf 10268844169) (lf 1966284) (lf 10268844169) (lf 10268844169)) (node (lf 101716973625493) (lf 81372987424776) (lf 101716973625493) (lf 101716973625493)) (lf 1990887) (lf 3318163)) (node (node (lf 114908697059469) (lf 1130494775464869902) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094074925) (lf 135249460641806) (lf 4094074925) (lf 4094074925)) (lf 16175145161) (lf 819749701120606252)) (node (node (lf 101715094462601) (lf 13959913552) (lf 101715094462601) (lf 101715094462601)) (node (lf 1646665) (lf 17181229094) (lf 1646665) (lf 1646665)) (lf 16443547829) (lf 117657408552976))) (node (node (node (lf 9463472261) (lf 15033794604) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 1130517868833275972) (lf 59926403915789) (lf 59926403915789)) (lf 118211661586583) (lf 3408159)) (node (node (lf 95117487743115) (lf 16845438984) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015777091751) (lf 134149546344456) (lf 105015777091751) (lf 105015777091751)) (lf 7852564549) (lf 3342709)) (node (node (lf 10182836929063844724740) (lf 10403086356) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8523341855) (lf 127553281785876) (lf 8523341855) (lf 8523341855)) (lf 132507057823949) (lf 864790095440904244)) (node (node (lf 157234323775502) (lf 137999715532836) (lf 157234323775502) (lf 157234323775502)) (node (lf 128107132035271) (lf 108864805060676) (lf 128107132035271) (lf 128107132035271)) (lf 140204310421687) (lf 13691453464))) (node (node (node (lf 2617368583) (lf 1008911881727377460) (lf 2617368583) (lf 2617368583)) (node (lf 25841409253391) (lf 1062958374113345606) (lf 25841409253391) (lf 25841409253391)) (lf 1646745) (lf 3375405)) (node (node (lf 7527046286980775231620) (lf 1130485979237498892) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953526455) (lf 1153030365385375752) (lf 12953526455) (lf 12953526455)) (lf 7986815079) (lf 107212853870608)) (node (node (lf 17044108140563) (lf 1130537656821645332) (lf 17044108140563) (lf 17044108140563)) (node (lf 106115624304824) (lf 135249997512726) (lf 106115624304824) (lf 106115624304824)) (lf 140203773452463) (lf 1671363)) (node (node (lf 12148121765) (lf 1130504672680280102) (lf 12148121765) (lf 12148121765)) (node (lf 13758980235) (lf 135255768875116) (lf 13758980235) (lf 13758980235)) (lf 17248886969) (lf 123157517402166))) (node (node (node (lf 1122313) (lf 1080981570527608886) (lf 1122313) (lf 1122313)) (node (lf 1369129474381414416) (lf 1130538760359821392) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 15101321425) (lf 3473729)) (node (node (lf 783713206245908618) (lf 1062934733606715404) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 2056381) (lf 134149814779916) (lf 2056381) (lf 2056381)) (lf 16577781959) (lf 89620802142238)) (node (node (lf 6715326495144419672198) (lf 1130531059885998102) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 117111747289221) (lf 107763145932836) (lf 117111747289221) (lf 117111747289221)) (lf 1153054011731837136) (lf 6346391609265000529936)) (node (node (lf 15503646887) (lf 140754334040102) (lf 15503646887) (lf 15503646887)) (node (lf 22549241928) (lf 7305793448880598712356) (lf 22549241928) (lf 22549241928)) (lf 9445881521099733975230) (lf 1008905283181117470))))) (node (node (node (node (node (lf 548871) (lf 1080963976730689566) (lf 548871) (lf 548871)) (node (lf 12416508069) (lf 138001997414448) (lf 12416508069) (lf 12416508069)) (node (lf 123709085556881) (lf 1107976775717486630) (lf 123709085556881) (lf 123709085556881)) (lf 141304358904033)) (node (node (lf 9740205143286557491204) (lf 1144037463540351040) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12282388627) (lf 1108013062084804712) (lf 12282388627) (lf 12282388627)) (lf 876647) (lf 3293509)) (node (node (lf 26939175854093) (lf 1130537656284774412) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466539) (lf 828739301008605196) (lf 1466539) (lf 1466539)) (lf 197919140266084) (lf 13691805852)) (node (node (lf 7896026205551422750854) (lf 16845668388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8412670172895966150788) (lf 130852890460196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577896691) (lf 6715398548333900709904))) (node (node (node (lf 1089541) (lf 7379508371979579588652) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 1130531062167699512) (lf 3154485291) (lf 3154485291)) (node (lf 14295802005) (lf 8560226106682844512324) (lf 14295802005) (lf 14295802005)) (lf 3326217)) (node (node (lf 1138699) (lf 15034138710) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424759956) (lf 7231799291609604079624) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1925283) (lf 3211625)) (node (node (lf 936828446616682632) (lf 1130512367651176462) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12685058205) (lf 7305649321597894688782) (lf 12685058205) (lf 12685058205)) (lf 16040960235) (lf 112163273670700)) (node (node (lf 1286299) (lf 16846258284) (lf 1286299) (lf 1286299)) (node (lf 44535120453641) (lf 16375513136) (lf 44535120453641) (lf 44535120453641)) (lf 69826975162455) (lf 7379481339386699038744))) (node (node (node (lf 11074117765) (lf 1008906383766503470) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 1130534361507938372) (lf 130304812884133) (lf 130304812884133)) (lf 15101255893) (lf 3195173)) (node (node (lf 112709673787525) (lf 936833943771676680) (lf 112709673787525) (lf 112709673787525)) (node (lf 9076653869361651925142) (lf 1044909887320358920) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15638241477) (lf 3187075)) (node (node (lf 117110136316053) (lf 1130504671472320532) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325175) (lf 7674674278363839266836) (lf 17114325175) (lf 17114325175)) (lf 8855504637150434525356) (lf 131953610481718)) (node (node (lf 999903581552459918) (lf 1130512369127571492) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14027399365) (lf 114362497499206) (lf 14027399365) (lf 14027399365)) (lf 16577896633) (lf 123159530635288))) (node (node (node (lf 9597689991) (lf 16107601972) (lf 9597689991) (lf 9597689991)) (node (lf 855780147877691534) (lf 1107994370387132486) (lf 855780147877691534) (lf 855780147877691534)) (lf 1826971) (lf 3309873)) (node (node (lf 9961448974183116652550) (lf 747682759690207244) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12953526453) (lf 1153049057083326472) (lf 12953526453) (lf 12953526453)) (lf 7449927719) (lf 900809545336029200)) (node (node (lf 47830836371475) (lf 747682760361295894) (lf 47830836371475) (lf 47830836371475)) (node (lf 581699) (lf 828744798566744086) (lf 581699) (lf 581699)) (lf 1144045712696983726) (lf 1835075)) (node (node (lf 125906229502117) (lf 936839992360697894) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713566560397) (lf 17181868148) (lf 112713566560397) (lf 112713566560397)) (lf 2056435) (lf 1144024266984898632)))) (node (node (node (node (lf 1138821) (lf 963882481047224350) (lf 1138821) (lf 1138821)) (node (lf 15637880999) (lf 138004279394352) (lf 15637880999) (lf 15637880999)) (node (lf 1080978823225868432) (lf 1062950674377408560) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1157564758318907584)) (node (node (lf 9731907719) (lf 117661166649416) (lf 9731907719) (lf 9731907719)) (node (lf 31339638579237) (lf 1130537662727225452) (lf 31339638579237) (lf 31339638579237)) (lf 106994141370981130044981282) (lf 3227975)) (node (node (lf 44533509398543) (lf 698139315632504846) (lf 44533509398543) (lf 44533509398543)) (node (lf 2056363) (lf 82472901722126) (lf 2056363) (lf 2056363)) (lf 197919140249672) (lf 139648916750462)) (node (node (lf 31337759301641) (lf 2056240) (lf 31337759301641) (lf 31337759301641)) (node (lf 98531217821732469624815622) (lf 11140464678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9224480056519836713138) (lf 1008901983706660880))) (node (node (node (lf 4630585349) (lf 9371756731943835041836) (lf 4630585349) (lf 4630585349)) (node (lf 11745452171) (lf 1098979474550980664) (lf 11745452171) (lf 11745452171)) (node (lf 65426780905495) (lf 8560226107782356140102) (lf 65426780905495) (lf 65426780905495)) (lf 3244303)) (node (node (lf 13624270987) (lf 17047486590) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 90169080578056) (lf 1499191) (lf 1499191)) (lf 1876069) (lf 3195245)) (node (node (lf 1543675923) (lf 1062934733740933134) (lf 1543675923) (lf 1543675923)) (node (lf 4362592303) (lf 82473304375316) (lf 4362592303) (lf 4362592303)) (lf 1941613) (lf 810743601377476654)) (node (node (lf 103914386137229) (lf 16846323828) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259970569) (lf 108863999754296) (lf 57729259970569) (lf 57729259970569)) (lf 16577880247) (lf 7896017195049270280216))) (node (node (node (lf 13221798021) (lf 123158993944622) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 1130538759554515012) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1761481) (lf 3326245)) (node (node (lf 95118293049477) (lf 1107970729612066824) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737953558581) (lf 8560117987306438590472) (lf 35737953558581) (lf 35737953558581)) (lf 15906676901) (lf 3416479)) (node (node (lf 6641530511650192507012) (lf 1130512368053829652) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1581121) (lf 90170020102166) (lf 1581121) (lf 1581121)) (lf 1648378493627318318) (lf 112163609403464)) (node (node (lf 1368227) (lf 1071946881670430756) (lf 1368227) (lf 1368227)) (node (lf 13490495625) (lf 127557308317776) (lf 13490495625) (lf 13490495625)) (lf 2023609) (lf 900806797362266142))) (node (node (node (lf 10134610055) (lf 7896107283534492270646) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 1044949473161969744) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1663131) (lf 3359035)) (node (node (lf 96216999387271) (lf 1130504670935449612) (lf 96216999387271) (lf 96216999387271)) (node (lf 1515673) (lf 90169349013516) (lf 1515673) (lf 1515673)) (lf 16040927463) (lf 13087408144)) (node (node (lf 100615582834835) (lf 1130504671606538262) (lf 100615582834835) (lf 100615582834835)) (node (lf 1728707) (lf 7674674279463350894614) (lf 1728707) (lf 1728707)) (lf 141303419363561) (lf 16107962563)) (node (node (lf 10847144912193109418018) (lf 1062940781927301158) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130306155323533) (lf 828752495148138532) (lf 130306155323533) (lf 130306155323533)) (lf 210015244697662) (lf 16107864220)))) (node (node (node (node (lf 1138823) (lf 15033679902) (lf 1138823) (lf 1138823)) (node (lf 15637717129) (lf 134150821412912) (lf 15637717129) (lf 15637717129)) (node (lf 14295916691) (lf 140753058463792) (lf 14295916691) (lf 14295916691)) (lf 3219847)) (node (node (lf 110510650499205) (lf 1080981571735568456) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325255864357) (lf 1130538762775740532) (lf 64325255864357) (lf 64325255864357)) (lf 1876163) (lf 3178833)) (node (node (lf 44533509398537) (lf 16845488142) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362575925) (lf 101164599672846) (lf 4362575925) (lf 4362575925)) (lf 16175145189) (lf 783720904101576748)) (node (node (lf 84122774184073) (lf 16845930564) (lf 84122774184073) (lf 84122774184073)) (node (lf 1035937878814244998) (lf 127554489745446) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16443662549) (lf 918844284810625040))) (node (node (node (lf 2483200005) (lf 1080973873275011116) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 891820488761327684) (lf 59926672416805) (lf 59926672416805)) (node (lf 16577650887) (lf 9076843033735778336848) (lf 16577650887) (lf 16577650887)) (lf 3277079)) (node (node (lf 9887652990688889487364) (lf 698139315229851656) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 65424633159703) (lf 108860778528776) (lf 65424633159703) (lf 65424633159703)) (lf 7047258149) (lf 3342703)) (node (node (lf 14161207443) (lf 1107970730014720014) (lf 14161207443) (lf 14161207443)) (node (lf 8523341879) (lf 101165002326036) (lf 8523341879) (lf 8523341879)) (lf 132507057873101) (lf 13087653934)) (node (node (lf 846763051944411276) (lf 2097403) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 128106595147973) (lf 134152767569976) (lf 128106595147973) (lf 128106595147973)) (lf 16577781943) (lf 1008911879848329240))) (node (node (node (lf 2617319431) (lf 7896026217641687826484) (lf 2617319431) (lf 2617319431)) (node (lf 26941189316623) (lf 1130517868967493702) (lf 26941189316623) (lf 26941189316623)) (lf 1745049) (lf 3260711)) (node (node (lf 7526974222789667537028) (lf 698139315498287116) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1405154423445291032) (lf 9076680864566774104072) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 9003074085041038983332) (lf 3506559)) (node (node (lf 7822230220957683957892) (lf 1071941933398343700) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1441187619047702576) (lf 108861718052886) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 132507192058031) (lf 116561655652424)) (node (node (lf 10773348927599370608674) (lf 140748495478820) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15638012041) (lf 130857453863016) (lf 15638012041) (lf 15638012041)) (lf 2007273) (lf 131953073553454))) (node (node (node (lf 13355901063) (lf 15033876534) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622097) (lf 1130534362313244752) (lf 35737416622097) (lf 35737416622097)) (lf 17114587351) (lf 3375425)) (node (node (lf 6420178585566483398790) (lf 1130512367516958732) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548467) (lf 114358605185036) (lf 1548467) (lf 1548467)) (lf 16577847527) (lf 774708756306296856)) (node (node (lf 118208171532435) (lf 1130512368188047382) (lf 118208171532435) (lf 118208171532435)) (node (lf 1459221259480481796) (lf 91270471270436) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 141303419347153) (lf 774704907478728720)) (node (node (lf 11745419399) (lf 1130537658029604902) (lf 11745419399) (lf 11745419399)) (node (lf 1062963875027697804) (lf 7305739405685070168100) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 140203773386943) (lf 1008900885134540830)))) (node (node (node (node (lf 1204363) (lf 6641611587432091074604) (lf 1204363) (lf 1204363)) (node (lf 127554490237064) (lf 882806692436803640) (lf 127554490237064) (lf 127554490237064)) (node (lf 14295916741) (lf 8560172056890246201400) (lf 14295916741) (lf 14295916741)) (lf 3178761)) (node (node (lf 110511187435657) (lf 15034122444) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702591025317) (lf 7305577260705321746440) (lf 134702591025317) (lf 134702591025317)) (lf 1892547) (lf 3514795)) (node (node (lf 114908697059465) (lf 85221681004558) (lf 114908697059465) (lf 114908697059465)) (node (lf 499757) (lf 17181032462) (lf 499757) (lf 499757)) (lf 1974505) (lf 864785697394393132)) (node (node (lf 10268893321) (lf 16846028880) (lf 10268893321) (lf 10268893321)) (node (lf 44535120453701) (lf 12348489776) (lf 44535120453701) (lf 44535120453701)) (lf 16443416757) (lf 15033565200))) (node (node (node (lf 10000343173) (lf 16107536428) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651620) (lf 1044942876092203076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 135804116164759) (lf 3440927)) (node (node (lf 95118293049483) (lf 738675560167014408) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717107859607) (lf 135249057988616) (lf 101717107859607) (lf 101717107859607)) (lf 7852564517) (lf 3162487)) (node (node (lf 99516339626131) (lf 16845537300) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953575607) (lf 134150351650836) (lf 12953575607) (lf 12953575607)) (lf 132507057823917) (lf 12080930868)) (node (node (lf 122606218043535) (lf 828752501791981604) (lf 122606218043535) (lf 122606218043535)) (node (lf 114912455614601) (lf 114362363281476) (lf 114912455614601) (lf 114912455614601)) (lf 140204310323415) (lf 117657945423896))) (node (node (node (lf 4764852231) (lf 109963242962996) (lf 4764852231) (lf 4764852231)) (node (lf 34637770711055) (lf 1071965573368102982) (lf 34637770711055) (lf 34637770711055)) (lf 1008923978503880856) (lf 3391789)) (node (node (lf 7527046286980976582788) (lf 10403020812) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12953526455) (lf 8560226073697495678984) (lf 12953526455) (lf 12953526455)) (lf 7047274567) (lf 774708755769425936)) (node (node (lf 30238650343447) (lf 1130538756333289492) (lf 30238650343447) (lf 30238650343447)) (node (lf 1153027620231151800) (lf 17181098006) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1144046262788374758) (lf 14228750499)) (node (node (lf 11611185285) (lf 882796796832153638) (lf 11611185285) (lf 11611185285)) (node (lf 1053954476615417994) (lf 17181802604) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 2105529) (lf 123158188490816))) (node (node (node (lf 40133852274697) (lf 109964048269376) (lf 40133852274697) (lf 40133852274697)) (node (lf 3691421747) (lf 1062977065811017832) (lf 3691421747) (lf 3691421747)) (lf 17248821471) (lf 3522881)) (node (node (lf 783713206245908614) (lf 1130533258238197772) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1564851) (lf 135249326424076) (lf 1564851) (lf 1564851)) (lf 16577781927) (lf 94568940011564)) (node (node (lf 7895918115861830975622) (lf 1130534358420930582) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8412670172896167502018) (lf 108862657576996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1153054011731804368) (lf 6420241635954756255760)) (node (node (lf 15503515783) (lf 138001057775664) (lf 15503515783) (lf 15503515783)) (node (lf 184723389874192) (lf 8560172045895129923620) (lf 184723389874192) (lf 184723389874192)) (lf 9445881521099197104318) (lf 7379517371482252951582))))))
set_option maxRecDepth 524288 in
private def p21361 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35761b5807708860e6267ec06119f90e5e279836b00da0e5a2a7c5250a9d1abe36486ae8cd70acc33584ea8c5b1b1c31646b38d821aca6a3c2390972351a6adc01f02011ade2a7865b0cea1ada1e6c4c707991af632d85950cea1af26acc60708e6120a369c23901710f3621383cc8cdf1b4c33782f29a5f072c6974d578986149c2b485469aab128c2b04d53856234ca6a8c1a1007e02926a7c523014935361b584f3078a0e5a6a5c5b905911dc614c8770870b0da41c24661871a18be073862f0d1d194633086508c6b1b1c31a4d49856207ca69ec369009234f2275c1cb09d5351e29285349a8b04bc0b54d0589e60dac1e08d049a87127c25080249a83095407d4ba1974203e269fc367056e13a46998d219a421a4a69ec3f1070532661f3847089e30dac27883c1193134ee272838c9a7316b425646a38ad234da247c6c90d46123a66cc6c70d7d13ae2758cd88117149c2a3408981120004045437586ca00bc1ba4d378a4e15820ccc199172934d62b484ef0ac10f361b483cc998f15a42b04683998e1a0a1e6c04d079934ce0e584ed03e50f361e68384999f072c0c782b1199e0222698c42706c534be12b81f09a5b09540804d2b8d2634840f84d29869a11ec0ac46ad8d5a196a693c2b1053219ac67f4d25884e0542691cc690d19348634e86589a3f12c42854d1d8c4e19d434a838c9a3713dc2e084a30acd346665986a49a2f09640f84cb786d60ee465b4d1580f231d2689c58709a212b2688c4d1084a32e233fc3690cfd343e15b8cfe8d5b19d43568506960b00b40148b0489d313a4217838e9a1b33d402c86ab010e189634e8624859713f4036839885930b2417f82ca9a1700f408d8c4a992707246494cff839633fa684c1cb056607cc65f850c9a0f15842b386030bf918be360862e9a0b10e41cc4d03802200340be4d01801a05fa67fc4e100c207ca1c9c36b072533f60e5812f031a0ac40f9816b0cae18de35a8636855b01cc1cb42a9855a0bdc1544185886e0e4a0c0c1850032060264dc5b5193533ee5f38b8d05362d0a55eca9d157a0a6c5574cf9803e03046234cf7836204c46234cf589be142a679c4d503d133c605580d499df0d0c1614ced89560092675c6750d5933a6285868b8d4a1b1c345838c83b30724019823d03b1339e0a682a699cb02ac07d4c4b8156036236ac1a9189611c2362c2ed06c10aee15d86d50cd31b1433441b5834e06d2671c0ab01ad33860d681a701ad105620a858e99bf1a9c35dc6c90d75337605580f88beb17d42af4cdb83a208ac0124cbd80b232f266cc2b303e5335e276838d86ce0e3266ac36700ca0e3a669c2fb061a092a668c1cf09f612b2667c1f3199b158c30f4433826e10cc20e4ccb883e32e2664c0850c8f191c663c6c90c41331635486658d821992661c509198307c465fc5630d491a6e34e869a8cc31b1c330469799661a5a65ec367071a021465dc68b0d8e187a518ca31052a257265cc369079e32de0218384996b12b42f3858d08e10d4e19783528bd70c6c2f5437386ca0dca659c6c70d1532c60e481d8995f01a40524cad84ce1582654c5e7195132ae1b284b507560dca654c58908e1324e14a84b7006e076a335c2d70ca21b1c33543638262054206fc47b069a17fa06dc0db001e037a19ac33502be06ea0e2c32f192505660d481c482a7054c008815886c30d8c17a8360994f01341c046178016185c30a4ca58a560f7a651c0ad07c603621cdc077073518e6362863887370dac22184fd07353286263837e993f136c2864c9d896e0762327c36b0c9d326e1a385fa993310dc1cc4423884611c264bc2890625325614082c499270c6c1ab466d990e19b25d0c01f02fd2e56098818296a3044402a8ba1172a2d425d0c11100b22e825cacc9300ae01440898b95072b0dac1ca4c938222044c5d1850100a20eec63e4c9186d207340278024991f322c2854c8d926624c42384c8b990e1a9a644c4d5009e0e0a343c69d0d0d321e3648646872b10e41dd8394990b0ef4641c4f318f9193e21c83bb0731186e30d864e99030094058c1ad016131fe1b5839498fb0dac1cb4c7b8a0209a263ac36b18e931e6630891e98ef077c01246018a9609b227fc5270abd08162f2820509f613fc3004c758a020e5a639c1cf0409052e0a58141004931c6114826c98df0dac1cd4c6d86d614041cd4c6b839e140410246858d0a18ae360862a98cf069c63346338d6a18ca358c6c10d6131a63648682800f001c00084b90a6a0dcc35886c10d09197e367865e98cf0c8c0da4c658d0e1a7432645fb8bca17ea631c6830d921a9a630c1a9035a03e262fc5270a893176114826898b71274251855e98b31244249855e98af03440da4c5583a2074c1894c5384520942628c79b04f220da627c3dd08e1313603780f88d430cb435041c781ea071a625c13703891ba61b6836f08e11b9e37486e70049312619381430365311e0da81b1064e0552350c27f057519fe26883848acb19142b1c6c70ca103fe2b1849b0ac903f607e801701fd187630e867e8c27184c350848e988b04c40124c438352071a366c6cf0d99310633b863b8da618ea34fc6d70c871a7c32146d18da61b42190c2e506420d7261fc357187b1b44369867686b7069c0698359865206d20d9c1a703650bc61ad82f106b114b6296830d08e1) (ReplayFast.packedGroup 6 0x1a6e23d8c428d2b363c5f5450d996614322a7c5630a19143e3528cf488c3149c35a419d878602320b5c69b09090236230808d02d6067434a44618a9e08440ce808d02d6153c230850e8ea312cc28546b3806a32aa287c06b1a122d8402f850e8d2b118458844bd897a0dca230c4610f711a46348880d02be21ba348c16302c21ffa230c88f02c605844368461101518de0b1838e8c33109c1c2454f9b4605ac6c942cb896a1b1a0b5cb8102d60b2c590806b1a1208446cb42cb833a05ac5888b81059617840b58b81011a067458882cb19ee367c1e68b0d1a222cac59182a90a9d0b2e6cb8b29193a0b2c2708d11165a2cac15b84b30d5a33fa2a7c18d0f5905ae6c4821916f62e040ce8da31b12023430c854f02d518660878b7882d72d3c10c8c811a220f341548b7b166605ac5c443ff88c6120a0b5c18d0ee102365898da3011a06741ff81a5034206241088b7f00be2d3c5998b7b16ee04bc1588ca50d2218dc0b5842f0b9a2e2a1ffcb7f00be2e045c18b7909be043c1ff450f9a262d8a230c3450381059e15886b281270a0c09c408d9702369c046803d1b2a3622046c19d1702354c0d081a51b4e368c0468aed164a2c445868b23164e024c59485d716560aa414c845710c1024e031850e811b2bbc5c0819d1aa606846d38cbf1b462df45a780a9006a0d9402d888f0ea21d4c3cc875501260234230880b02ce2dfc00586190d021a545c34da79b4632065bf839f16f9143e01a8cab09be348a230c1c308c23202286c6a5090b143c242850c9b4311d40e14617825e00c405486169aa72e0465f8da11aa53696214867e9b4701b463f4cf780da33da6d0cd89008636562638457070932060e081c305fe0c042318139190136265c08d9500da36224e3c9c5138e11c25c3c373090a0e320cec069170e067401f80430022067c0bf8183068a310c230847508be175c2154d9f964e0e7c5924b879b3e01a40ce8011030605fc1a28b81008600f45c38c4308c60fd44444d9f97020674021803d170e024c3cc8cbf962604245774b8780d22e1a5ffcc631b352ff665f8d9a970f31fc5ff8c0107562ff20cecb87033a08645bd419d97022e1c6cf819c97f3366c25a803917ef1a9c347cc6906e506760348c7f033a02940818da1041a2c8c5fc8bf700be137c1ffc38d0d1e19c41ff4da198fe364a0cec19d16f5367e0348d959b2a2e026b4c05d1ad1367627081f08d371a6c3554d9b896a14226ccc4f90731365e59483a5164d34863528506993b2ca41d58b24970f01a45c08c7f193a067c2a780a48d6732946908cd68a9f08441668b8116262dfc5bc812916ee017c12b84ed1b2e07c41cf865516fa1acc68883cd1a7a0aa45c48b33170a0a642a78867170e15bc5c64d978422364a64ecc9d00d2365663f8d8897ff0e941cf8bfe9b272c4c5bf8b7716f234ae02f8d2a8cb7196c6524d91899a0e0a64ecc9d16262e0c5bf8d8f80be344e26f8d12993b01a46ae8d0916262e0c5bb8b8b00ba32726c6c51b0b9a175c2c784ac9b170d0c1624cdf89ba16142838cdf0b2936265c183a516fd0d8630583609ae302ec0124d53813a1e623d6c2990f5934fe1a28d3b88ea310a695cca509da095c32dc6950cb607c2689c38d19661a942864d0d8ba20d82684c501073133de279839899871ba46b84c9d89c23422623c3a91a191b3e0d38cf68d93069c62346c789c2330a361c4e51a55153e272854e840b073c102452d8bd214b235fc3690d7d1b060298d688d73015c69746b586d2344a350c0651a7d13a61b384e88d3b01946a94699839232720ebc1c903ad076e0e481da86ef0d941bb4675859e1a820f6c1cb03d90e3e1b3838e83e3072c0f841ef839607ba0e3c349038d186633a86188c4f19d431346938d3a1a4a318c6b90c61184636786108ce71ad436146718d821a62314c6c90c51002e363800a85e719cc17946118ce20bca005c6110015186630c800a9a6713e41c94cf380be34ea66bc0651a650b2e1b582ca855b0dac1564433839a33ca20ac5e70829076625d81d886df0dbc2194ca580ca335a1b6c36d1949329e1b48ca6872b01dc1ca4ca186d23282327c0770c9d0d660d38358827306ac09c458f8bce163a2fcc5e50bf117f62f285fc8bff17942ff43df86da0f7a0d8c1a7036106de0d381b683d307340f4438186d20e021c3c369070d0e661b58398883b0dbc20e41c38352070a0e0c1a903810e0e1b4838286ff0da41bf4d5d89fa357206fc5e501bd31ae03c8c6a99130da46444d8780be019459046bf87da0e0a129c30706020b120f9c4e1039635dc0f9424f849e0be41294615877231f2246c6a70d4a1b2436386150d7e002c24685aa81cf02a40734d85803e03526c1c06d1b0313e463e4d7f87860dac21b82ca9a47348c1c64d3d899a34f26bec56b0abd196e33a865a87bb0f741fb4cc18396327c12c8cc09987072c12c8cc29af7060c6bcc01f01f502be05780fa9aef32fc2854d75801e03ea6b9c4b509be33a20c2c4fd030935c66548471026e1072636c07918d935be0e581f29a93072c2708d489adb137c1c64d2b839634ec1308d2a9ad704140424d178396345a6b4c4e11a5d02b605684709acf12d426d85089acb044404245f58a4e17d26b1c5270a8533ae3138ceb0a11358667586269abf33340404d0580ee3412210c42108e1)) (q (ReplayFast.packedGroup 6 0x1ade2928041035a06ac64888f1116612e435b88e7041623ec26d8e168d6f096427380570d6e07c247ec9cb1c3a23f24e5c2350472272a3aec75d04b6095c4f8475d88de119c235891b04b23232392c1ad03520402383c2fb061a094423781ab035a1d7450888e90e0e26ec11e872514860fe2392c9bb047a1c92383c46f0356069c0d681cd192200941fc87069197277c12b89208ebb232c23781ab035a297411b823911c60734648802507f21d7253fc1ad03520404630825502062ffa539cccd0109297617d830d04a21caa393c33106a91c960d581ad0e4a1c9c012472b835606b4394872b0049290e1b48729004927be2438506925f047c63048cb85f60c3412881ab035a23f44658025039a272c11a872891970bec18682511c3e27bc47e81ad03520da41b58a4314ba00d427680651196272c11a84c1196224bc32248cb93de0dac52e806509da0da45218035092e06b40d481e914e629fc10b88cb02220e8c042861f125f158c69781f11a5a24ba539c9ef06d6297403284ed06d2290c1d084b5151a29cc349838c94e7019427681ad035219643558d6903e22fcc497825514e6388e08f80f6951b0da4521836b14ba0e8428289ef00ca00d4465822302220a7c0428a8d0c4231a425e4e1f88de06ac0d681cf004a0da41b583f91c3e23f45218a5d006a388c4e582090416232c53f8111075e389e02c84df1c4b12d46894e23846a1c9a70fc46f06d20fe470f82370e4d323e64786989c43321c35385069c3f0dac1b48e1f04721c9a70fc8f111ea238c25c8209041622cc47d802f075e137c5924e1d846e238a70dc1ad0356324447884db039e385c012836b11ea0e8467982090a12234c45986ab005e016431280851c33040c6304e17835a06ac64888f1004e010402588b311ae0ebc28486ab0c4a38540c8820711d938560d681a90112371408180f911a514de29b853d0959384e334867a8a5717a429584709c2307440e782669c1705dc0bd8024985f0a847054c27868a05e40e04adf984e2b7c1d18c2e811715b40454e0f83ea09aa706c42707e914a629483de9be702746f94e0b89a607a2137c5b308ee17f2135c26f060209aa0a2c1450361050e19381429c1307d416445ff8c0e15642ff4e0783ea094c1344e0588e618142ffc34b0bfd380e61e85ee9c03032c0d84dff81c61e626fec33d0be1050e0a181b69bf7163420e460181c218026fcc4051ab137de0fa82689beb180c2ac8c9a9be70bbc28f82248a7314fc29c84ac9be30ccc2f740bd818a02f26f7c1dd054502f605e80249bdb118c1fb4deb87ea37a626683849bcf168c0ad82c89bcb07ec1614de3819a04b26e7c3291b9d105e20b81389bb310346ec4de185da0d821afc541019a094216fc33f05be0d7a6eac3491ba9377e34f81bc9bbb13f41c94ddb829a06ca6ecc4071139375e2d485ee9bab03c469d4dd38c1a1b126e8c3df08e1373e06481b49b9b01346c84dcb83ea099a6e4c07718fd190631886409b8f13045c142d799020a5c16b4dc580a6042c0404dc383222dfc3238088988b01bc6224dc1822e02226dfc131192136f627681f09b772e0c0888cc89b7307a406981529ab701c4586418780de356c0c34db7805a04446648da69b6b021c5a880889b6713846d8c4b70a1119be23985fc8cbb01cc6c0425f89aa0f1c35f425d89c2142a120c4b7005a138402986210c3e321c2b1869903b61b046ce8d6f04fe0c7412e825f0cde19741204d55893a35526d7c3b10909345e26a8d169b5b10e46374dab897e0a6c040864703b52c8e2608b229b5301241c04619876a1862623c02b0322311a6d3c4b71705369626a804f070d367e5a780889b2f02145a7c625169d365626f83a9005a364e25b8d129b1f00a465e4d8988e204cc20e4d6b896e136c6478b829aa700a40298d6a9a9310e41da8d089a2f013c1c24d1399d60212218c435086211c209ec13d03b533fe31286ab193d33de1d986be99d3109c6534ce589b633a21e4c4c707921afa662c04d1b491afe02486be997f12fc5c14caf89ce345a64ec4e70d71320614b8c80877b13cc1de426189ce00a40828260990312fc0ed466d89ca00a40898cbc8c67076c16bc66d05ad04f6319813c9803139c02b810d04c309845ffc085199a07c21dec3bd0559020e0298cf31976020a5fec11b19c92fce1d2850897e3067c6574bed873e34aa5f5c067023602ac5904b8780ce046c0cf80a4970700cc11a8cb096ff00e414a81da96fb01841588d6e96ef10e46d14b6384f633142424b618a0218525a7c6ab09092cb6344861b03b505760ae800a965712dc647464b990e076a319c6330c952ca619381b2964f00ec25b8b2597ee1422591c03b06e51a5627086948cb713b403282590cb52c8627680650ac635040f84b118a8215ea586c26509f631ca317cbff0d6502360468b128a1b017c679825b0c5d08c611884ac885310a41c3408d8a1a02341088b82833b126c2a1408d833a017c046839d1a2506760ce8b7e8d0b12e40548035047202e4342837295db057c43a486f85f206d2430c0611a9114360468523011a14341ce8b2917da2fcc69583c318011436286808c8d2b2ff46b4450d873a0f0c34a8b210a1a2c9a34ac6950a9e2fc4286c50d1949153e2a78d68901b32cc65247ff873a12123d6cca519661a946cd4771869a) (q (ReplayFast.packedGroup 6 0x14b645d898d0f0214b408888de8a5b00142b6898d08de119c235852d12ae256c4e38d6b14bd256e014805911fa021467f89ce92af238c47a88fd80b23652296c0050ada06ac0d68c9111fa23c448088f5005e359c02c852c91fb06b40d58c9112ae291452f84df11f9255e0d681ab1922136c4ca88fd8052366c35586250f27021402c89988f0300142b6898d077623f221bcc610776263418682fb06060c24136890d0f121d742808c731a12193c21b82c7040e0b74125879304e61e02486c10b0222234a47ec1a9061a0c0c0d68c7d0a0209a4080875d109520e603286c6905f02a4083850c905b017c3304829886e31ba410c3eb0115207e2938cd08fab07340e7821c8fa713343834783835606a421c817e8e7712d425b8a01009e26ea254c1ab035a12a4676471b899a0f1c383c3eb07051ade14b82b30e751a160d581ad1a851a0e24d85488cc7077c2a34005800a2632311c1150f05001600289a48bbb0eec6c0417d80aa062c04040078152041c05c400585f60c341288707000e001445d817d008608e42ee442b93320e844d0420f812a1e0c08a899c82fb009c4598043008200fc47888fd11c6083c47d817d0ba224320bec8d711c60bec184846b120a0aac215817c841f12e434c864d190e1a1c3538cab11f20f4c6c088f5074233d2002c8df000e1c1c01382fb061a09440888005041e188c02c86630cce24b4392825504ca27ac27681f114fe194c1d18c87147e076402789c88ccf016425883a909be344a331c1110472009c05486630cce28fc02789c903b202de324862b016d199e08883a30d09198e25883a909be33ac6a94623804e188c088823914b2199c31086530cc609ec12a8683009a253439289251ad237144f1818b032213ec6398975057e2882341c46f07f228dc1d787831072102c4194667896211bc0d5846708d606b46348c8703b2271c6488a37075e0dca311c11108de13e463e83b307f208e43c1840b1071160e5a78d52841f11bc1fb8111047201f417d830d04a2083a262c39d0762197452c420f825a1e0a002c239000e1c1c01382fb061a09440d38309041e075425d85d7098a001402c8dbb07460e9c51d8a79009a0aac4a8829b0fa5001623783f7022208e403e802705f60c341288005073a1e0c093865d0b05001625d8b830c9218ac08882391b76001405c44c5841e12ec5c1864d0c4a001c3838027035a06a464286231b76354c02c8057124a13144f1462385f6175c25d8b830c9a18940888239004e0c34128858300b20e8c0408623149201344ad85e1032228ba311c5710bc20bec0ea8309054a1c6c2ed8a348b07176c535420f84720bec1868251035606b410785831922177623783f90fa9160e03e821b0bba275a292c3730d060212107c0070416083c27ac1ad035213161328100841f083c08882390e0e009c48c80a9098a188431480b8898b014c01380850b063712107c20b041e26fa0bec29b1051001e1868303098a09b412a870705f609440d681a9000e05f401384f50a4a22cc021804111e223f447184b904f632c42a6cc870cc5149611c827b0cc61abc6438d4703b214940278043117d14964618041138513d62378901119a08e402183f9012a1e0a003c30d06061314134826d04aa1c1c013800711fa13d425d8cb10c92199413d830d060638641364007861a0c0c262826904da1c1c0d681a9000e05f608180f8800f012c0d681ab1922095401381a9000e05f4292854d047209ec33186670d5e18946a38081129206240c5819112e2287c309c2bf1a05153647883a30d6d14960d681ab19220214310861f0c4631a4659866504f608e447884b9097a241470d85d711f505f612a8901148a08e41058a81075e2d8a003c1ad035632442a68007011218843118c690cca09ec11c88f109720dca003c05500b206b40d58c9103520624309800702fe05f429282bf129a0644510452580aa10e4003c52511b625c411c80068c27255c0c882071455153602c839d0d6e184c2a68a5e8d6f0e742a688f48c2708e413d86630d5e351c51b854d8a020ab227ac02708de119c23588fd11c6273c08884f504f6198c33386af0c4a351c4e1804d1282184c6da8081073a01642a64613835606a40c48191031626fc4b282bf02f9131635b84c51309160e0c8818f128225940268d0513860e8c4e2454d855a271a27ac4d90a0213d44e289c900b212c41d48d128a5b358404244c5898a1adc4d488fd03b2192433289cb035a06a40808914898b208417d830d04a21c1c35b89a911fa119c237846b0a5a009c47188b3097632c43228563098a239c278c057195d131629288e30976009c6588c870d4e191431a81c90026005417d8309148623ec27a820f18e623b42a688f106ca13c43098583095a131428c8905054a1c6e14b882c89e3138c272890909e223d22a6c8ed11c60724009801505f60c2402684c711ae0a8c25682950b061c6c40f861309c6153448485bd105d290e26d8509073a0ebc1d488f111ea01346a48d0918d6235c46d842d055e01540c58d449043208446f4a11835a06a4711482188de1c1c02183f905f60c3412886b71352149447e88210976076432486b10a69272e12d810704f520860d681a91042096c04a80f712311ade4d4846f035a06ac64883f90e0e0bec18682510d6e08e43eac1a70fa9) (ReplayFast.packedGroup 6 0xaac3a783f50eb6198411a8833012e188a330c1151372361c48c84ed0152095c330475b835606b43ad80248e9f0c0c1868267055604540d581ad008600943a980a10dd90aae0d581ad073e1d3c0218685004a129c1558cc70eba1cd23a7c9c31242277c11a825710451c8600a82fb061a1bac125899d00b62634002846f11be198c3a787ad07ea1c841d2839f147d1c8608a8721013602543cb4721835606b439080248f5b06ac0d68043004a0aac390c72101423182390c7210f0308d44c242ab85f60c241ce83a51bd227242128427046a2a144aa82ab05361c623a7c0050a4e0bec18686eb0496130c3c04663861a0c0c331401585f60c34375824b133a2634002846f06d20fd400a88f111ce0e7c276865b1202355c3d688fa802b20a417d830d0dd6092c237836907ea00544ce805b131a06b40d480f90e561d3c459c23513851d3e1cf874e90530bec18686eb04960014237836907ea26744c6830304ce20a439b875d1aae22cc4f589df09be0e9431748b389da095c490839f0c5e24b2414c8e711a6095c39b46eb933a06b40d58c9108de0fd40e6805b008200943f0898d11be06b40d581cd008200946488995022a0e7c375874f81421d3a3f0c36b13311f5e12585468f0315a42a2477d810a333465746e180ae357c657405b80b6068e24689a0809706ac0d3804b053a068c0a7466384d21c92272c029005e23c2246c5db136910de2728cbc87770b6c1534365805a00a447141c9873a0e8c6c08a5882bb012c617405b800a0c340d582fb035a0eec02d815d03923244125882083930e746c081c9075e0ea44df41c9918a0e84461415d80b60eec1ce898d035606b41ca8c9102ba22cc45f88c7046a00cc6d383a50c922314315865d000e22d20aec2fb061a06b40d583bb072a3244125805b073a26340d483b107521e0447c8b05170229540e482351b4e19746cc86450c9a049c49484390c4a1b843be80a900a625e40ae8dc480b70eec0d581ad00b60d946488395872a0ebc1d88a3a872b231c1d588c286cb016c1dd898d035a06a41b288b3119a22fc46382351b4e04543248665139609ec45a8255025a03da1b2c1ab035a0ebc1d883a90f0228ec47c8b0514ea2e0452a8369046a369c324864d0cca189413d825913ce073c6a4802512f201340be895080b70eec1ce898d000a016c1b283af07520e5447188f111ea00b426683eb1b9a0dfc29688d7084a2434469890500a636ac0c4818b13ad0e560c2850512b50616237846708d6271c0c28a5e86cb016c4c688b3119a22fc0c2c4db096e38846d3405b87760e740d581ad192210dc45988cd1186136c1d088c50a5a22d40d681ab039a0dac012804b116e02a464888c3006a12d41b28185072a31fc63e88cf117210b4280805b025e230428382b7091910de0d681ab19220e744c68005075e0ea451b852d086e15dc528452d861a0c0c0d681a9020231ec1564437948a0c340d3830304da248412d87d68777263445d87e1105200a4088852d0776290c51543bb8a5a22ec331830d060606b40d483bb086e31f428082690202048a517c05300aa193c4884a2b805206b40d58c9114be28dc4abcd670beb12d45fb452d8cc606b40d587e11922255c4df88bb131a20a40888029000a14b451585dd0bea136427d89e300ae29fc04289250c3e158c36045f5896a149c2b085f514ce137467580291aa60214492805704ca278a515c5dd14d526fe2ee8a3692af22ec4c687e11052044401481ad0356324402c80850c4a1aac4ab8cf5096629242e98a5092af22ec4c687e1105204440148e26905326340028829137d208626688208fc3198c4c688bb0a0a00143f080290222255c54683bb12b731d410f495789be016447e80850c4a1aac2848d9b095e12cc4e189d3078e0fac212837e8fc3263447184b7005a1f844ab88298206318448647e1931a1774480843709b6040c2848d611455198e4c688bb000a1e044ad8a2f0fc211bc0d681ab145e32441fa8005099e0734296836b004a20a429386629053263445d8781105228be4c688bb0f0225945468a35130925960148a428a5b263445d80050a5a1e04517802912ca1f845218a8d8a0a11bc233846b138e36dc6b5805700a6015452f89e3124a25d458682bf857e089253cca3711fa270a3f0c50508de06ac0d68c9107ea0f643f04a4389be32f23f0c1a70fc12596002898d117614b45178781146a26142968005131a22ec5178a430f0220a651a836b035606b40e68c91004a012c4148a451292259464f4a5d894615224b2c0290d4e1aac63486251b6a05f40c4878312c920a61b5802910521a9c3558c690c4a29743598db502fa06243c189789053359c6cd84d909ba20a45494a438f022d3c5214a5d835606b40e68c91004a012c4a886b3129125960d581ad12ca25e464886b312e1290e0148db51aa602140c4805700aa1e0c4b384f5122128d601482351b4e36dc324864d00a60154332862504f636d412a81890f061c944884a2f8f02256e4ad89bf11c600b45a78a2b9c2a02140c4805513ad26fe4ad836b035606b40e684cf1922009447880270096235c4df8e1502fa06244ebc78311b526fe310862518d21aac25e8d671b36241448084dd09c2149c48488e70b0e33424adc1ab035a23d44ab84df00b23244478802f1c491e0608b811111f1)))) (q (q (ReplayFast.packedGroup 6 0x540288365134a002c0c280850c3e32cc3108c87003628344e488fb125a25ec6e38dbb105e13a451f84bf15022a1c2308a84830b334c002800d095206143e9c3a90eff1c8c1d38a6e830b296447a83b1075e295451b882103091c8e1d483a30e3628fa165c4a9140a283450a84db1979002e002807d00f2002c10f426187661f4a025ca0d075e2802005c303000a01cc186807904ce01dc028801500fa2694111800b024e10ac0258a151402276448f8a0d11d20ebc130404b80961c8c498892d12360b2c49047238d6a187c31285630d561acc3608c9d15011ace4f589f11ace277a215c3b30f59049e29384f90ada1582025c9a5073a1eb4272812708560ebc4ef897100961b044a486590c4a05f2215c12709ca23ec4bd89eb0efe1c8a093c92d075e2482005c07d000a01e4111830300e60c34133807700a2003400a81270d6610ac005892d076224a2005c39d00fa26943eb83b1072a25e447c89e71bd200a40548257084e002c4a8861f02f91f5e47d897b13d61dfc01487238152002c30f804b02fa2552215c07300ee01e4028842b11f625ec49689eb0efe1c8a215c07900e610ac00d89a50a4e133c00e84f9095a01cc03b807900a21f5c48d891111a6138401480850c3e18942b186ab1a1e142449b84b30b0e24d23ebc0790d6a187c2b18d6913111ad66a988de8d670014039807900ee006c4d289d9123e2834474896b1412138401483b11802354c50a86210c3e189429384f918d2158c35586b31a1e280450d86b50ea2285a3d6c3eb19111dde02683208eb30fbc670474998c2046c0024497835606b424b473789ee1582392c2550e4904f625f829b02791c962b181f08e4700a46a980a90016187a390c257031e0ac46e28ccd03d91c1e02483ed19c11bae0d581ad039e01e4012462f898200ec6648cb08913063c044416580ae0212072c3ab0c5d002e0e5862d0ac607c40f680e50912059400546e7876213846c946dd8d0a31f2331c0730e4913161d384c48cc30e547128a3a8ca3282453a8caf13cd15d662083548a9b04b407e44a9941a0ea4502442b8eba1e32190c1ab034e349204dcda70a9a09ea045cd611a3d016e1d3866c802b00144c688df020e044448a806711750016002805b002a263446f81070855001602d80050142026c4c6830d03560bec0d6808b004a073412586eb0dbd022e02d80050142069c36e4005800a016c00a820f05f60c34190824b03be1a140f081cd0952022c29d84ad06d6085c2a080970eb10c86045800500b60054107898d03560c0c0d68575039a133c0208209042e07a4012836b0ca20c8404b874904f21c8a328c36b041e06ac0d68651012e1b9a328c30d0606047c204891504ce025c4c48257109915d6002805b002a083c4ca898d00b6005446f8035130a08d46e386490c56001c2154547807613043f08dc6885724bc48a408b802a001417d830d00b610ac020824b0a8e022c107898d0606237c4d4857504da09a42968211012e19422bac041130a08d45088915020e096c3904547800a016c00a842b0082263426185470ada15d4328c9a111be26146b589a88aeb00142618491002a001402d820f18fa025a2a3c05b0856005404a840e885706ac0d6842b092f125c24c80248857001402d8015061a06ac17d81ad0856009425285470aea085c3eb4547835a06ac2158025094a001400a86510a8e15dc4da465191be06b40d5842b004a1a14002805b002a083c4c6830d05f60c0c119824b0412198432889df0cc609a43838a448cc30c34181866113d60c34181826915021c1e12c87368ca30dac18683030e0e09a4508875d0e660e844f1892514be35a432889ca8e0f1a14331c30d060619862b6892f04ce34da215c00500b600544c6830d05f6069c18181cd039e092c045826914221d74380420f899a010c1e58706812f10ac4ca401580b6005404b820f042229ba107c05b002a073c3308097147612d447c846f07ea263418681ab05f606b4104824b0cc62e045c18c870d4e083c012836b14aa188e1d084df1b35025e237805b002a073c33083f5131a0c340d582fb034e06b446f81150422082412587ad06d6009404a809b0f2e188c1d580970eed188e4e482350c451eb63d68a3f1392296401a8235098232c41cf87e198ca0dca3d6c46f08ce11ac39587ad0d6618bc34484df0c36369c4e347ad946e270c26f87819656369a395c3a5075628da331c8f9046a2e0204bc8b311e1005604b80150cc51bae3c088de802b025c00a8c6085570ee432e4015812e263402d86eb05f60c34125801505561a1c050865c8d0f11bc233846b11ea08d44e342ab812a1caa04bc015061a1bac4ce805b131a00141818267012e0aac3ae874f0eb600cc11a877f1b4e1924326862b0d0e1eb435988ca8f5b001c49280430d0a18523bfc92d04ae27aa3adc9b904ae24623a7c5271a690aae181830d04ce069c380899d131a025c08a8303061a099c00a805b035606b43f082aa8e4302543bf4661835606b41b480430049025e181830d04ce00544ce805b131a23d447388d3021e095c1b581ab035a025c342802518fa02843714097812a1e3200ac99d00b6263418681ab060606b400a872104ce025c47388d3021e095c39a82ab8f1a0254012409786060c34390826708de005417d86eb0496267402d898d000a) (ReplayFast.packedGroup 6 0x31a42b184e51956270c4ef81cd0d82009403984a8864306ac0d6805100ae00940e689b88597000c1b586eb00fa075410f41ff934a069c0d68103022e03541908c6509c9039e001836b0dd6002c03e89a5034e06b406dc0dd0492087a063c00306d6002c03e89a5034e06b4013802f005a00ac0ff86eb022e03141f880dd046609244dc854f16c612a412a8662818b270c4a484cf049207a414e82228007002c4d2800301ce0314013802f005a00ac06383f11329031e0d381ad01ba09244e18941099a109c1c340c5934a069c0d680c5018e036c08180d70eb20354212823304921a241658b8081b7031c0628a4301b51096230801c81b726940d381ad14aa0fbc3ac811d01ba2494119824900a6271404286470d31031e0628117018e18843c940c798d2321c0638cab1329031e08b89a508de069c233846b035a13341f8838701ba109411982490d32271c4e9805909be12cc0428d6117e503164d2800d0092011402380c501b6031c2748c6908c228dc00e89c30a1b045c47e40c5808e01140068233018a13a46438699130913a627481ab035218843468085010e042c0c4899909be0e3c2168c6102fe243c0c5891089d306b40d4805900ae014c4f1892504ca03da06dc047008a01240d381a901b6040c2748621010a022402c805700aa062451b894d138a278c4ba84b51b86184c51044e994f231a425a8a43129a27146e184bd1442176453140e7934a069c0d68a0500b2039c0ff80850c4218946348c870d560c8427280dd0e7633d2272c3ef07e228246558a008643269411982490d3226ea0ffc1a7035a07fa073c059134a069c0d6810301ce009c01780d707e22802073c103134a069c0d680e701ae1d6406a83f1141208cc1248a01195626ec34482cb8c361a62073c04914021cec26f8d2306e5000e005807d134a000c08180e7140a285402c82cb034e06b406b875901aa0fc41ec854111250b2e39d8ce481cf040c4d2846f08ce11ac085811701ce0b2c6468a750eb2003463042cb89be26940d382cb003a338406d80270092011c11989c3096e323a165c4df00b21a2c6b340e7934a069c52f8a5507de1d6438380db004e011c51b8233138a359c64586988007002c07381cf0596000c5218a5f09b6255c4d281ab035a28dc1b48049004a0c840288d92898b09245c0401d87de0fc451d4003839e26940d581ad0002009c001802f005a00ac26283210a1a12a4038802506d229e44a48249185e0074524432188de069c233846b035a271c1908a36898b069c0d68a450642273a254c1a7035a248419089188597002c4d281a7035a0b2c0ffc0270951061608e8c6081cf002c4d281a7035a039c02b84e1030a281450a86c3123e07fc65e84a9805e00b450089bb06430fc412480dc83ff015c006802714fd061607389a909c2015c66040e7801601f44d289e313e2016447e89b9099e0924023822303d20a7c4fa801d89663392005c9a5000a005400680510016039c038801d030a07fc47389e313e200a4336808513ce1894355871b0d6507fe00280e700e200744d2800b030a07fc0378051002a1384190802911d223d446d854d120220e466784b311da171c482432189c200140288015010a187c2b18d9d0642096465e8a048643138400a8cbd14bd07fe0028051002a283447d89eb150200a43be4185800a00340c281ff0efe29620ffc3a9095100760058005001a26940ff801d030a1c8c2548a58803b039c00e89a50a4e001403780710016014400a8321098a23d44f189750052021430f85631b3a343c12a873714cd131600a800500a2002c073807100de2694293801d0642259446f432194b223ec4f5897b005213b43508085150e187c392873683ff00744d28527000a039c0378071001607fc262832114b227ac4bd86a10e6e2a1a190c00b01ce07fc0028051001a005427486590c4a021404484e5005200ac0c4832111ad13a600580e7003a13144d28527000a01bc038873709d2278c4ba8d0f14cd13a600280e700de01c4028800d002a160a262c00501de00540d3877a83ff131453783a914a900764d28527000a039c03780710016014400680150ada18b400e81ff09d209543e98015000a014400580e700e201bc0ff86b511f6239c2a684df1b3a161c2b189050d4a1d4235ac00500a2005401480850c3e158c00280e700e201444d08d9d1311007600280e700e2006c00e807d134a12b4267821e8c5b26942b684f70b06296447a89e312ea29545338029076229cc6874583934a153401485830efe27ac4bd86a1150d160e1d48d968a9b23ec46d88e712120ea435044e981ce26942b6807d035215320ffca5911ea295401483b11b2d039e00589a503fe039c52c892511ea160c254c3b114aa0e741d787ad146d039e0028051002a039c1d484df1b1e137c1d488d31a3a1ad2230c4b506e5039e0028051001a00544d28a0d11f624b4014877f010a187c2b180e712f601d44f5836589da1ae2073c9a5141a24b447d8005001a1dfc4178a810a4e00540288029010a187c65981ff099e002c00e807d02b613a403d8a8709f6334407382550b5a159a073c9a5001a1dfc0288029010a187c31680e683ff002c0028051002a26941b28185010a188464381ff14b228143438699138907fe00a8365134a002c0c28a43000a01f410f81ff00ea)) (q (ReplayFast.packedGroup 6 0x5cc1a282c283470d3423d80df0bfa155469c4185808e09240f440e787ca11c206dc0571b39031e6348b22818b0134214409787a20e5a048c0690262065c0c1408d835606b406240818536076a025cd7703e1009e15881f2803b130401d82408007039c001806d0786023436e4015814a069410e4003800622ec0d18027134a02340408015000a34f400e81ab035a1d4c3aa8024803b1cac52a83a114750056040808d0346009c4d282fb061201ac0338091002a278c52a89251ad2095c0878655012e1994395827b099a344465c8d3d04661a1c21381e904260a9a00ac067122a009c0d18081012201ac0348051011a26940d381ad018e025c0478015021e34f406a804b147608cc5c084b50039031e1b389a507420e9451d89e712f2133465c8d3d039635a421388f90ca6185c4a84097811e1e62048c30300d60c34033826703522814504891f074a212c405808f1bfd02060468027091a26941868303041e0614040800500d6019c13380970122263204bc0671229024603580971312095c0478788804f12340d581ad073a031c07383cf07a602340138a0d14b229bc04880db13d6073c0128749125a043c05086ee81b70244695874912590246035806713d634ac496408d801a00f40024027804e0284046404b834e06b4025408d934a069c0d680910097092406a402781220e744d2830d034e119c181846b035a028406a80d7046614ec013804b00a201ac033806901b6099c39b8445011a12dc00e8a3713be34ac490404b834e06b406a823303561a14025802503fe12d400e86f518c207220ffc6f518c207fa025cc610095007601d801c804f26ec500803b004d012e0e783030352384402587350dda1c543ae80e3123d090625e829b1659031e00188bb018e02460488004818f269401e80a1018d036e12089a5034e06b406a824901b50906237846708d627c45228a7514be2fb464640db8eba0c3418182690f1a07240ff80db0c8a158c6578651021e246a0ffca3b021e24820e4cb81021e24620c2c1210eb1039e00188ba81b700ec2608cb0818f069c0d680d50a82035a040c1030eb20052001c48d0005012e18683031959009e4d281a7035a035411982491376130400ec37318ca32c2005c4c116fd000e03e89a50016000c1ce8d3d0096009c1d483b1075e0e5400e8a3701020034023895a81030dac4d281a7035a1bac3ac80dd13be0474119824909c224844e186b9005a159434c40278006002c4d2839d1a7a012c03e81a7035a28fc1d183ad14b229bc1b583ef004e1bac06d4027875a29bc1d18a59005e0e741868303001a011401381c912aa2a04296892d04da014c06380810dc2187c4f586350a023424635864f085a0abc6a2897a818f06240c5878312f503160e680470049009e081810b18c224b2001c9a1001601f44d281a7035a000c1b580c701ce009c017802d00561bac00e80c501ba098426240e7818e000c00589a501ce07fc120818503fe0dac1c486eb009226fc51d42418016000c06380e703fe0dac12086eb009201140238a010642040c0858c61124109060058003018e039c0ff89a5035606b41208c9104c22e0453a8a0913ce12dc165424193be0b0402b8a011242042c120808484c3133467b424194021d7423041ff934a007405981a7035a0034028807900e6037467084cb0492040c13089c3010a277c120892081cf031c001800b134a0c340d38303035a0dc40ff80e7001a0144039826709960fbc093875901ba040c1198249010a18bc4dd875b08c1132e50484e913cd039e0ff80c70006002c4d280e7030b06144f38057099506161868303024e061413344cb89ca13842658a7f09d324a40858a730d81132e4d2830d0606132a272c9a5061a0c0c4ec8a0900ae1384265c12714fe099a073c1ff096a0dc4063800306d6002c03e80e713b2282402b84cb008e087a265c9a507de06ac0d381ad0eb2009406e8103039a08cc31789ba81cf0b043ae80e700a61184254c10b0109118630f86250ac61aac6ce86b281cf246c07382cb80ae1b1a160c07d01c231840738103023a136c4f380570cc107fe063800306d6002c03c86eb008a07fc081898d02160b04630890e85830b0403c810b01ce136c5fc42c180f213d42ee8a09021624a20ffc003001612d406381ff0d1e18820ffc4b517ee140403c808500a607fc27a8d6701cd07fe0298a2f1251039e237846708d632340c28a74818f000c00580c701ce00340248045008e07fc16582c109ea0c8425a842597ee1212190c1a91386252425b8a4509b6142435386ab190e1894649808902fa287c0c4861312e10b0600680490596011c022836b134a0b044e18949124212dc02980850c42189464386ab03b6142414d84dd09b62924526832114890b0600682cb195606a43448c690c4e1a9c04280891b36014c02a818909ba244449b82c11a050c86293858709963342165c1a90206045c0868cdd123d07fe073800d03fe040c08b810d18f107fe073800d018e000c0ff80850112015c02a81890f06259a0ffc00b01ce011c0248013018e000c31286ab03fe0b2c02b86e685971894355862118d20dac4d289df0d66149c27c84bd1b3627d426e84cb13f2161c25641ff938626e425a825c81cf031c001836b001626940d581ad0dd6039c1f881ff05960c8404286210c3e) (q (ReplayFast.packedGroup 6 0x1a9424289a292e313dc2b3496b8bd2179c0e6836909aa12b24b3c2550acd25964f682b3061e0c1427c8269150609641e1884492b7137c27089e492af28a41078a2492ab262c4c78d69122d254625a84b3149525365f88949808208724a0c237196124de3568d68926b017412b804a80bf017c6b6493189de13ec10f404b89c2012a1a0c475068205622cac237107d001e27280070c561952245c595091614d2497c067014924b60148d64925300b4042492580aa021a490c4ed19a9247e11b81d692370ccc70187529043006441046ef84fe21ea35ac4f307250b6e16d86ee8b1f0ba435a44e9834e13a20b7c2e102dd0dc61938370810300dc040428b8516163a186c30d000614bc17d82509233019468e49158a2a363245bc1ab116d0e6621c839885d70bd4163414785d6051a488c33103fd1a260628688873301dc1cc490f802e003406a490d8a0212b22dec3f10b7924262488398920b0bfc17a82a4920304cc0a848f9839a23e247dcc6b04451a8635081b291f30744126475386361d4a27ac05909e919462638384822b045432848ed892a2972141c32705060a9c15281cd0d411b8e0e688ec8dbf23e437182730dbd23e613c82770e2d23d61408347058523c624c84a70a911a0e248868291db073c10d462f899a0dfa2dec4cd0c5d044e1a385bd11890426089810915ee041455c41098212043454c411396322bac0898a9a804f01840134115822a2bdc0888ab8822b045408b8a988ca32e8c3288ab091d3127420e48e7819606d23e9c0ab007a0362316c0170c59165e00c800d02ad15762cb855c8d0b1f4c342400b98ca002a129c2e303ea094c0e548e3899e07a22cec2e90b391b860ef86e08b370cb42cd475d801e1d7246fc00f001a03e219bc02101f105be0b783368d830ca4360464f8676193a32fc2870cbd236e27e8cb491af089c18e86108c4f150431348d387a6354236ac491099e1d6a32fc2e306410a4e1a181f5067a0c8436a82c4847f197c3088293047d1f4e3e987c08ef7008400d877a919f0784125467583c2093a2cdc2cf0ce90dee2cd837a919b0bbc28f82229197092c29384cf0a8503de010801b01ed231e1ed84708faf0cf43eb48c585120b1234fc1f506861a7a461c1f5068631723c4c3330f11163e20d858e91832bd45d88115173d22fe2588c468f070d2425084a70abe1e0a45ccd4f043522de2f3828b062522d600f801101ad180631d86d10c0122ce01e80d690f7058c15d484b8b4620ce17182c4905f13cc25648298a46088a1b0c1cb060e0c8216ec2dd06c11b9e30186e6866f0a1c19042bb866e16a415d84ca904b0a2420ac59708290dee1bd84d68ceb19d4709835090470cb41aa4601867a18022aec59b0959156e2ad855c904300340a84819802e003406c47e1867a06ea0dec33d03791f5e1aa8c4106691f4e0b1815f10311e4e2a580e104d51e3603a826a8f1318742f8478383a2073c134477f981e2fbc11e8b068efb37f419e8dde8ef703e4708476f83f209aa3b6c17902ea0092142c5e705091d7600680fa86af0c641ab41938c7e18e40c947598fda186c45246eb868a1baa179c2f30c9d1986330875910910bce32182f28eb70874112806b18e5190632081188eb309dc13a88308ea70ccc1ab474983d6086a39dc51f0b0117ee2aa85fa894b019c0358266893f127c252855e8e6f0cf414082c50e421b562d1815b0da91cae07e8b0e8d870cf43618dfc8e4b2e741598bba8e470e8456c469f867a1a7a390c28105851c1e0ac806f18851bd601e80a48ddf0a042da82c48ddb01a40c1469f8452099c62e80e10a9606f434f8dfc8dd705e46f246e78b6a07220f3c53f03cd1b86067824a8dbb0cb4169835482f705ec0e1420588f60d3410246d98412099a0a3c59f028e0aa22cec59d03ca0aa20d1c0df0aa2068a30ec61d0db11b561b386c38d3e06ea2bcc51f0af10a0e0e982828c0337f430081bc8d83034c0db46b98c06326a35ac51f03ba087219cc0e3067206f2359cc430156191a350c13f0292009234dcc4106ad1a3e1938ce6840b0814038869a8b6707242da85b284630c1c17c830d04611a2618382f905491a1e0ac86d503051a163da887b02c22012336c1f50589198e3b6876f09590a0e141802488670c9c6ed84330366071c274813f004908c662a82310625198613b8279104919460898af2850b0a14189464f81c606f2323c159188601bc07d463598820d42317c049070d16ce23d834d0392056462185b300de35ea316c01f030515762ae84ac838b09dc0e2461d8c3a0d52313c32901a6094230dc3271bb518660f282248c2f16bc2db84ac83cf0c940f38613845209322e3c5530aae12b22c3c0451b71160e02b87208a9f138468f454d874a339229dc4df17e514b61d5869489eb0e846b944e9801e33e21b8c59f06e1020625f808082fb00ac0be44e580ba34ba268c18d1a4d132e19b8dd6898b01946de44bd80ee1e0a246c039097911be026861888cf01dc6a44461868234ea219c1a718ad071e0d481c6830b133c0c240c589a20312214c0791a110f9602784328777322469e824a872b06cc0da80ab02950dc6140814d07750d9e19e85ee864307d467742cb88e60d1c2fe42c183f2155c62e426181960512120c5590c06037a0ffc1610375072e1a18dca839311ec1a685fc82e7) (ReplayFast.packedGroup 6 0xac4a543758bd217944c44311948e17a42f28971149d0a7e1c8818704ba1a9c634895106e909764a8825c842b12d41b98c6304b9061e4c78057072213841c68215195e127c0c38a77022e0c4414f829d15222564259802b071f14246b081648623015c6578d69126613541b484e11ade17a4236831108ca07342628a9511b629845a7892d0112240c0c28a8b0a9e1a94659892102c625fc037838e898b015c6578d69126625ac2d18d0f0a0625fc039838f12062d3c496438f80ae06140558a8b1922153c09886ab12b218940158084830f0e442428391071a138402b8d6f1ad2127c4b584f7098a036c12a8b4f09a6343c49682af0bca1a946598921085a03fc174838d042a0e3c0c384fd11a90e3e27e88dc830f085409c8465060a01bc0c38199071e040c3598114871f02141c784fd830a177c2c044d380ae24b4157893914fa242c08b8085011200ac0c4895f053a06145ee854f0d4a32cc490842d02c6260c0378b94898b25ac27b84f91ad2249c5348a571a1e045c4bb8b4f00de015c496808511ee00ac0558dbf129d127e1c88057195e110c3558625125a127c06d8255071a0c3c17e85e501fe15b412f825105d20f9224fc25f1205110e2428390887717a418783050bca13e432e82670acd0e6e12f871b04a10e461c6821513450e361c6839113450e3628a81cd09920e6c21d89930bd2179c4b584ad071a176c536438d860a0c2c22183a30b9a0b141c685230e8a0acc2ed89fc871b27ec50e830f060a147c291838d04d22a5412c87328887176c529443b872204e446485db11a10e6e2f485e706d620ba1c8c1390a0a088a1c7c029005623621c6c5e5093d0d7e27087508543109c68b41e98962141a09cc20904260e341c7835f02720e746bf81e912d6345c68884270542288c4f2843b12ed0a866bf81e91a220e941c884f712b6172c28386a50ac60a844ff89dd145a211465742a193fa019434e896d195e25fa0f4c4c50742110a09cc35f071e0e341ce8213041204e44ad81e90542288c4f2897714720e6c43042a18742265a0f4c46508d2111402082fd0616135468b83831a22109c15381e90d820a8451989fb1306257c2688a9685430bf418582a7060a0b0c15089dd12de288c15b842f0fb50a864ad82a112d227944a289f7056a10bc14c885685430acc1508981127625dc25982990b0a1af466b42a190c2195c33982a1085e10ee53284d1129d0a861598cfd10ae16ac2c9895c82730d7c1c7838d0426082409c899f132626cc4b1898b0756137443089970ac6344435289af0966141a09cc06d06d60d7c1c7838d073a0824020830f08da1194182830b08d207342ee82690542354409c8159004a03f4058825f136625544cb84dd0737158c25a8d20854301b41b5820906160d7c1c7838d073a0104187846d05fa11a40e6809d023e04840da80b1004a04e46d18c7d09b21244237844902a60a844a885070d4a158c4aa435f871a0e74246820904260e341c7839d00820e6c2698d1717e210ec213835e89a7265c1d0899a87370e74020830506160e6c1628091033e2fc40c0835f09a613ae27583a5075628e2275ca57074228f2269c465060a047c621435f92b60e74020830f05fa0c2c26a83831a220a9c0f4835f019a0944297820f09a60e9453e839112ae1e1c4f4895314f60acc2c28d6f05321af2269c2fd06160a9c18282c514462794534894f14ca0acc14c885a898b172c53644438b96294a1cdc5cb136d0e4625884b312a229ec1078a8e871f085c4d1438d8426082410b8305061625d42b1838d144e27b4507838f12fa0e4452d8d7f07862a24162896507310e461c6821712ea158c10489ed141e32cc2f28065098a335c4908caf04aa0abc269842d1a362a0a1c7c5e90bca01845be82b1195e13640f6896715050e364ba8cb30ac6084c1048305061625e41c682c3071e35a4270839112de244c1cd89830566335c0f7897704b20f0c32e897e873717946bf897700ca13144908caf04aa10b468d897e872313842f485e500c22df468781f1195e28b4519825512e10e3e104898a871b082424286a718d20e3426c84e10736256a1c6c209042625d44bc85630bce17941c8838d1ade0abc269838f09fa110c2e0438f9966158c6578d6f055e07c412a85e70bca0e3c2e084f7194a29821c7c5e90bca10b41c7898c89a7084c4c989750ac613ac4d9438d872208244ba8cb312f60e344f2448d887237221cdc30b060a08241098d7f058a0dac2f485e7039a25ac25689e109a627dc2468945087202421c8c391073624724c6c97114c12476104891c872308241c8891d933601944c54845944601944ee478793d2019452b43918412084c1c8898b13260acc4d9439186160c141048213058a25d44bc85630bd20c3c2f2839104ce1e1c4228d6904b2262449948458bd2179448e825b131227ca3c3c1ef108a24741df80a113d2043c3c34391841225d42b1839103de262a1c8c209042625d44bc85e90bca09541c889fb04b22a544c4c4f90acd0e46104898b0412084c4ba897904b209541858305058a01a466c8989014602841b585e90bce17940e680fb0c5a10b41c885ab095a159c2c284d315212626104821306160c14162886c92f3158c4ed89ff10c225b44bc8a1d0566335c503897b87862dda4bcccb31afe32945034975842e))))) (q (q (q (ReplayFast.packedGroup 6 0xe462244dd80721a82141c0390505135e01c855c895b00e43b6446d8072156a219c039086508c601c8230834700e40d1439580720e52222c039103d110601c8538887b00e42e344238072185a1fbc0391c150c2e01c8536829700e40a540bd807202f210ac039122907e601c8cda83ef00e42564025807200920edc4b71aed061e63e8c7f0936110421e80e7070618bc00783df0845054e0368614814f045c6cf40638d5e1df4031850502720872031c77d0a0a1abc09c8225030e1abc09c82fd0616018c0d082a302a5018e0358187014e26dc357877d1a2a14140ed81f700c61b044c7406382721a2c4cd89871356267c4b184b700c615320fbc0a703f1076e0fc806b1a2a04e40fb83f7042a23ac4de8a07006612dc67a86a7190e076c2e98744842b07dc10a84850d4e1acc64383f705fa35ac4778c9311b200fc06388f3036a34c21fbc03d170d085609c8a6113a212dc67a86a7190e369c5fe890283ef26ac242899b0d4a32cc6798916830f26dc3be8d1503ee12040c341f785fa1abc182835d02721abc4db85d30eaa1df40fb8d15030d07e62f485e5042907de4db85e50c1e1df42e984eb0b9615cc2bb84dd0a0e1a9c6438139131e261c48f89a6830f266c1d2899e82a7217c4c98987052a24fa053c039136e1abc3be81f70bce17a40e781f9095a172c05384dd061e0c1413683f70a0a04e4112830b05fa174c152835d030e06846a8811b036a054c22987550889061e01c83050d5e0bf41ae85e70bd2073c2568139061626dc2e982a50efa34542368733088a116c2298187099a010c05286bd0701061e2828186888b00e44db877d1a2a179c2f481cf095a14142f2860f0af613340c343f78a0a04e411285d309d60bf418285e50902047c6a8873306ba06cc30785770a0e135c30986a70086321c678869d03ae261a053c0390bce17a40e781f9095a07d40fb89b71a2a17946ad8d7d0a961df428286af027208944db85d304aa11b417e8465060a179426b861300863164304857318860fdc3d78381088a06846f981b301aa029c4cd898f133e245c26f83a5021e20b2222c2fd136e172c3be846508d2029422f88e7088a056c4cd899f074a1c923d7c13906160bf41528457084e11240c08733132624fc391896287ef010c1fb81290702115c05247ab80860e0226ec4dd09b62a523aac755130d1e8601689248f0f0b3c41147558eaa264a3bec9a30bb626da3b4c2d30fad1d5614b89ae8e8b04e44ff89bd052e2862399c1390e6627044ea829912851cce51882970536251a34ec1390d3a26f4475823d14251c963e786c30bca1f9a391c18d0f561e840b487ae830f061c42f46e980ae24a236ec0a5007e06da275c139096e12cc4ea418789d6061a360c139130e26ac4d18d6b11c11af608d83f68d77137c6d8469d82721aec34e89cc8d7708dc11a88fe8d6704e44c346af8bbe26da25cc4b9007608dc647469d84722392345c1210de919ce083809a8caf00fc03481970149131616a84c4838b0714620864e8c6f00e4128824d015631da04dc235013518d601c80c31ae102365a98ab303162cda002c039011a00122fcc0111a01044e01c81130ab500e601c87688bbb03c41a48c7086d311e41b445d980fa08922e0c4730bf116ae19e81fe85e70cf41794593874a0ec456845858c12120a2b2c09d1199153e31a891089fb03843be436981e20da227bc6050905134e09c830f05fa0932262c91118821c9a24fc2e31c11122e1d48ad284df0d3413744438b8a113c0bf82c88877032c0db442b87462aea1c8c31b0db90b6e1a382da86d7099407d43698692310a01cc03908b21d5201cc36b06d210ac1c88999073e00e2215c36b13360e8421d89a287230e44215803886d30da44cb8bc5132a0e4221dc36b0876176c5e6443b88760e8c2ed8ac10b9a175c2f08be917ce2eec10b8211171a2e74392803b19ae1594640443b86d2176c5e2442b86d60da45e2839f179910961d7872287370a041928dee807300e44ce899f17aa0e4623f86e8807312044da848108fa26dc374400b807213040058376871f12cc11c85070d4e1abc35d848a871b014c08683b101090dd62b18cb30c6e35ba01ac4b900690dce25d89408623138408b838e853f096406d425d8222015c5ff421589f6159a01ac03506e50666157842d0121061e52d8a41073e29c209cc18702720e7468a829e827304e40cc831104b904e64cb8139030e073410a4311896a00bc212407980f214046d6429f8272266a10ac4d5133617a42f3836b121904e609c88bd042a09760c3820b134508561d484850752137c02c868a830f262c0c38199827222f20c3c391030e158c35281990752110a0ccc1870ac61a9432c8625072213841c685d9042a141c02b84b10966066450c8a65151e0ec449683b51a7a241a10ac38d0bb2061c2b186a5072213844a88506830f015c1c8838d030e0e741d883af07520ba412e8a03042a282a12ecd69195e097410a8a390876291a10ac21507c9097653b8a570cba24aa10ac04f061e0bf41cd4199896212cc5478a7b085629920c3c391071a061c0cc85d514a600bc10a41998722061c12e829f00ae0e341c88187131e1aac312892d0d4a32cc6578d6909c235bc15780db04aa291c49188f301560c44687897300de0dd451c8921164210b40818199010a) (ReplayFast.packedGroup 6 0x147c0a18b9f1756172464a874705a61bea0a1c4a7093203dc2a282f503a6073c0e8826904ce046c0e6872d028603e457d41bb83a6004c00d81cd004207b417483270faa06bc14188e70a3e17442e188f1175609a40dd8bbb171a2f7c11b826e83db08ec3b240f981f207b457742958bb62eea148c1bd0f2637f2147c5cf039109c660981cf039a2dac6048bf5168a01841588295006e19ac16b8c1b0b8630620f7c74d03de1bca137c71f0dee0b4c38e42698e721cb4139874c83a7074c0e6826905ea09c417382a51a1a09ba13ac275051e18545b3428f856e185c60242759822185c5b442718476129c250849909561b14305866284df0b943ea426985da0d7419181510e1908f65fd8c0f046a2c2211dc45b0026008c11e845302aa08ec700875e8477114c11d86f0847b114c385423b8476116424c801308b6114c011815509561684081801b014a18240e68757047a01fc67d86f8847b073455e8740847708ec081845b039e004c00d81cd0bbe11642ed80a5044108ee22981030e1a08ec010846308b6129c24c80130046055436481b30652151406c847d07e611641c2423b8896069c22d8013004612ac229848302aa1b2420e81b305fa0ca4651847083e7129c24c835b0652150c47c40b5839e073405a8bab173e2e3c5bc85d10b922e9c35b8ba883df09e439641bb839e074c6c541b9813a1b8a0d7c1cf0026006c0e688b90fa9064e302826e82e705840c941518a3e1f520a2c2350dfd03de009802303a6073415282a30b3e054205ac103094e12640e780130036074c0e68021055e02d417181450b2206bc07b8173058606e414182a901aa065c5778af1014a06ec2a28afb0e5a07b611b8af283770e7425f852115f212140f986a70002192a0dcc0f70e7d05ce07b81af00fa05142c882e3016a073419f8347068a0d0c482873d0e861c4c0dd872f0e3209e4320864e81ef0b8c0d780f707ae1f5207bc1af0206004c5f882e3039e074c0d781030026006c0528173028a073467780f703721c54071873483732c5c14b8b12835f0b8c371414585c6073c0e6821b035e0b8c0a28103039e004c2e28bf1059106be1718145035e0d140e7801b00461b8c0518442835f05140e782e303a61714162414585c602d4081801303a2006c0e981cd00422bf44d68bb7135e2e2406a814505062e9c0dc8313035e2cfc14a871904f21cf20dcc1cf17320d141a180f703722c6a0ddc71301c61cba0dcc6df04ae1cc20a2c1a70d3902d60dd8735016a06ec0a2810304ea06e43b88b1501c61c520dcc01b004203ea05ac1bb016a02cc08181ed037203dc0f782f50476038c1718b16847706d438041ef8376040c0f681b901ee051405a82e3162e038c11d81ef0e0108ee0e683150476261c4c28c5483db06ec0a280b50166040c01081ed0e2a06a4323846518aa0c5438481ef8166319c3a582790ed6073c0e9833306a219dc368884b0bdd04160828ac083db0bd41a281b50df906ee1a181030ef606ec1a18145016a02cc0e781d1039a050c13487830ada0b8c46041bb8686051424c81cf03a207340a182690ab2317a0a2c2e3016a040c0a2871703760d1438880f701c62c5a0ddc1cf016a2e440e68b7b03a60abc16282c30376191464385630d4e335c5d78d5d0e5a0e742908db3176506ee0198cb10d3212fc5d985c3176d05160e680b516f6073c5c884a70932074c157825506860c8416281bb0ca6321c0ec8bb5028a15120ddccd703de07b45d784e116a235745d983c5156505160e781d10faa15a413440b58e5202d40e6814381f22e1411a8ba481f308f411c8b78816b02d40a18103094e1264009801b014a151416685210fa902d616681cf03a605cc05a86fd01f2051439088f519de0cfc3878701038a1c120a2c1cf03a605cc37e81cd028a0a8c0cb86e2828b073c17a873705b61c3a07cc0b5059a073c0e98173020607343818143028a056c0cb82f3058a168c14780f90b6a1c3a07cc6fd039e074419e81bb0c7a190c36b85f30a96235c38080f904e10a3e148828f16650bce0a2815b063a1bf4081832b068606ec07b87010c7a038c113861105222c2a0a2c31d0dfa0b3408181cf03a607341618cef068e03dc380870f01c6089c589828f05e5050e16686e281f3006c19b40b5828602cc16681cf03a605cc0c480b50206006c0e68021055e0b5c0a28aaf020a03e45894145839e074c0d881b5032e0bd416141438166050c24c84ab028a16840e68b89046a2e9a34ec33f0646315204cc09903be086a34dc69b15562dbc0c88b308d371a6c550818f168d1a6e0c6818b15991a5e00b800d01ad15d62ba81ba8c5f11d429c4339866209dc34d83388b8f0d2469d45bf869203c40e04039869200e227bc47309ed0d4e139835286830c8c0da83410365007e00f8019050516ee2df85bb03ed1186376801117e10d061a085c708c1091e13c8752807311d469d803902b1064e19881930375090e12182470625185e15a82b1180d18565b482b316c9183e14a87228ba70f3c2668d911996039a1fec3a507fa1a5c6b6436b80e20daa292c02f075a015c29245c78156011401c457798860bd40da42cb8b6a0b2a2a4c5270a9112a602984a88ae7062c3d0455d80e631fa2adcd69199a3712086cbd3163a043455f4539880e120a29bc11d189513ae1d38dc08073)) (q (ReplayFast.packedGroup 6 0x187c659855b1736042c6448d151796199c02f8bdd07d62f4a00ac5db17d100265d48007800e2f2c0048abf007a2f0c04b8bd900ca2c741558be104b20054081811b01362bfa00ac03d1786002455f80071796025c02183b900da07540f5801480cb002455f8007179600f45e1809717b201945e983b904ae35a4339810f0caa2bfc3328d3d04f608dc5ee406580122afc0038bcb007a2f0c04b8bd909c212dc0328937163901960048abf000e2f2c01e8bc3012e010c1dc806d03aa07ac08f8014807b002455f8065163a00f45e9811f00f100f60328b1d00122afc0038bcb007a2f8432e839d078a2f642708b26807b019458e8009157e001c5e584e7010e151c57f803d02362c9c5ec83c5056d021e0038bcb00122afc036839d0756320c5ec407980ca2c7401d8009157e001c5e583bd047e2f6403c86990c8a158c07b808192f62d7203cc233046e08d45ee8aff07de1f4a032c0071796002455f806d03aa07ac0328aff007a01e4081810f17a60efc642801480f3002455f803b000e2f2c036807917a614b46a68bd880f3002455f806515fe017412b80e1000e2f2c0f5823f02422f841358caf0ca6321c1b98bdd07de1e2a032c4c1006708d408380a9016d007611f8be0801300745ec8033178613040038bcb00122c741de8bd3022e149200ec033178613040168057000e2f2c27083af09720074363831117ba09545f0812717a500ce0168057000e2f2c0198bd9096e13840328caf1ad22f8458e865d073a0ecc1888bd280cb00b43298563190e0b2c6d38373073a2bfc69e8bdc8067001c5e583b7098e13cc02b8033163a0ef432e8bd317c2045c657865908de0e643128b4102fa2d72019c00717960edc279802d07322d742c185e11771002612b801d00122f6200ec4e1075e076c06d400980fa0754004400783aa021c00380098bc21d22003c01d073a021c276806500122f0c01d839f17a6001c10c8bb90066194c6438c81033100ce0f884e516fa095458e8b5d00ce35d45f84009810e13b40328033020634441e68be5168200dc04086450c92158c315866509ca35bc58e811b15fe08d405c8009027a08645dc82d304f900ce043801d073a010c5f882191a220f345ae8bb917ca2d0401b812f031a04f200ec08700ca075403c8abf00662f4c1ea801d1786083c1e48bdd049e2bfc07c81d90c8a158c6578be10ae220da00ec08700f22afc1c4801d02cd01e604384ed00ca00b41618bd3023a2bfc0dc811104ba12ec03c825517ba1d3c5f042c3805a021c27680650cb6045c5f086e909de188430f8c870ac60dcc0f88bdd04aa1a8a08ec08707922f0c08e86811645047627680650ac632bc0f884e517c2095458e857101fe047405580fd164201bc694408780ca2f6425b82d705862afc01683110372021c5e942c397b20b5c0198bd30586369c406864485af2f6427681d503d60e741d483a507422afc5e98bc3000e0b0c02180151b4e019c3228b1d0ac61392161cbd903aa07ac57f8087073a0ea41d08abf1786001c01e83ed002a1a5c40c8da90652109c0d9408795fe13b403282c3157e00b4165856306ca036c58e8255023a02ac07d806f16ba0dd448c8086859712dc3528508858712dc28780c78ac62fac6b48b1c806713b46958b1d00662f6425b853b0f021a945f58afe806734ac58e803315fe2fac322868116462f0c1e88d3d17ba086425d8373046e2ee401b81d716820a5c6628be48067196c5f084ed00ca07540598547046a2f0c1e880330c8a158c0f882550e9e093c41b856f17d100ce65f8198800f13b4090811f15fe2c7411a8033000d00760638b41003a06662eb8be4818f13b403280c70ca61a346b7819912410ade1cb8bf102cf2f2c10c8b5d02ce2ee203cc6e9199a13c202ac4db022e0ec421b8d131796015403c8b5c8563031c35342a587060e141f0841f08e10a6e21385bc852300440068182850706ac05e830c848704e41214275862e1312138c3ab084909be02b892c84d30b4437741e989b607a200fc011003d017e1d2805e835f0c040d7425b8c0a0b2a11fc3bf1b0508ee18e823e84631c1c34341ef989210ca0f6c32709b9074618b859a8377130c36a41b9806636ea0d7c30f0461068e30181a2832f11dc2dd85fc829f08a4313414786960c4a009c0130e4d05160de825b1bf9050e174823a816f00cc05b8cb081ef01846578be11a1e2f5a06ac41d1ba102d620f836e804715c410f4021881a356200dc4730bfd004e33b863b0da20a42005c1d30932004c00d81cd0016062417781b90faa1b8c28f852303de00841468147070a008c6a882a88047073c0e685d10b8630245fa8c131836305415984c1007618ca010c00b05de06e43ea851f0dc6008409d81ed03a607bc0c4819f04e1008600582ef0faa17340e9800b05de06e43ea851f03de1b8c0e78b35032e0b2413a80b50dc9002e00980210376002c0d780d505d2008c0e881430dfe09e436d4023839a2e345d581451601002e0dd81cf0026008c0e68021020603dc0a781ed171a2e745d58b430dfe00dc11a823716022f7c06e83ef07e22f545e284c10a4a002c1bb8ac117761a0410c811b0ac62f6c6b48b1e83db177c2ed87d48287050c5d341d18ba217543ea41438376008c009814f166a07345bc829b0e0503de0dd81cf05d203dc3ea86e305ea) (q (ReplayFast.packedGroup 6 0x545ec84e1004e2f0c25a853b0d4a03940638afe803b2ea400e8031163900760138bc3002a2f6425a852d00ba2f4c363801c80632ea400a8bd9004e2f0c25a865d17c21b1c0308080801300245c58041002a2f642708027178612d428486a70d4a31a42b1803515fe084c5d48bb91ad2218458e8b8716b900b60cf8460804f009c55f802d17b200c41088b9a806300b45ec8027157e085c018402d805a009c1e78abe805308245cd4027804e00a41e68bd8805300a45cd804f179600b41ce807d007a2f4c0298b8b0066081c038807517722c740868b5d00be32ec2444053809e2f2c2868ba8807b0f1c0164029805a0f1c016805306f200f430f856301b60954014807d004e013402a8b8b053a0f945d4835b1bc635a40ab85971af22c7202ac03d0c4a1aac270802d073a36c2029c03d0c4a1aac016839d004e03141af8be4807b00c4014802d073a009c26a829d175209bc57f803d06f20fb42c38bd30312370201ec027084e3692014cba91772141403e805315fe088c014802d073a013c5e580591b6e2e2c019807100ea2c745ae818f0079014e02a804f00a50156282807d0445014e5e58bb900a600cc03a805480a714142ec40339752013c5e5805909be073c016839d004e26c44d984d5040e2ee40298be100662bfc01481110cce02145ee8625088a1aac3a88be5018a05742c5858901ce090c2a085f704c603fa019cbcb006601565ae818f09be00b41ce8027078e0a6c5e98bdd011613aa019c027009a04c40128427033600cc6d2405380b200b40138427078e2f4c2a6805b09622bfc2de8bdc809f0ed4016403784122e2a016c027198a2f9401684b3009a109c68b8de917522e2c5ee8237052e075c3248c870d621a9c4f78534806300245c5402d804e00b41508b8a805b2ee40138cc517ca12cc026803100122e6c1068ba9157e00b42138de917ba0dcc11b8649190e1ac43538535090e1422019c4e906c500c60188009173500c61068abf07520192013c027175100ae68a8b9a804f009c2168037179600c458e802b00662e2c027801517b22d041e78d1117ca12cc029820917a62e6c1d2853b1a322482013c037179600ac0198b8b009e00c458e801517b22d041e78d1117ca014c5e983a5004d014e08f821304122fc45dc8b9b09a22d72013c01517b200ac6888be5096600dc5e584df0a121a942b1801517b200ac6888be5096600cc5c580371796137c0278031163a2d044d889b3042608245dc8b9b0532009c0638cd716ba2bfc157819f071e06045ee81bf0ba500de0158033171600c458e8b4102a614045cd83b909b21574216843904262d7467e8bb8805700cc5c58031163a00545ec8b41136226cc55f802b006e01e45e58053073a0ec46448bd307c210c42ae405397362afc5ec805700aa014c27c8be080af2afc5cd805701062f6203ccabf006e2e6c02b801517b22d0401583a900f2020e5e981171b2d01e600a8bd9168200ac0198b8b01062f74333811100f1020e027871a80a7138402b804f04b21b1c12e84b115fe2f741f882490a6d00de00a8bd9168200ac0198b8b00a62f7401b8bcb0cce045c0888bd300f3097c57f4037802a2f6403c8be109b6014c5ee84b100662e2c0188b1d1682140404180550a122f4c3558625006d01e60298bdd002a2f640198b8b00622c745a084fb040e2ee40c888bf1796020c03c805587660ab2029c01517b200cc5c580530c4a1aac02a8daf17a501563ff87ac80a700545ec80331716013c5a080370e362f4a01bc3b1022e02240c88207177100ce0188b1d002a2f645a08037000e12dc5cd8033157e021c5ee84cd00a61a9c6438da70d322bfc119804907e214dc2a48bd300aa2f82029cabf17b2025c0298bca812f001c5cd8bd903aa140404180970a0201c40e78d5b04ca149c11282bd18de34dc2b3856b032d021e55f800717362f6401b81d506e6193464386250d4e014c5e58501010636c42b984db16ba2f8415f8d5a81070e74156405387521aea019c00717362f640198c870d4e014c0438bca80a701c45b040339b4e1a641b98aff04662f741f88d0a806300545ec8031171612dc0198053157e0ee41e58bcb17a6017c68c853a80a700cc1ce8031171600545ec8b41006e014c08584a91b6e020c310862515fe2f7464386ab099a0fc434c82330a92025e5f084db1b6100ce0188b8b000e2e6c5a0803700662f741b98c870d4e00545ec8065010f12dc26f8506810700545ec803117162d0401b83730c9a18940038b9b02fa23f45ae8467179500ce0188b8b002a2f6425b8d3d00662bfa032cd15179500c600a8bd916821354032803100562bfc55f8209173635a432c85630d261a940418bcb00be2f4c1e586be80cb019455f820900ca2afc26a801517b22e6c6b486530cb2158c31486930d4a020c5e5805f17a60f2c10786bf17ba2bfc08380a90da5020e00a8bd91736138426a89b11366054c03683b909f22f8410980830a0e07a42598bdd030e2f92041cbb9173600545ec8b4116ba13446888be480cb1354027801517b22d044d889b3021600f40c8818b17722d741038b9b1ad21964312838d02ca2f4c1ce83a9054a2f2c21a8dc8807b00f41ce806517960ecc03cc0a717a5019601e839d1b8a187c659810b09aa199c041805f17ba2f845e9852707d615b42a1403d9b8a) (ReplayFast.packedGroup 6 0x2f630280df032602f203ac075044102f623d834d0bca02f204bc517006901860b181611001016616a831706a100f6072809701d2016406d803d05ee030c0418061082d07462aa8034839f180c12085b2839b0c1c17c82a681eb0b8c0fa80090016072c07a8360824304840058196837f094412783070456077c03082c683730a1402a41a583c608920d1c40b014204b20d0c5570edd067e0fa8220833b03ac077802482730b8c0fa80a11051001609c80048337345421c8d4a833306142bd408b868a022a036c3b900d9065e11481ca82930cc42ba404f809e0562073c31906a502b623c80ad018615da05dc4790126052406180bb01ce013c0e1414988f2024c0a480e70aed05261938149036d00161148004825f04bc2f1418799120eec12640a983f2092a002c2010152001418940a98512080c054417d9b4a1a220b3c3c1078623ea0b2c21f126231ca0aec18f1539019e03880670445055e248819c82a715fc00e856681c71ea407187a48297052c5ed41518986087a0a5c3a11799051e0a3814b074210aa0a5cbc9075e2ada0a3cbbd17820ea455a41458bca08a40a3414387b60fe209ecadf04e2122c61140cf817e033a097c4910b41033e067804e824308a4090412785c6086a090c3290dc1047618b8786821f02fc0874119814a2fc403381c2822f0064006815481ef03dc133410f819e009202fc5ad00bd041e2c68137083903ce1a18df680bb229c22d805c8167182439d405d80ba1efa043c51f0bc501760908117010e229c02e812710761e7413c812f06ae19dc09e854b0c7622ac40a81bd021e0384707405d914e22640908117010e1e7408e883b0fd611d40d4805d038e171c07080f3005e09e4083867d0c62046405980db1161046608c807f08b2225a08ec79d107609e408e410785e21d4c083413d8da222ac6fe88148263179c64b4121810e04844538117024e08a440a81310cee0e44455869f10e904c631d810f11560d0c300412f86660cc440e4127803622a2090c117114e00e43f5411d8c0a2eaa08bc087114e226445488510f3a37e401788ab038a2052063c0c7091d01161948044810f1efc04387ea822736140bf41118a821cea087c33510e9021e0438883114e2054191860d05be06045768b5e821b36a465381b0810f229c043888282171b3411d85ea820f0b544344045836a06cc0228105868a022c0558d3a8153015c05440f98b62170207bc13500ea060a07ac22f00c103460738c42818303040688024815b11e420981a70386310c2bb804f060a02b2049c41902ee04fc04940e781da03a4012409781ca0d140e08c4302ea118c041809701b503960768c2681b700f40d840c581da0312036c06d121232da063c76708a61d8a062c0e9007a380201cc32906b202fc0d980cf007102f669482310c5a0db205cc60501bd02de0b181d0816311d424140a984520bdc143824d18a6011c01240a78c761b440a2409b8686381a04bc08310de02c2045c47500c2056200ac0f104d5002e00580148113002c1414039801600e2043c00b0681021600586368107002c31a40818016044a03cc00b03d9019600584d680c3002c256405f801611b202ec00b03dd016e00581a280b3002c1ca40578016110202ac00b0879014e0058422809f002c1fb404b80160c2a01ec00b029500ee00580bc806f002c10a4035801607da012c02500171c2401a81f303a6002c3a5403582a2050c3b24033864e239a018c36f08e100be23a84050b0900ae31d86d10fc2379c1b3402983c2184a013cb1f020a2c0200ec57f0a4e160200ac0f501e60094256865e8013147c003c9490445000600a8bd9004e2f0c00083a117960e7400e84b50d5a00545ec8027178600041d78abf07562f4c1d08bcb000e2e2c5d4823f001210e45ae80f70051002600a8bd9004e2f0c00083af157e0e845e5839d1b45001e0048bb900020e740138bc3002a2f641d08bcb003a0ebc55f8007033e06845ae8b41192619142b18b7d0055001e000839d004e2f0c00a8bd907562f4c1d08bcb075e2afc036868b15fe2ea400a8bd9004e2f0c00083af157e0eac5e983a1179608fc5f0839d096a001a004c01517b2009c5e18001075e2afc1d58bd307422f2c11f8be100da0e7425a81a50d162ea457f82131716001e5c18007046a19245cd86650a02272c1568b1c8003000455f8027178600bc00480150bea2f62004c015090a2f62000c009006600045ee8ba9006e2e6c0038b8b0082073400a8bd909c2009c5e180e5006214b457f8bcb163a046c0558185049201b40f68cf0800300545ec8037173613845d48009004e2f0c25a8509126a1a9c3528b1d18d2019c01a8aff17d6046c0558bcb077e2f4c65580011a82012a01bc01517b2002401b84df07862f2a01bc037004e2f0c00a8bd9096a2c9201bc027178600ec01b403387a62f4a004c03317521aac31286a50ac600f45e580271786002455f802f002a2f642548b1d0cba0ab45f08501053e2e6a01ec0271786002455f801509ea2f62019c027178600545ec84b519ea142c5e5801d802a2f64270802a801300545ec801d179600245cd8027178608245c582b10c4500760158009804e2f0c00a8bd91752002434a8b1c801300245ee801517b2009c5e184b5175200745e5883917c200c45e9856d023e10442408be88063)))) (q (q (ReplayFast.packedGroup 6 0xe0018dd31121000e43f87e3000e224422d8003004201e46fc87ba8043001c448845b005d000e001889511220084449402f80f61ef2003c8950007001c40580df1122086c00182470cee1ee431d80b7088e2232001c0031069001e4488893005e2222001c7e306b61f8c001800710da035c0a6888a800f000c3f1821b0f7a0c6c05e83910ed219dc36884cb00ba202416981dd1122086c05e809300720d6408780cf1b4207bc03882e90441000e3f1821b0f7a000c059886c8007001c06f82331122011400181c50ff502ce44880bd072219dc36884cb08960172003c89108b60c5c00387e301aa202c05e88910166223206ac0df0f761ef43d1814f06721e9a003c891017a001c02e811d10da01143f14007851a02f444880d5000e1f8a059c2750165037e05e879881ab114c44840bd9122224c20681030c12147c5ea816b17b5021e10281bb0446021c2c040b78b56223a059c44700b9000e4208003104d02361c9849d093631fc00b801901a90216046815d0109025e28885b70aae080c2814089843e040c13a8201114901ee30280bd08b6096c225869103e501e603d844b00ba096c436860503920d6c03c85a3005e219c62880b680f70c6c225805d1016096c436815f05a6116c0d3832d0c0a0d3c23985e5085a07640ff81810c7e18e4334813d0112037c202851f072603f404b80b302e606542d6813b00fa17f417a81b707d211c4654841b0bc60304174807b03d60ae413f884104ee1e4209ec01b00be314406982290652233a093c57b1159048618d831f106103b620580a103461484095857f0b0203c4076818502c9047e08a8479038605dc0418576822b11e4076817a817f05840b1880280c302fc0308870820308dc3bf40fb85a60b5442c40ef81de212419d888681df0ccc197885481d70b5406dc32f044e040407340d785b20e6a064c3c31b4502ae055813d04e2164a037c4bd00dd02fe030815f101d02ae09e80ab075a0e7c56d40ab95aa0e9c61240a38a7237b42318dea81330ccc06d40898f36213413b8880810f047c3b84079989211cc1a681d30e0e01e2042c08d154a0644597408182c2058c403406f927a22ec0c5896080cf182c45640478a42088a014c4c7099a1602005c5ad0b32021a003c32900720d640d980cf017e045c07d8da08007230c001802900de090c17b819703ea0b8c09c852300ce088c00380a30016011a037c003118600a4037824305ee0212037c0030052230c12182f700de055c0e584fe80df000c01488c304860bdc0fa806f01320b840f88cee80df000c1278c89118601bc0448229032e02ac09681970452230c001802904860ca40378089049e078464480ab01e207d410980810fd2114c408869f114502ae1a180ab094a0292055c65d028e04543cb40899186000c01481df049e07d46b184c305c6001a037c029032e230c207811f0006090c17b81f500de02160fa83430b9a20ca037c2e30445011e0fa8cef068608545d040298006230c1a182c10aa603ac002c53f0ce9000e001812105c603240cb8cdd00de019c2e6849e8007065c0fa8003048a049c055811b1165000e0cb80ab118608a41a1808500060934014804700aa035c45b819c800714bc29f800300090216461819703ea08a41a1808501de022401d8287028a0c4c62c8d6309a502160558697116a338c459808503be05446b142438452232c629423f80aa06bc136423d8bce17a401a405f8c0a017c11cc34b0cdd017e02f8e04846f08f411b82391605088614a822082d705ac201423b88b61fcc22d8457013a37cc2b2851f18da117468b81470fc908d61f68da8845f19843ca878504e61e3a115c333187e37c2097c39309e604ba10fc75910c9086e22d821988ae229210bcde1110908562dc866c826300dc0f8400584520d0c098805504520d0c0988c5d0406001402b824c818b320c2bd40ad815a03120aac13302a90846034817e825f0e4c6ee849d025d083e17b82ea812f012c2be85810aa2025a106c5550afd082e2d885fa818b239c17a8e01019603120e0c4c9038102f622d80bc8337113c0cd41cb85c6072a03cc61b00f104fe24a813e840f0f1c1524201889201720e5c34b0b6a19b204fc293060e072a011c09f004507e613f82cf057504762658c3d0239073615481cd0db107de037878c8383082c0e041f383022d7a03cc4e900f1079e2ef828e834b02540d241c184d6099c27781ae82bb06340ae41b9869206a411481e7064a06e42ee40f7860e03da071c0e30ee905062918224824b10bc00040c5807a03140a081c10dda04920f8c94d044507be3ae892e83db087400388e28333356c0cc41e585d207943ad41e3885e2f320edc5af10490446204811083b30cc42a740dd8256048c20480dc82531024065812883af180c2da86b90bc615442aa80648217180c2ac857e815b03140564101821619e2072c12d0252023c0804023881604aa00ac1f501e2005407285bf039605d41178025012a048c0958047004505be1f283fa81d704fc01a409983ea05bc0cb82e101de03ac04c802483ab0274091416982d21eca05ec34d0cde16d405e41d384b602f2027c479009d064e3e287b30b521efa09fc34303ea0b8c02988c48187030c1c940f9864e2ca409f80830369037e303855501f1036e30e8df08187157427c8d1504d5) (ReplayFast.packedGroup 6 0x38c5e4842701f201e2044c04f0bbe2ecc2e5800101122e5a03bc04f0bbe011403d859f08aa1124003879f115a014c002801501aa03dc03b82230192013c2ef85cb00022ebc5c980898566034a03bcc6b01c62adc2138076809f01ec003879f115a014c2bf80450b3e11240278005002a0ba468d85e280f70114003879f00f61fb405d816c810f02cc328407b800e1e7c02288ad000a1fb428e8053002a00cc17481a50142059c0a283870041016e28f88ac809f001c3cf8005008a22b41a68015018a016c28d81e4808b001c3cf88ad0a3e014c002804f008a04ac096822303320892022c04f000e1e7c0448115115a378428f8053000a028404e8095005e2ecc5d880fd01ee2eb45d784491bd20112027c0070f3e0224027811f0fd9013e003879f115a0224002844f00f6025410980870a3e014c00a80e90236013c17a83010bbe092c39d81530d06239c3f6407b8a3e014c095812d0bbe01ec39d4089800e1e7c4568053000a022407680a1034604ac2ef80a10a3e014c02381990281022604480070f3e22b428f8053023a038c0598385070602b43f640b3812a0302044c0070f3e001445680870a3e014c00a8491092602cc0dd808881671244003879f000a22b4043851f00a600542ef81528113159c09340878a3e0054301808700b5001e003808880b303cc198832f065a01641208df51009022610c8089115a040c0e780050f821d640598103114a21dc10f827f115e21ec1004055835e0152044c21901121f0206dc18901660b5400287fc81a7001443b40c7880e032c27480e481830124096407f9042354202cc7f9000a211a029c40d0812226a020c8af110a21dc3b48816807b2d5c5ad80df16a9001609e8131114a001403f8041007a08ba020c8a500a601043ac8863110a086402087bd00fe03bc17188ad000a040c28f88a508920174090883d00b219dc36882d5109e228c3b080db045617c429985310b4e169406386a703d2303203fc0f51159010645680f5114a08640a1879f08aa010403f87c0808322b410c80050286147c4528759045e1fb422a82e308920d1406980410182372411283e502c90306171845505920b1c1078d1503f60a1c06081b7084e0592069c005110a050c11785a302dd0106171845500820b2410781fb0dea1b72020c2e308aa076c0bc86570dea02940db837d00820bdc069853d06f5050e01e88a481a70d1437582c5058e07f40ba8035009603040a140538f3e00f601e87ec800b22b444d87ed0a820ca4069800500a505be48d88ae827f04fc3e0416d8436117a005c00b02d7180c28f810b0afe00740dd81d0810f079c0434169908609cc415416595862b1406f8ac682c717e45f8415d956a03f455d4157954603dc54f415182ae054408080fd159d055e60e8acd000630820a8cac901aa307a0a7cb7502022dca05cc4071c02032c05c414d95822f140788bcc81bb2f145ea80dd1799052e6d487ab0259038e071814b178203745e4414b81fa03dc5de4147975e2eb406f8bb2828b146430c413f85aa219209ec6e7115904ee65485e282630b74456402f805e02cc3db40e3978e2efc06f8bce8173120c1ff8ded07ea0134089401b8f8a02e43e080e30036114c3e440e388e618143de85390152017412d80e302d21e92071c0e30152096c0c0872a81731f143e0834d08f61c1c0ac8771015217943de825b08b2181405c8183046218b4317866f06d604dc09a83db0b9e04c2079c333115d02ce017886b05a22172029c251045a0b8c02980b281132214044881680ab0154079407b9a7a01ea094c223044a10a468b8066812710a40494123801a0e1208ecda30aba04aa083cbd5178a03f406e810717b5044e22984591bd1043e2fc890f0225041e35a8bcc80070ebc0014101875a000a07ec3ab000503ee1d4800281f30e9c00140f7874a000a078c3a30005037e1d0800281bb0e7c00140d78716000a06ac3b10005002e301800a819f0d0c10a40478142011a056c26101590316301820a817b128c09f40b7887e041a059c345037d02ae0d8803f0d9102a622580a8805f03ec01740a988922292049cd1700410246119816f0201020e229847d1b1101fe03f800280f7008432e857e80d301a43768d3f02fd00ee01d80a880f32aec03bc209055101c6001814b178901166c080c48073182420680cb1c021164096803f014500be3da82cf0f61008e0148384802b37544568de10b7e0da46ea88ad01e200540118dc900060274091812b005e08d428f8146805f115c00acdd5115a01140dc836901e216fc00a862d052200e400a834901e2375445685bf06d201140178079188611940d48033064e2ca430d80f9062602440be807703ee04ac2b8840b00cf051c001403981ba024401c40159baa005445640459baa22b400a80450b7e056c1b480f10ee237540388dd501e216fc0ad83690ee222b4033812900f603c46ea8369115a04a4041407981e20da46ea88ad002a0114174807902521ef403d808390e62284134886280f703c43b88dd5114501e617483690b7e3754456801501e2056c3b8806680e31ec43db87cd0f6a07e43e540678fb21f7c3fa87dd03f21fc2022c3690b7e03c40b6817103aa020c11d403981e23754456834905d206842ce823f0b320732017c28101ed00861ec80ab0005001e362860d00cd)) (q (ReplayFast.packedGroup 6 0x5600a8043068a015468b819f0eb900566f4838100b201e41ee4009800a00ec0598009068a02540ac4009800a004c0148d17010e02bc24880150eb50016009821b005201f4086807706b601241c28de90012023c0198039000a032c2e58c590f86026c43c883f10ce0b4404840098052004c03e8049070a1254328810d00c601d405180a90436017401180410b96012c0268019014a002436780b4803f006c2d487728013028c00980290092194433f821b015201d4031810d070a1254026801f00320f9c05c8009013e1f0a026c0490d92107464c40238052004c03e8049070a124c24884af0ca201dc051821b0046157c05080a500a22f6c5e68bd50a9a2f8a011c0230093012402681b080fb086c03e80a900ba004c05180290176176c2e580b50bf22fc409440b5800202d42178baf178e2f2415a80d5156e010c052806b059202fc3d940bb80fa00a405d80490086237c0848778817701f4054805d0146004c014865117b62f345ea80d707f902d65ab8b5b01ee2d6203ec013005202cc05a802300f902d601480410fdd01d603a821b0eee004c0148d17015206a40c082fb06120a8c4b0893d130a183c4c840ad80a601744b08125133101d60d581a9002600a468b80a9043602b42fc821102fe194403a40ad86060c2416385cb1369028e0548029002602b204fc09f01461a6c0c5819101f22db2051c09f016a1a6c0c68aad01ee2aa204fc09f01462d2c07c8b4c817301241f38385092e125401840b788e2330c05b85e28147027c05180d5169101ce039814f000603545b840a18176028405c80f915cd02ee61c8c3101f62b8a05cc0f7014102d65668acb01ee2b3a057c05301660e12022c00b008e33a4026842707da0f841038097092a02bc0998045083902c6023838106fe003c24a8493016a0f7c04b40af809a04cc3648900815b31fc1c984910245029e63f8393003223a204fc157154102266168c3501e22ba203ec08900a600a403e814a811713bc2618d3700be13fa044c0a900a6047406e407d80a602a408e80290166022c1c280890a36014c03e80a707e6033426a8053179a027c5ea40a780a6146c0148da901c5028e07d80f71541028661980d515b9027e07b8c3b182e1654601409d86de025a03dcb3d1676037c59c405b80b601ec6aa4099805202a4235846901060dbc0424097801611c2037c06f0f7902561a2817501a101ce5558aa701fa2ab2027c1a9009e0564039855d069202bc2184093835a313a002c0c70009023e05c80048117044c002406980d20012041c083000900e601c80048113028c002407d87fe001202fc05f000901ee11c800480f30414002407789ee0012032c0b10009016e2e0800480b3022c00240578cde001202acd3b0009014e6ec8004809f3684002404b88fe0012023c47d00090116226800480831824002403b88ea001201ac405000900be241800480571204002402988a6001200ec01d00522b8407e8ae48053000c0808c36803b30ac56b80d51851004e22c80048017001422c8062801311c42108154800f147c2074005915a001c3cf851f0026002c1718005027202f40fa80090186087404b84cf00a9001610b801d000e1e7c02288af00160b8c009852f0a3e00ec2db81fd0592011c0ad800503da0a0401486c30056152c36585030bd616443f6868f0336117a014c8af006a00ba002c00b05c600ec2db81fd0592056c003879f042e011400980050a82163c3de80291b9e1f42014c02905aa218a01dc00b002600ec2a0805703b6227a01dc0070f3e0114005801300761ef402581db0f8d00ee01d8217003a0c6c457805906aa19dc0208035014e214a020c217003a001c3cf88af002614bc02c831b06aa19e436685eb0132013c271800b05c6147c0298c0b181a12cc28386a90ce2100201dc217069e002c00287ed0076010406d83711025010610b834f003a001c3cf8045115e014c3a986770c7606f407080788077085c3f682d5001601dc0b44035800a1fdc13987f8805f00143a986770c761f8440b40298636052200ec00b05c6147c0eb88a48017001c3cf8045042e0d3c020860300a6147c00e805b007600d4014801300ae002c01788a5000a02a4342857f0bda006c08584551a66008403e81950c7219ec41e80e710a500ee003879f00a6004c0228217069e010428f8603003a229402d806500f602a42bf810b0bca16b422a8415051634cc17b82ff060e341c23180890222061c010808f012a084c01d4089800e1e7c47687ed0196383421d407b8c06147c0b585ad0bc5002e174800a8027001c3cf80530e76182c44280050026205a004c5b905c6033c0fa8253050e00240ce4013800e1e7c029873b0c060114305851f024e152c45784fd002501e64428013802622ba02dc5130419013e18d8788802722b43f6831b009e004c3c48077027d004e00987ed009e152c44d851f1622049c297805b00ef0dc4452405b90a61f0441e886504e603aa009c04f00b601dc18d81f5002501de02782cd013d016e0028816809f22b402080070f3e01162288053013a147c2b280451be5010644287c106360014020404588ae1174049400580b601ec022828d000e1e7c45680530b3e013c2e58001000a2f445e784b319bd0016002807b009e177c022859f08aa001c3cf88ad00a6005403b808918d6) (q (ReplayFast.packedGroup 5 0x2435a80530056001400d814d013600b200dc0090152004c2e686b500a601740158030803302a4009800700121ad42e680350016011c0298005043613bc045801b01fe316c2af83db07f2006404b809303520c0c0d382fb015a31340e08613021d006600380050026002401a808b09de006c2af83db07f2316c07f80a90d6a1734029800b0056086c014846b06de1074041849f00321bd404281930111006e0098007001200d4045851b09de1734023802b000a02a410d80290bda017c02b805b0036158418183db0a560fe404c841d00321a2a00bc5150a3608f401d81a9026e04d44638036802b045c6a840098012004c05485db000a041a004c00500260054010848d00e6002400980a9000a005410d801b0bda00842148ddd003a0b240c94015800a004c05480c901c500260a8818f02ba2ae2003c0070152032400b804700160054004800704361ef400980a9005202344c8818f1175005e00380130152377400b800b002a002400980a9000e10a410d87bd0052008c0d4803b0119008e164808110fa057c40d40178082019400a8009002602a4003821b0f7a377421482c900c10056009848d000d0026054800900261ad40034009800e001400980a9005200240398047001625840464011810604cc6fd813a8013001c05480c8800f0024003400f82c2204a003c007000a004c071400780a6001c10d87bd000a004c207801500ce051c007807b031a00f2007c0530026086c01488d300fe00fc00b801900d6045c01180aa800f0014009801100a6003c00380668047163c06c400f8056014c00980a904362fc400785f903520054011836d0a5215e420740238016011c01580a9005202da00ac01300a6001a008c0050026038c004c51f1139001603a80a3002602a410d8029000a014c015804500ba002400a802300221734018c001005f078c5af40238f7a1eac0424011800a002c023802b00ea02a401483e108e2008c008841d1bf616242f14023800a002c03a804707c211c401a8029043602a40098009002a01140298385092a107400c80a5010a1f0a00ac00b008e17e41c28381092a0f840184009800a002c023802b00ea004c054802900120d140ac8055002a02c41f080b6802b002c0238053002600a43288ca107c21d7423880bd06dd0026002804700a6004c054821b0052002401786508013086c009800500a6011c00480430231002600980291a2e0892002c21b0152001400a803b0012008c017c291038605641a4875c804700a410d8013000a005401d80230012345c1c28491005e071c3ad402f814a089200ac0050076008c004801300520052011c5db005d) (ReplayFast.packedGroup 4 0x1000a177c2f08013015200a40018bd517b603f406a8bc500da2b02001c001000a177c2f0801317aa2f6c07b8bcc8003004c054821b0052011c00580010192001c01a87c3002600142f08001091a00a405480c918fe00341c98491070a000c023800b00a60174027800e80072d6c5aa80031549001e63f800d011a06b40d381ab00de20840124001800e00142e7800100a6177c054802f00b9001e02980050bc2004c054821b0052001c0338009008e0a440c08385070206a424a83e1013900261718004800f001400980a905c600b2002c013000a0024015801700e2002400380a90026001400b8019002a0f8c008805300ba00ac10d8029085203242468c7f0aba377441082c900020214013801e803326844ca80df0006266406488ba802b005c00480470056001400980a90052025c05380708023006400380090056069c00b8053000a004c054821b005200441f181b5064e04bc00a8066803300240158017000a004c0548029165204bc03840118012011c04b8017001600ac05480290021005e00d80190152004c00380090d6a1734029805d0056001410d8001029a00bc0f7801700d1006e2e680a90026002435a805300ba00ac002821b000205340b1802e8033173400c80a90026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21361 : (runProg 6 (evenMask 217) (s21361,get4 s21361 0) p21361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h39 h46 h56 h62 h64 h80 h84 h88 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21361 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5249 u38 38),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,(R Z6454 u88 88),Z979,Z979⟩,⟨(R (R (R (R Z2054 u38 38) u39 39) u48 48) u56 56),Z7533,(R (R (R (R Z2054 u38 38) u39 39) u48 48) u56 56),(R (R (R (R Z2054 u38 38) u39 39) u48 48) u56 56)⟩,Z3263⟩,⟨⟨(R Z162 u20 20),(R Z5713 u56 56),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1281 93),Z6658,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u108 Z2478 108),Z3632⟩,⟨⟨(R Z352 u103 103),Z6086,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1490 93),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2617 113),(R Z4134 u14 14)⟩,⟨⟨Z561,Z6284,Z561,Z561⟩,⟨Z1760,(R (R Z7403 u16 16) u80 80),Z1760,Z1760⟩,(R Z2892 u88 88),Z4803⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5422 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1039 84),Z6498,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u108 Z2166 108),Z7706,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3352⟩,⟨⟨(R u84 Z186 84),(R (R Z5802 u38 38) u48 48),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1353,Z6756,Z1353,Z1353⟩,(R u113 Z2514 113),Z3765⟩,⟨⟨Z392,Z6130,Z392,Z392⟩,⟨(R u93 Z1527 93),Z7082,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u84 Z2673 84),Z4330⟩,⟨⟨(R u108 Z606 108),(R (R Z6326 u16 16) u80 80),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1821,(R (R (R Z7425 u16 16) u80 80) u88 88),Z1821,Z1821⟩,(R Z2997 u126 126),Z4924⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5511,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1119,Z6548,Z1119,Z1119⟩,Z2233,Z3464⟩,⟨⟨Z282,Z5978,Z282,Z282⟩,⟨Z1406,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1406,Z1406⟩,(R u49 Z2532 49),Z3854⟩,⟨⟨Z492,Z6178,Z492,Z492⟩,⟨(R u93 Z1582 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2776,(R Z4442 u42 42)⟩,⟨⟨(R Z771 u80 80),Z6360,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u108 Z1852 108),(R (R Z7447 u16 16) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z3051,(R (R (R Z5031 u39 39) u48 48) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5610 u42 42),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,Z6588,Z1167,Z1167⟩,(R u109 Z2318 109),Z3545⟩,⟨⟨Z300,(R (R Z6044 u16 16) u80 80),Z300,Z300⟩,⟨(R u84 Z1447 84),Z6861,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u49 Z2579 49),Z3991⟩,⟨⟨Z519,(R (R Z6234 u16 16) u80 80),Z519,Z519⟩,⟨(R (R Z1657 u80 80) u88 88),Z7311,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R Z2836 u103 103),(R (R Z4601 u38 38) u48 48)⟩,⟨⟨(R u84 Z922 84),Z6412,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1951,(R (R Z7484 u16 16) u80 80),Z1951,Z1951⟩,(R u124 (R u108 Z3098 108) 124),(R (R Z5148 u14 14) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5268 u38 38),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1018 84),(R Z6462 u88 88),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2072,(R (R Z7577 u64 64) u88 88),Z2072,Z2072⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z166 u20 20),(R (R (R Z5753 u38 38) u39 39) u103 103),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1293 93),Z6668,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2497 49),Z3641⟩,⟨⟨Z357,Z6094,Z357,Z357⟩,⟨(R u93 Z1494 93),Z6987,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R Z2651 u20 20) u56 56),(R (R (R Z4158 u14 14) u39 39) u103 103)⟩,⟨⟨Z565,(R (R Z6298 u16 16) u80 80),Z565,Z565⟩,⟨Z1765,(R (R Z7408 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2927 113),Z4816⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5436 u42 42),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),Z6516,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2182,Z7746,Z2182,Z2182⟩,Z3373⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5824 u39 39) u56 56) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1357,Z6770,Z1357,Z1357⟩,(R u113 Z2518 113),Z3795⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z6138,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1534 93),Z7089,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2713 113),(R (R Z4338 u39 39) u103 103)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6334 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1828,(R (R (R Z7432 u16 16) u80 80) u88 88),Z1828,Z1828⟩,Z3018,(R (R Z4971 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5537 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z6558,Z1140,Z1140⟩,(R u124 (R u108 Z2271 108) 124),Z3491⟩,⟨⟨Z287,Z6008,Z287,Z287⟩,⟨Z1410,Z6829,Z1410,Z1410⟩,(R u113 Z2552 113),Z3868⟩,⟨⟨Z502,Z6194,Z502,Z502⟩,⟨(R u93 Z1593 93),Z7257,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2785 u126 126),Z4516⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6378,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,(R (R Z7455 u16 16) u80 80),Z1856,Z1856⟩,(R u124 Z3083 124),(R (R Z5038 u42 42) u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5642,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1196 u88 88),Z6596,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2323 109),Z3575⟩,⟨⟨Z328,(R Z6054 u88 88),Z328,Z328⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z6883 u64 64),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u49 Z2589 49),Z4012⟩,⟨⟨Z531,Z6244,Z531,Z531⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7341 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2867,(R (R (R Z4632 u39 39) u48 48) u103 103)⟩,⟨⟨Z934,Z6420,Z934,Z934⟩,⟨Z1960,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1960,Z1960⟩,(R u109 (R u93 Z3151 93) 109),(R (R (R Z5158 u14 14) u38 38) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5280 u38 38) u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1025 84),(R Z6474 u88 88),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z2081 u103 103),(R Z7641 u88 88),(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z3317⟩,⟨⟨(R u84 Z177 84),(R (R (R Z5763 u39 39) u48 48) u103 103),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1310,Z6692,Z1310,Z1310⟩,(R u113 Z2506 113),Z3647⟩,⟨⟨Z365,Z6106,Z365,Z365⟩,⟨(R u93 Z1498 93),Z7054,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u124 Z2659 124),Z4194⟩,⟨⟨Z579,(R (R Z6306 u16 16) u80 80),Z579,Z579⟩,⟨Z1799,(R (R Z7412 u16 16) u80 80),Z1799,Z1799⟩,Z2946,Z4828⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5459 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),Z6524,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z2217 108),(R Z7775 u64 64),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3395⟩,⟨⟨Z244,(R (R Z5839 u42 42) u56 56),Z244,Z244⟩,⟨Z1368,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1368,Z1368⟩,(R u49 Z2523 49),Z3813⟩,⟨⟨(R u65 Z434 65),Z6154,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1556 29),Z7180,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u62 Z2743 62),Z4378⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z6342 u16 16) u80 80),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1837,(R (R Z7436 u16 16) u80 80),Z1837,Z1837⟩,(R u124 Z3030 124),(R Z4986 u48 48)⟩⟩,⟨⟨⟨Z88,(R (R Z5560 u39 39) u103 103),Z88,Z88⟩,⟨(R Z1145 u88 88),(R Z6566 u64 64),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u124 (R u108 Z2278 108) 124),Z3498⟩,⟨⟨Z291,(R Z6028 u64 64),Z291,Z291⟩,⟨Z1416,Z6839,Z1416,Z1416⟩,(R u113 Z2556 113),Z3880⟩,⟨⟨Z507,Z6202,Z507,Z507⟩,⟨(R Z1627 u16 16),(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2815,(R (R Z4557 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6388,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1860,(R (R Z7465 u16 16) u80 80),Z1860,Z1860⟩,(R u124 Z3089 124),(R (R Z5068 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5674 u38 38),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1200,Z6608,Z1200,Z1200⟩,(R (R u109 Z2328 109) u110 110),Z3591⟩,⟨⟨Z334,Z6062,Z334,Z334⟩,⟨(R u29 Z1468 29),(R (R Z6933 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2603 113),(R Z4022 u42 42)⟩,⟨⟨Z543,Z6254,Z543,Z543⟩,⟨Z1712,Z7354,Z1712,Z1712⟩,Z2872,Z4738⟩,⟨⟨(R Z959 u20 20),Z6434,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1969,(R Z7503 u88 88),Z1969,Z1969⟩,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z5178 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5298 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1035 84),(R Z6484 u88 88),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z2122 109),(R (R Z7686 u64 64) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3327⟩,⟨⟨(R u84 Z181 84),(R (R (R Z5790 u38 38) u39 39) u103 103),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1323,(R (R Z6716 u16 16) u80 80),Z1323,Z1323⟩,(R u113 Z2510 113),Z3691⟩,⟨⟨(R Z374 u16 16),Z6114,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z7074 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u84 Z2667 84),Z4318⟩,⟨⟨Z594,(R (R Z6314 u16 16) u80 80),Z594,Z594⟩,⟨Z1815,(R (R Z7420 u16 16) u80 80),Z1815,Z1815⟩,(R u124 Z2976 124),(R (R Z4860 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5477 u38 38) u56 56),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,Z6536,Z1111,Z1111⟩,⟨(R u108 Z2224 108),(R Z7807 u64 64),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3434⟩,⟨⟨(R Z270 u38 38),Z5966,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1381,(R (R Z6785 u16 16) u80 80),Z1381,Z1381⟩,(R u49 Z2528 49),Z3830⟩,⟨⟨Z455,Z6164,Z455,Z455⟩,⟨(R u29 Z1567 29),(R (R Z7192 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2764,(R Z4406 u56 56)⟩,⟨⟨Z724,Z6350,Z724,Z724⟩,⟨Z1848,(R (R Z7442 u16 16) u80 80),Z1848,Z1848⟩,(R u124 Z3035 124),(R (R Z5013 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5593 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1155,Z6578,Z1155,Z1155⟩,(R u124 (R u108 Z2285 108) 124),Z3505⟩,⟨⟨Z296,Z6036,Z296,Z296⟩,⟨(R u84 Z1441 84),Z6848,(R u84 Z1441 84),(R u84 Z1441 84)⟩,Z2575,Z3886⟩,⟨⟨Z511,Z6220,Z511,Z511⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z7299 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,Z2822,(R Z4576 u56 56)⟩,⟨⟨(R Z906 u20 20),(R Z6402 u88 88),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1867,(R (R Z7477 u16 16) u80 80),Z1867,Z1867⟩,(R u124 (R u108 Z3094 108) 124),(R (R Z5122 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5683 u39 39) u56 56) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1215,Z6618,Z1215,Z1215⟩,(R u109 Z2421 109),Z3615⟩,⟨⟨(R Z348 u103 103),Z6070,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1486 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2613 113),Z4070⟩,⟨⟨Z555,Z6262,Z555,Z555⟩,⟨Z1749,(R (R (R Z7399 u16 16) u80 80) u88 88),Z1749,Z1749⟩,(R Z2888 u88 88),(R (R Z4761 u14 14) u42 42)⟩,⟨⟨(R u84 Z969 84),Z6442,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1975 u110 110),Z7516,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3258,(R Z5230 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5250 u39 39) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z980,(R Z6456 u88 88),Z980,Z980⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),(R Z7556 u64 64),(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,(R u124 Z3295 124)⟩,⟨⟨Z163,(R (R Z5726 u39 39) u103 103),Z163,Z163⟩,⟨(R u93 Z1286 93),Z6660,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R Z2485 u80 80) u110 110),Z3633⟩,⟨⟨Z353,Z6088,Z353,Z353⟩,⟨(R u93 Z1491 93),Z6948,(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2626,(R Z4138 u14 14)⟩,⟨⟨Z562,Z6288,Z562,Z562⟩,⟨Z1761,(R (R Z7405 u16 16) u80 80),Z1761,Z1761⟩,Z2893,(R Z4804 u38 38)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5423 u39 39) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z6500,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2170,Z7733,Z2170,Z2170⟩,Z3353⟩,⟨⟨(R u84 Z187 84),(R (R Z5810 u38 38) u48 48),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1354,Z6758,Z1354,Z1354⟩,(R u113 Z2515 113),Z3767⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z6132,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1529 93),Z7084,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u124 (R u84 Z2674 84) 124),Z4332⟩,⟨⟨(R u108 Z607 108),(R (R Z6328 u16 16) u80 80),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1822,(R (R (R Z7426 u16 16) u80 80) u88 88),Z1822,Z1822⟩,Z2999,Z4927⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5516 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,Z6550,Z1128,Z1128⟩,Z2235,Z3465⟩,⟨⟨Z284,Z5990,Z284,Z284⟩,⟨Z1407,(R Z6819 u88 88),Z1407,Z1407⟩,(R u113 Z2549 113),Z3855⟩,⟨⟨Z497,Z6180,Z497,Z497⟩,⟨(R u93 Z1590 93),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2781 u126 126),Z4466⟩,⟨⟨(R Z772 u80 80),Z6362,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u108 Z1853 108),(R (R Z7451 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u124 Z3080 124),(R (R (R Z5032 u39 39) u56 56) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5620 u38 38) u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1192,Z6590,Z1192,Z1192⟩,(R u109 Z2319 109),Z3546⟩,⟨⟨Z308,Z6046,Z308,Z308⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z6862 u64 64),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u49 Z2586 49),Z3994⟩,⟨⟨Z522,(R (R Z6236 u16 16) u80 80),Z522,Z522⟩,⟨(R (R Z1658 u80 80) u88 88),Z7314,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R Z2837 u103 103),(R (R (R Z4623 u39 39) u42 42) u103 103)⟩,⟨⟨(R u84 Z923 84),Z6414,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1954,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1954,Z1954⟩,(R u124 Z3100 124),(R (R (R Z5149 u14 14) u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5269 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1019 84),(R Z6464 u88 88),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2075,(R Z7635 u88 88),Z2075,Z2075⟩,(R u124 Z3308 124)⟩,⟨⟨(R Z167 u20 20),(R (R Z5754 u38 38) u42 42),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1299 93),Z6676,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u49 Z2499 49),Z3642⟩,⟨⟨Z359,Z6096,Z359,Z359⟩,⟨(R u93 Z1495 93),(R (R Z7038 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2652 u20 20) u60 60),(R (R Z4162 u14 14) u42 42)⟩,⟨⟨Z567,(R (R Z6300 u16 16) u80 80),Z567,Z567⟩,⟨Z1774,(R (R Z7409 u16 16) u80 80),Z1774,Z1774⟩,(R u113 Z2928 113),(R Z4817 u38 38)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5438 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),Z6518,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2187 u110 110),Z7757,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3375⟩,⟨⟨(R u65 Z221 65),(R (R Z5827 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1358,Z6771,Z1358,Z1358⟩,(R u113 Z2519 113),Z3799⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z6140,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1553,Z7092,Z1553,Z1553⟩,(R u113 Z2719 113),(R (R Z4340 u39 39) u103 103)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6336 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1830,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z1830,Z1830⟩,(R Z3023 u60 60),Z4979⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5543 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1142 u88 88),Z6560,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u124 (R u108 Z2274 108) 124),Z3493⟩,⟨⟨Z288,Z6010,Z288,Z288⟩,⟨Z1411,Z6830,Z1411,Z1411⟩,(R u113 Z2553 113),Z3873⟩,⟨⟨Z503,Z6196,Z503,Z503⟩,⟨(R u93 Z1594 93),Z7259,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2787,(R (R Z4522 u39 39) u103 103)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6382,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1857,(R (R Z7459 u16 16) u80 80),Z1857,Z1857⟩,(R u124 (R u108 Z3084 108) 124),(R Z5042 u48 48)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5658 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1197 u88 88),(R Z6598 u64 64),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 Z2324 109),Z3581⟩,⟨⟨Z329,(R Z6056 u88 88),Z329,Z329⟩,⟨(R u124 Z1455 124),(R (R Z6886 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2590 49),(R Z4016 u38 38)⟩,⟨⟨Z536,(R Z6246 u88 88),Z536,Z536⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7342 u64 64) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2868,(R (R Z4646 u39 39) u103 103)⟩,⟨⟨Z936,Z6426,Z936,Z936⟩,⟨Z1962,Z7492,Z1962,Z1962⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z5166 u14 14) u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5285 u39 39) u42 42) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1029 84),(R Z6476 u88 88),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 Z2110 109),(R (R Z7642 u64 64) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3318⟩,⟨⟨Z178,(R (R (R Z5764 u39 39) u56 56) u103 103),Z178,Z178⟩,⟨Z1316,Z6694,Z1316,Z1316⟩,(R u113 Z2507 113),Z3649⟩,⟨⟨Z366,Z6108,Z366,Z366⟩,⟨(R u93 Z1499 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u84 Z2661 84),Z4202⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z6308 u16 16) u80 80),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1812 u103 103),(R (R Z7414 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u62 Z2953 62),Z4849⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5464 u38 38),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z6528,Z1095,Z1095⟩,⟨(R u108 Z2219 108),(R Z7786 u64 64),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3417⟩,⟨⟨Z247,Z5954,Z247,Z247⟩,⟨Z1369,(R (R Z6782 u16 16) u80 80),Z1369,Z1369⟩,(R u49 Z2524 49),Z3821⟩,⟨⟨(R u65 Z441 65),Z6156,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1557 29),(R (R Z7188 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u62 Z2752 62),Z4384⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z6344 u16 16) u80 80),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1845,(R (R Z7438 u16 16) u80 80),Z1845,Z1845⟩,(R u124 Z3031 124),(R (R Z4994 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5561 u39 39) u48 48) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),(R Z6568 u64 64),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u124 (R u108 Z2280 108) 124),Z3500⟩,⟨⟨Z293,Z6030,Z293,Z293⟩,⟨Z1419,Z6840,Z1419,Z1419⟩,(R u113 Z2557 113),Z3881⟩,⟨⟨Z508,Z6204,Z508,Z508⟩,⟨(R Z1628 u64 64),(R (R Z7296 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2817,(R (R Z4558 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6390,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u108 Z1862 108),(R (R Z7466 u16 16) u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u124 (R u108 Z3090 108) 124),(R Z5089 u14 14)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5675 u38 38) u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1203,Z6610,Z1203,Z1203⟩,(R u109 Z2411 109),Z3595⟩,⟨⟨Z340,Z6064,Z340,Z340⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2604 113),(R Z4034 u56 56)⟩,⟨⟨Z544,Z6256,Z544,Z544⟩,⟨(R Z1735 u38 38),Z7356,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2874,Z4739⟩,⟨⟨(R Z960 u20 20),Z6436,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1971 u110 110),(R Z7506 u88 88),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R Z3237 u47 47) u61 61),(R (R (R Z5183 u14 14) u48 48) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5299 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z6486 u88 88),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z7687 u64 64) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3328⟩,⟨⟨(R u84 Z183 84),(R (R (R (R Z5791 u38 38) u39 39) u48 48) u103 103),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1327,(R (R Z6733 u16 16) u80 80),Z1327,Z1327⟩,(R u113 Z2511 113),Z3694⟩,⟨⟨Z380,Z6118,Z380,Z380⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7079 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u124 (R u84 Z2669 84) 124),Z4319⟩,⟨⟨(R u108 Z595 108),(R (R Z6316 u16 16) u80 80),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1817 u103 103),(R (R Z7421 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u124 Z2986 124),(R Z4864 u56 56)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5482 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,Z6538,Z1112,Z1112⟩,⟨(R u108 Z2225 108),(R Z7836 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3460⟩,⟨⟨Z275,(R (R Z5970 u16 16) u80 80),Z275,Z275⟩,⟨Z1383,(R (R Z6787 u16 16) u80 80),Z1383,Z1383⟩,(R u49 Z2529 49),Z3843⟩,⟨⟨Z459,Z6172,Z459,Z459⟩,⟨(R u29 Z1568 29),(R (R Z7193 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2770,Z4422⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z6354 u88 88),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u108 Z1849 108),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z3037,(R Z5017 u56 56)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5594 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1158,Z6580,Z1158,Z1158⟩,(R u124 (R u108 Z2287 108) 124),Z3506⟩,⟨⟨Z297,Z6038,Z297,Z297⟩,⟨(R u124 Z1443 124),Z6850,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2576 49),(R Z3978 u14 14)⟩,⟨⟨Z512,Z6222,Z512,Z512⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z7301 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,Z2828,(R (R (R Z4590 u38 38) u39 39) u103 103)⟩,⟨⟨(R Z907 u20 20),(R Z6404 u88 88),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u109 Z1905 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u124 (R u108 Z3095 108) 124),(R Z5132 u14 14)⟩⟩,⟨⟨⟨Z139,(R Z5693 u48 48),Z139,Z139⟩,⟨(R (R Z1224 u20 20) u56 56),Z6620,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(R u109 Z2424 109),Z3616⟩,⟨⟨(R Z349 u103 103),Z6078,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1487 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2614 113),(R Z4106 u56 56)⟩,⟨⟨Z556,Z6270,Z556,Z556⟩,⟨Z1755,(R (R Z7400 u16 16) u80 80),Z1755,Z1755⟩,(R Z2889 u88 88),(R (R Z4764 u14 14) u56 56)⟩,⟨⟨(R u84 Z970 84),Z6444,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1976 u110 110),Z7517,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3259,Z5237⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5253 u48 48),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z988,(R Z6458 u88 88),Z988,Z988⟩,⟨Z2070,(R Z7567 u88 88),Z2070,Z2070⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z164 u20 20),(R (R (R Z5727 u39 39) u48 48) u103 103),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1287 93),Z6662,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2490 49),Z3635⟩,⟨⟨Z354,Z6090,Z354,Z354⟩,⟨(R u93 Z1492 93),Z6951,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2628,(R Z4146 u14 14)⟩,⟨⟨Z563,(R (R Z6294 u16 16) u80 80),Z563,Z563⟩,⟨Z1762,(R (R Z7406 u16 16) u80 80),Z1762,Z1762⟩,(R u49 Z2895 49),(R Z4808 u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5426 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z6504,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u108 Z2176 108),Z7735,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3357⟩,⟨⟨Z189,(R (R (R (R Z5818 u39 39) u42 42) u48 48) u103 103),Z189,Z189⟩,⟨Z1355,(R (R Z6764 u16 16) u80 80),Z1355,Z1355⟩,(R u113 Z2516 113),Z3793⟩,⟨⟨(R Z401 u80 80),Z6134,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1531 93),Z7085,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2682 49),(R Z4334 u38 38)⟩,⟨⟨(R u108 Z611 108),(R (R Z6330 u16 16) u80 80),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1824,(R (R (R Z7429 u16 16) u80 80) u88 88),Z1824,Z1824⟩,Z3011,(R (R Z4929 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5522,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1138,Z6554,Z1138,Z1138⟩,Z2241,Z3488⟩,⟨⟨Z285,Z5994,Z285,Z285⟩,⟨Z1408,(R Z6820 u88 88),Z1408,Z1408⟩,(R u113 Z2550 113),Z3861⟩,⟨⟨Z498,Z6184,Z498,Z498⟩,⟨(R u93 Z1591 93),(R (R Z7237 u64 64) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2782 u126 126),Z4476⟩,⟨⟨(R Z773 u80 80),Z6366,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1854,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1854,Z1854⟩,(R u124 (R u108 Z3081 108) 124),(R (R Z5035 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5627 u39 39) u48 48) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1193,Z6592,Z1193,Z1193⟩,(R u109 Z2320 109),Z3547⟩,⟨⟨Z321,Z6048,Z321,Z321⟩,⟨(R u84 Z1450 84),Z6872,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u49 Z2587 49),Z4002⟩,⟨⟨Z524,Z6238,Z524,Z524⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7320 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2838 u103 103),(R (R (R Z4630 u39 39) u48 48) u103 103)⟩,⟨⟨(R u84 Z924 84),Z6416,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1956,(R (R Z7486 u16 16) u80 80),Z1956,Z1956⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z5152 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5271,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1023 84),(R Z6470 u88 88),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z2076,(R Z7637 u88 88),Z2076,Z2076⟩,(R u124 Z3309 124)⟩,⟨⟨Z172,(R (R (R Z5761 u39 39) u42 42) u103 103),Z172,Z172⟩,⟨Z1307,Z6678,Z1307,Z1307⟩,(R u49 Z2503 49),Z3644⟩,⟨⟨Z360,(R Z6098 u64 64),Z360,Z360⟩,⟨(R u93 Z1496 93),Z7039,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z4174 u14 14) u56 56)⟩,⟨⟨Z568,(R (R (R Z6302 u16 16) u80 80) u88 88),Z568,Z568⟩,⟨(R Z1788 u39 39),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2933 113),(R (R Z4818 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5439 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),Z6520,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2189,(R Z7768 u64 64),Z2189,Z2189⟩,Z3382⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z5828 u39 39) u48 48) u56 56) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1359,Z6773,Z1359,Z1359⟩,(R u113 Z2521 113),Z3800⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z6146,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u29 Z1554 29),Z7093,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2731,(R Z4354 u56 56)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6338 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1831,(R (R Z7434 u16 16) u80 80),Z1831,Z1831⟩,(R u124 Z3026 124),(R (R Z4983 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5547 u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1143 u88 88),Z6562,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u108 Z2275 108),Z3495⟩,⟨⟨Z289,Z6014,Z289,Z289⟩,⟨Z1413,Z6831,Z1413,Z1413⟩,(R u113 Z2554 113),Z3874⟩,⟨⟨Z504,Z6198,Z504,Z504⟩,⟨(R u93 Z1595 93),Z7266,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2805,(R Z4538 u56 56)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6384,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u108 Z1858 108),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u124 (R u108 Z3086 108) 124),(R Z5050 u48 48)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5664 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1198 u88 88),(R Z6600 u64 64),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 Z2325 109),Z3582⟩,⟨⟨Z331,Z6058,Z331,Z331⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6887,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u49 Z2591 49),(R (R Z4018 u39 39) u103 103)⟩,⟨⟨Z539,(R Z6248 u88 88),Z539,Z539⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7344,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2869,(R (R Z4694 u48 48) u56 56)⟩,⟨⟨(R Z957 u20 20),Z6428,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1963,Z7495,Z1963,Z1963⟩,Z3211,(R (R (R (R Z5167 u14 14) u39 39) u48 48) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5286 u39 39) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1030 84),(R Z6478 u88 88),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 Z2115 109),(R (R Z7651 u64 64) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3319⟩,⟨⟨(R u84 Z179 84),(R (R Z5767 u39 39) u103 103),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1321,Z6696,Z1321,Z1321⟩,(R u113 Z2508 113),Z3651⟩,⟨⟨Z369,(R (R Z6110 u16 16) u80 80),Z369,Z369⟩,⟨Z1500,(R (R (R Z7070 u16 16) u80 80) u88 88),Z1500,Z1500⟩,(R u124 (R u84 Z2663 84) 124),(R (R Z4222 u39 39) u103 103)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z6310 u16 16) u80 80),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1813 u103 103),(R (R Z7415 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R Z2970 u42 42) u60 60),(R Z4854 u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5465 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,(R Z6530 u64 64),Z1107,Z1107⟩,⟨(R u108 Z2220 108),(R Z7796 u64 64),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3422⟩,⟨⟨Z259,Z5958,Z259,Z259⟩,⟨Z1370,(R (R Z6783 u16 16) u80 80),Z1370,Z1370⟩,(R u49 Z2525 49),Z3823⟩,⟨⟨(R u65 Z446 65),Z6158,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1565 29),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2757 u38 38) u56 56),(R (R Z4390 u39 39) u103 103)⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u108 Z1846 108),(R (R Z7439 u16 16) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u124 Z3032 124),(R Z4997 u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5580 u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,Z6570,Z1148,Z1148⟩,(R u124 (R u108 Z2282 108) 124),Z3501⟩,⟨⟨Z294,Z6032,Z294,Z294⟩,⟨Z1425,Z6842,Z1425,Z1425⟩,(R u113 Z2558 113),Z3883⟩,⟨⟨Z509,Z6210,Z509,Z509⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7297 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2818,(R (R Z4560 u39 39) u103 103)⟩,⟨⟨Z883,Z6392,Z883,Z883⟩,⟨Z1863,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1863,Z1863⟩,(R u124 Z3091 124),(R (R Z5093 u14 14) u38 38)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5681 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1204,Z6614,Z1204,Z1204⟩,(R u109 Z2412 109),Z3613⟩,⟨⟨Z343,Z6066,Z343,Z343⟩,⟨(R u93 Z1484 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2605 113),(R Z4036 u56 56)⟩,⟨⟨Z550,Z6258,Z550,Z550⟩,⟨(R Z1736 u42 42),Z7371,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2878,(R (R Z4743 u39 39) u103 103)⟩,⟨⟨(R u84 Z967 84),Z6438,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1972 u110 110),(R (R Z7511 u64 64) u88 88),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3242,(R (R Z5186 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5302,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z6488 u88 88),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2133,Z7689,Z2133,Z2133⟩,Z3339⟩,⟨⟨(R u84 Z184 84),(R (R (R (R Z5792 u38 38) u39 39) u56 56) u103 103),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1347,(R (R Z6749 u16 16) u80 80),Z1347,Z1347⟩,(R u113 Z2512 113),Z3756⟩,⟨⟨Z383,Z6120,Z383,Z383⟩,⟨(R u29 Z1505 29),(R (R Z7080 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u124 Z2671 124),Z4322⟩,⟨⟨Z599,(R (R Z6318 u16 16) u80 80),Z599,Z599⟩,⟨Z1818,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1818,Z1818⟩,(R u124 Z2987 124),(R (R Z4877 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5483 u39 39) u48 48) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z6540,Z1114,Z1114⟩,Z2230,Z3462⟩,⟨⟨Z276,(R (R Z5972 u16 16) u80 80),Z276,Z276⟩,⟨Z1391,(R (R Z6790 u16 16) u80 80),Z1391,Z1391⟩,(R u49 Z2530 49),Z3849⟩,⟨⟨(R Z483 u42 42),(R (R Z6174 u16 16) u80 80),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u29 Z1569 29),(R (R Z7196 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2772,Z4426⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z6356 u88 88),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1850,(R (R Z7444 u16 16) u80 80),Z1850,Z1850⟩,Z3038,(R (R (R Z5021 u38 38) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5603 u48 48),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1160,Z6582,Z1160,Z1160⟩,(R u124 (R u108 Z2288 108) 124),Z3527⟩,⟨⟨Z298,Z6040,Z298,Z298⟩,⟨(R u84 Z1444 84),(R Z6855 u64 64),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u49 Z2577 49),(R Z3980 u14 14)⟩,⟨⟨Z513,Z6224,Z513,Z513⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7305 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2831,(R (R (R Z4592 u38 38) u39 39) u103 103)⟩,⟨⟨(R u84 Z920 84),Z6408,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u109 Z1906 109),(R (R Z7481 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 Z3096 124),(R (R Z5133 u14 14) u48 48)⟩⟩,⟨⟨⟨Z141,(R Z5694 u56 56),Z141,Z141⟩,⟨(R (R Z1227 u20 20) u56 56),Z6624,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,(R u108 Z2466 108),Z3617⟩,⟨⟨(R Z350 u103 103),Z6082,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1488 93),(R (R Z6943 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2615 113),(R Z4122 u14 14)⟩,⟨⟨Z559,Z6272,Z559,Z559⟩,⟨Z1756,(R (R Z7401 u16 16) u80 80),Z1756,Z1756⟩,(R Z2890 u88 88),Z4769⟩,⟨⟨(R u84 Z971 84),(R Z6448 u64 64),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R (R (R Z2051 u38 38) u39 39) u48 48) u56 56),Z7522,(R (R (R (R Z2051 u38 38) u39 39) u48 48) u56 56),(R (R (R (R Z2051 u38 38) u39 39) u48 48) u56 56)⟩,Z3260,(R Z5242 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5254 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1017 84),(R Z6460 u88 88),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2071,(R Z7576 u88 88),Z2071,Z2071⟩,Z3298⟩,⟨⟨(R Z165 u20 20),(R Z5746 u48 48),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1292 93),Z6666,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2495 49),Z3639⟩,⟨⟨Z356,Z6092,Z356,Z356⟩,⟨(R u93 Z1493 93),(R Z6971 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z4156 u14 14) u38 38)⟩,⟨⟨Z564,(R (R Z6296 u16 16) u80 80),Z564,Z564⟩,⟨Z1763,(R (R Z7407 u16 16) u80 80),Z1763,Z1763⟩,(R u113 Z2921 113),Z4814⟩⟩,⟨⟨⟨Z35,Z5433,Z35,Z35⟩,⟨(R u29 Z1044 29),Z6512,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z2177 108),Z7742,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3359⟩,⟨⟨Z194,(R (R (R Z5823 u39 39) u48 48) u103 103),Z194,Z194⟩,⟨Z1356,Z6769,Z1356,Z1356⟩,(R u113 Z2517 113),Z3794⟩,⟨⟨(R Z402 u88 88),Z6136,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1532 93),Z7086,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2708 113),(R Z4336 u38 38)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6332 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1825,(R (R (R Z7431 u16 16) u80 80) u88 88),Z1825,Z1825⟩,Z3016,Z4969⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5527 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,Z6556,Z1139,Z1139⟩,(R u108 Z2269 108),Z3489⟩,⟨⟨Z286,Z5998,Z286,Z286⟩,⟨Z1409,(R Z6823 u88 88),Z1409,Z1409⟩,(R u113 Z2551 113),Z3866⟩,⟨⟨Z501,Z6192,Z501,Z501⟩,⟨(R u93 Z1592 93),Z7240,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2783,(R Z4498 u56 56)⟩,⟨⟨(R Z774 u80 80),Z6368,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u108 Z1855 108),(R (R Z7453 u16 16) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u124 Z3082 124),(R (R Z5037 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5628 u39 39) u56 56) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1195 u88 88),Z6594,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2321 109),Z3550⟩,⟨⟨(R Z323 u39 39),Z6050,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u124 Z1452 124),(R Z6873 u64 64),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2588 49),Z4010⟩,⟨⟨Z525,Z6242,Z525,Z525⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7332 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2839 u103 103),(R (R (R Z4631 u39 39) u48 48) u103 103)⟩,⟨⟨Z927,Z6418,Z927,Z927⟩,⟨Z1957,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1957,Z1957⟩,(R u109 (R u93 Z3150 93) 109),(R Z5156 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5279 u38 38),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1024 84),(R Z6472 u88 88),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z2079 u103 103),(R Z7638 u88 88),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R Z3314 u126 126)⟩,⟨⟨(R u84 Z173 84),(R (R Z5762 u39 39) u103 103),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1309,Z6680,Z1309,Z1309⟩,(R u49 Z2505 49),Z3645⟩,⟨⟨Z363,Z6102,Z363,Z363⟩,⟨(R u93 Z1497 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z4186 u14 14)⟩,⟨⟨Z573,(R (R (R Z6304 u16 16) u80 80) u88 88),Z573,Z573⟩,⟨Z1789,(R (R (R Z7411 u16 16) u80 80) u88 88),Z1789,Z1789⟩,Z2942,(R Z4821 u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5442,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),Z6522,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2209,Z7770,Z2209,Z2209⟩,Z3385⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5831 u39 39) u48 48) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1360,(R (R Z6779 u16 16) u80 80),Z1360,Z1360⟩,Z2522,Z3811⟩,⟨⟨(R u1 Z408 1),Z6150,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1555 29),(R (R Z7173 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2734,Z4370⟩,⟨⟨Z714,(R (R Z6340 u16 16) u80 80),Z714,Z714⟩,⟨Z1834,(R (R Z7435 u16 16) u80 80),Z1834,Z1834⟩,(R u124 Z3029 124),Z4985⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5554 u38 38) u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1144 u88 88),Z6564,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u124 (R u108 Z2276 108) 124),Z3496⟩,⟨⟨Z290,Z6022,Z290,Z290⟩,⟨Z1414,Z6833,Z1414,Z1414⟩,(R u113 Z2555 113),Z3875⟩,⟨⟨Z506,Z6200,Z506,Z506⟩,⟨Z1606,(R (R Z7293 u16 16) u80 80),Z1606,Z1606⟩,(R (R Z2810 u39 39) u56 56),(R Z4556 u38 38)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6386,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u108 Z1859 108),(R (R Z7462 u16 16) u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u124 (R u108 Z3088 108) 124),(R Z5063 u14 14)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5666,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1199 u88 88),Z6606,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2326 109),Z3589⟩,⟨⟨Z332,Z6060,Z332,Z332⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z6932 u16 16) u80 80),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u113 Z2602 113),(R (R Z4020 u39 39) u103 103)⟩,⟨⟨Z541,Z6252,Z541,Z541⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7345,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2871,(R (R Z4696 u48 48) u56 56)⟩,⟨⟨(R Z958 u20 20),Z6430,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1966,(R Z7501 u88 88),Z1966,Z1966⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z5174 u14 14) u42 42) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5287 u39 39) u48 48) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1031 84),(R Z6482 u88 88),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z2116 109),(R (R Z7677 u64 64) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3320⟩,⟨⟨Z180,(R Z5775 u56 56),Z180,Z180⟩,⟨Z1322,Z6704,Z1322,Z1322⟩,(R u113 Z2509 113),Z3689⟩,⟨⟨Z372,(R (R Z6112 u16 16) u80 80),Z372,Z372⟩,⟨(R u29 Z1501 29),(R (R Z7071 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u124 Z2665 124),Z4314⟩,⟨⟨Z593,(R (R Z6312 u16 16) u80 80),Z593,Z593⟩,⟨(R Z1814 u103 103),(R (R Z7417 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u124 Z2975 124),(R Z4859 u38 38)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5469 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,Z6534,Z1108,Z1108⟩,⟨(R u108 Z2223 108),Z7806,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3427⟩,⟨⟨(R Z268 u14 14),Z5962,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1380,(R (R Z6784 u16 16) u80 80),Z1380,Z1380⟩,(R u49 Z2526 49),Z3825⟩,⟨⟨(R u65 Z447 65),Z6162,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1566 29),(R (R Z7191 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2763,(R (R Z4392 u39 39) u103 103)⟩,⟨⟨(R Z722 u110 110),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1847,(R (R Z7441 u16 16) u80 80),Z1847,Z1847⟩,(R u124 Z3034 124),(R Z5007 u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5592,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1154,Z6572,Z1154,Z1154⟩,(R u124 (R u108 Z2284 108) 124),Z3503⟩,⟨⟨Z295,Z6034,Z295,Z295⟩,⟨(R (R Z1437 u20 20) u60 60),Z6846,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,Z2574,Z3885⟩,⟨⟨Z510,Z6218,Z510,Z510⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7298 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2820,(R Z4562 u42 42)⟩,⟨⟨(R Z905 u20 20),(R Z6398 u64 64),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u108 Z1864 108),(R (R Z7475 u16 16) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u124 (R u108 Z3092 108) 124),(R (R Z5111 u14 14) u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5682 u39 39) u48 48) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1209,Z6616,Z1209,Z1209⟩,(R u109 Z2420 109),Z3614⟩,⟨⟨Z347,Z6068,Z347,Z347⟩,⟨(R u93 Z1485 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2612 113),Z4062⟩,⟨⟨Z551,Z6260,Z551,Z551⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z7398 u16 16) u80 80),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z2880,(R Z4753 u14 14)⟩,⟨⟨(R u84 Z968 84),Z6440,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1974 u110 110),Z7513,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3257,(R Z5217 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5418,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z6494,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u108 Z2164 108),Z7691,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3351⟩,⟨⟨Z185,(R (R (R Z5797 u38 38) u42 42) u48 48),Z185,Z185⟩,⟨Z1348,Z6755,Z1348,Z1348⟩,(R u113 Z2513 113),Z3763⟩,⟨⟨Z386,(R Z6122 u88 88),Z386,Z386⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u124 (R u84 Z2672 84) 124),Z4326⟩,⟨⟨(R u108 Z600 108),(R (R Z6320 u16 16) u80 80),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1819,(R (R (R Z7423 u16 16) u80 80) u88 88),Z1819,Z1819⟩,(R u124 Z2988 124),(R (R (R Z4878 u39 39) u48 48) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5484 u39 39) u56 56) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1117,Z6546,Z1117,Z1117⟩,Z2231,Z3463⟩,⟨⟨Z281,Z5974,Z281,Z281⟩,⟨Z1394,(R (R Z6791 u16 16) u80 80),Z1394,Z1394⟩,(R u49 Z2531 49),Z3850⟩,⟨⟨Z491,(R (R Z6176 u16 16) u80 80),Z491,Z491⟩,⟨(R u93 Z1580 93),(R (R Z7199 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2773,(R (R Z4438 u39 39) u103 103)⟩,⟨⟨Z768,Z6358,Z768,Z768⟩,⟨Z1851,(R (R Z7445 u16 16) u80 80),Z1851,Z1851⟩,Z3042,(R (R Z5030 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5609 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1165,Z6586,Z1165,Z1165⟩,(R u108 Z2290 108),Z3528⟩,⟨⟨Z299,(R (R Z6042 u16 16) u80 80),Z299,Z299⟩,⟨(R u124 Z1446 124),Z6857,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u49 Z2578 49),Z3990⟩,⟨⟨Z518,Z6228,Z518,Z518⟩,⟨(R Z1655 u80 80),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2834 u103 103),(R (R Z4594 u38 38) u42 42)⟩,⟨⟨(R u84 Z921 84),Z6410,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1920 u103 103),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 (R u108 Z3097 108) 124),(R (R Z5143 u14 14) u48 48)⟩⟩,⟨⟨⟨Z159,(R (R Z5709 u39 39) u103 103),Z159,Z159⟩,⟨(R u29 Z1255 29),Z6654,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u108 Z2467 108),Z3619⟩,⟨⟨(R Z351 u103 103),Z6084,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1489 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2616 113),(R Z4130 u14 14)⟩,⟨⟨Z560,Z6280,Z560,Z560⟩,⟨Z1759,(R (R Z7402 u16 16) u80 80),Z1759,Z1759⟩,(R Z2891 u88 88),Z4799⟩,⟨⟨(R u84 Z972 84),(R Z6452 u88 88),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),Z7525,(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,Z3261,Z5248⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21361 ok21361)
