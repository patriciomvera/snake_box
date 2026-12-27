import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s23173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080930868) (lf 57349) (lf 57349)) (node (lf 15772016811) (lf 139652204838996) (lf 15772016811) (lf 15772016811)) (node (lf 62127843418185) (lf 1130522267685158992) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211053) (lf 8707908129171172032550) (lf 7584211053) (lf 7584211053))) (node (node (lf 10268778631) (lf 7527046284777389129752) (lf 10268778631) (lf 10268778631)) (node (lf 9002857885867424645268) (lf 1130511268005314572) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 7305739390291907379208) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577667257) (lf 8781713137456840015942) (lf 16577667257) (lf 16577667257))) (node (node (lf 117110136283283) (lf 9371810767442782191646) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592303) (lf 828747553654112278) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 9932505108) (lf 17114603743) (lf 17114603743)) (lf 3457325)) (node (node (lf 1286299) (lf 131953073193006) (lf 1286299) (lf 1286299)) (node (lf 48933703852103) (lf 1130533259983028262) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 114361557975096) (lf 6912794663) (lf 6912794663)) (lf 3187075))) (node (node (node (lf 1204363) (lf 1144019869408149568) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 1130480481410842632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 1108013062084804712) (lf 14430150867) (lf 14430150867)) (node (lf 7584161841) (lf 1071965570347876400) (lf 7584161841) (lf 7584161841))) (node (node (lf 11610988683) (lf 123155503644696) (lf 11610988683) (lf 11610988683)) (node (lf 1515577) (lf 698140415144149006) (lf 1515577) (lf 1515577)) (node (lf 12691792317210304249880) (lf 8781541966586139164680) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 8523800687)) (node (node (lf 1237015) (lf 7527082324569524437036) (lf 1237015) (lf 1237015)) (node (lf 4362543153) (lf 1269808) (lf 4362543153) (lf 4362543153)) (node (lf 843877) (lf 9076680871163843870740) (lf 843877) (lf 843877)) (lf 3293511)) (node (node (lf 999886538786652302) (lf 123157382692916) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 99135754527523827993837576) (lf 138003205521456) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16175145191) (lf 129755660517446) (lf 16175145191) (lf 16175145191)) (lf 900827138058944536))) (node (node (node (lf 11074084997) (lf 1080976073842098252) (lf 11074084997) (lf 11074084997)) (node (lf 3288719405) (lf 882790748243132424) (lf 3288719405) (lf 3288719405)) (node (lf 119311307530389) (lf 7305586267904576503816) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880275) (lf 8560181064089500958776) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 7895981168451274506268) (lf 11745222795) (lf 11745222795)) (node (lf 1564861) (lf 1130533258372415502) (lf 1564861) (lf 1564861)) (node (lf 15101272217) (lf 108861046964236) (lf 15101272217) (lf 15101272217)) (lf 3260675)) (node (node (lf 10671546503) (lf 112161729380396) (lf 10671546503) (lf 10671546503)) (node (lf 1613893) (lf 15973179502) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 8707745990788493377558) (lf 1925315) (lf 1925315)) (lf 3359067)) (node (node (lf 810742502000967812) (lf 139650862661696) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128106595131529) (lf 972878684984377400) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315497005) (lf 134156257230956) (lf 7315497005) (lf 7315497005)) (lf 954852741669879836))) (node (node (node (lf 4764917767) (lf 1144030864524427348) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337364) (lf 1107970729612066824) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 738665108900970504) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975260759) (lf 9076734940747651481668) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1543675923) (lf 139648446742556) (lf 1543675923) (lf 1543675923)) (node (lf 4362575925) (lf 936833944576983060) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 118756785979406) (lf 2056395) (lf 2056395)) (lf 3195157)) (node (node (lf 10330573028832560971784) (lf 105564793733166) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12027736550504451858498) (lf 1107975678689460260) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241477) (lf 127554489745446) (lf 15638241477) (lf 15638241477)) (lf 3309933)) (node (node (lf 7046897703) (lf 131954818023496) (lf 7046897703) (lf 7046897703)) (node (lf 59928551661581) (lf 1130533261996294212) (lf 59928551661581) (lf 59928551661581)) (node (lf 110621361578709332567834670) (lf 8560172045895129923620) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 918828887084204067)))) (node (node (node (node (lf 155655) (lf 900825489529700416) (lf 155655) (lf 155655)) (node (lf 59926672416805) (lf 131956428636256) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396716473473078755400) (lf 1044953871208480856) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913489) (lf 972878680487821360) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13490135177) (lf 95667712540696) (lf 13490135177) (lf 13490135177)) (node (lf 16577405095) (lf 972862741059141644) (lf 16577405095) (lf 16577405095)) (node (lf 53332287348821) (lf 7305793433487435923464) (lf 53332287348821) (lf 53332287348821)) (node (lf 15638143161) (lf 8781695128555888640080) (lf 15638143161) (lf 15638143161))) (node (node (lf 99516071190661) (lf 7896125284738862252062) (lf 99516071190661) (lf 99516071190661)) (node (lf 8523341871) (lf 1130512368188047382) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 114359142055956) (lf 17114587295) (lf 17114587295)) (lf 3408193)) (node (node (lf 10478020865789331144716) (lf 105565196386356) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 48933166964745) (lf 1130537658029604902) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 135252279214136) (lf 15638257831) (lf 15638257831)) (lf 3441021))) (node (node (node (lf 7158066364012550996100) (lf 13423108168) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 1130484879457419272) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 1130537662861443182) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 1071971067906097200) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10537246853) (lf 8265096191712208519192) (lf 10537246853) (lf 10537246853)) (node (lf 4362543129) (lf 747682759824424974) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509769) (lf 8560226073697495678984) (lf 123709622509769) (lf 123709622509769)) (lf 1148555359906676926)) (node (node (lf 10256777027746147745798) (lf 9371756731943835041836) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 106115624304824) (lf 13154607172) (lf 106115624304824) (lf 106115624304824)) (node (lf 942187) (lf 90170020102166) (lf 942187) (lf 942187)) (lf 3211601)) (node (node (lf 303139) (lf 8265105214304626065460) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 138004547862576) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145161) (lf 127557308317776) (lf 16175145161) (lf 16175145161)) (lf 954870333587488792))) (node (node (node (lf 13221601413) (lf 15033172035) (lf 13221601413) (lf 13221601413)) (node (lf 4362477613) (lf 936833943771676680) (lf 4362477613) (lf 4362477613)) (node (lf 134704738771141) (lf 9127198728) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679253) (lf 8781713129760258621496) (lf 7852679253) (lf 7852679253))) (node (node (lf 783713206178758790) (lf 7896017197248293535772) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056381) (lf 698140415546802196) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 135249326424076) (lf 1827037) (lf 1827037)) (lf 3449251)) (node (node (lf 1253401) (lf 9371864818334892130348) (lf 1253401) (lf 1253401)) (node (lf 97926681079912863791333380) (lf 16846340214) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 101166076067876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408225)) (node (node (lf 10847144907794593103878) (lf 8265105220901695832128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107668906121) (lf 1071957876786708536) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057823949) (lf 747687701318516772) (lf 132507057823949) (lf 132507057823949)) (lf 864780749256523806))) (node (node (node (lf 11208302727) (lf 1080981571400237142) (lf 11208302727) (lf 11208302727)) (node (lf 103916265447589) (lf 698139315498287116) (lf 103916265447589) (lf 103916265447589)) (node (lf 103366625961301253300994070) (lf 747672308155727880) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880279) (lf 8707908145663846449220) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 9372026939125384740892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074909) (lf 1130531059751780372) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 6125057700878335901710) (lf 15101305037) (lf 15101305037)) (lf 3424537)) (node (node (lf 119307280507017) (lf 9371810776238875213870) (lf 119307280507017) (lf 119307280507017)) (node (lf 127008023060679) (lf 1130504672680280102) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 135251071254566) (lf 15906676901) (lf 15906676901)) (lf 3309935)) (node (node (lf 7046832165) (lf 9371900862525073948744) (lf 7046832165) (lf 7046832165)) (node (lf 130306155323589) (lf 1130538759554515012) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735783) (lf 8707836070477622345764) (lf 140203907735783) (lf 140203907735783)) (lf 13087637548)))) (node (node (node (node (lf 1138821) (lf 12885450816) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 8855401042256591503444) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353741) (lf 1130537661385048152) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 972885277557686320) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13624254603) (lf 105563317338136) (lf 13624254603) (lf 13624254603)) (node (lf 12819161239) (lf 1062934733606715404) (lf 12819161239) (lf 12819161239)) (node (lf 53332287348761) (lf 8707745983091911983112) (lf 53332287348761) (lf 53332287348761)) (node (lf 1108019664322756792) (lf 8781713147352444665944) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 117108525670533) (lf 139648580960286) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575583) (lf 1130531059885998102) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179345) (lf 135249863294996) (lf 123710025179345) (lf 123710025179345)) (lf 3227973)) (node (node (lf 121506572181645) (lf 9371810779537410097204) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120437257) (lf 138001057775664) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 127556503011396) (lf 16577781959) (lf 16577781959)) (lf 1597475))) (node (node (node (lf 4630585349) (lf 963880284506996808) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 16845438984) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 81372987424776) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124990184) (lf 1062977062656868400) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13758603405) (lf 7526983236581629083676) (lf 13758603405) (lf 13758603405)) (node (lf 12953526425) (lf 828747553117241358) (lf 12953526425) (lf 12953526425)) (node (lf 14564384921) (lf 8560262102494514708488) (lf 14564384921) (lf 14564384921)) (lf 8523751521)) (node (node (lf 87421443301511) (lf 7896071249239915102252) (lf 87421443301511) (lf 87421443301511)) (node (lf 565315) (lf 13959913552) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 114359276273686) (lf 1990885) (lf 1990885)) (lf 3424597)) (node (node (lf 1400995) (lf 7822320312737077985344) (lf 1400995) (lf 1400995)) (node (lf 128107668906183) (lf 138005084799024) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 127557845188696) (lf 16040960235) (lf 16040960235)) (lf 1143997876692082712))) (node (node (node (lf 1105927) (lf 16107044931) (lf 1105927) (lf 1105927)) (node (lf 12148170899) (lf 1044920334828765192) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 114358336749576) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 8707755023276515573828) (lf 16443662549) (lf 16443662549))) (node (node (lf 14026907785) (lf 7896071240443822080028) (lf 14026907785) (lf 14026907785)) (node (lf 2056383) (lf 747682760227078164) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 7305739392490930634764) (lf 1810587) (lf 1810587)) (lf 3326217)) (node (node (lf 31337759301641) (lf 139649520484396) (lf 31337759301641) (lf 31337759301641)) (node (lf 117111478853765) (lf 882795697320525860) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 118758262374436) (lf 7047258181) (lf 7047258181)) (lf 3178857)) (node (node (lf 3288653861) (lf 9371954901322555981888) (lf 3288653861) (lf 3288653861)) (node (lf 8560262142083443769480) (lf 1130512371275055172) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080994218402152620) (lf 9002758795676143108132) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 1080971123556745246))) (node (node (node (lf 13355835527) (lf 1080987068958376032) (lf 13355835527) (lf 13355835527)) (node (lf 103915996881045) (lf 738675560435449868) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881991) (lf 828737101985349640) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023655) (lf 8707800060372300988486) (lf 2023655) (lf 2023655))) (node (node (lf 46732801155093) (lf 95668115193886) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953559221) (lf 1130538756333289492) (lf 12953559221) (lf 12953559221)) (node (lf 14832738461) (lf 8560027918612425900046) (lf 14832738461) (lf 14832738461)) (lf 3473693)) (node (node (lf 119309428007049) (lf 9371846805035894243374) (lf 119309428007049) (lf 119309428007049)) (node (lf 1035937878814244998) (lf 1130512369261789222) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 13959299120) (lf 1892455) (lf 1892455)) (lf 3277173)) (node (node (lf 3825606665) (lf 123158993305676) (lf 3825606665) (lf 3825606665)) (node (lf 8707854109071898132676) (lf 1130522267014070342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452463) (lf 972868784883105830) (lf 140203773452463) (lf 140203773452463)) (lf 1080971124496269356)))) (node (node (node (node (lf 1138823) (lf 963875879145463872) (lf 1138823) (lf 1138823)) (node (lf 846771849111306380) (lf 9371954913417183887446) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206729) (lf 1071984265065775208) (lf 15101206729) (lf 15101206729)) (node (lf 7584194641) (lf 936857579513495600) (lf 7584194641) (lf 7584194641))) (node (node (lf 1155085) (lf 109961363914776) (lf 1155085) (lf 1155085)) (node (lf 1107989974287270038) (lf 1098963530625744908) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332287234073) (lf 7674737322161552801800) (lf 53332287234073) (lf 53332287234073)) (lf 2056435)) (node (node (lf 7822230220957885309074) (lf 95669054717996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2089151) (lf 1130537656955863062) (lf 2089151) (lf 2089151)) (node (lf 123709958095064) (lf 7231952420594004721684) (lf 123709958095064) (lf 123709958095064)) (lf 3162439)) (node (node (lf 990895282651873420) (lf 7896125296833490157620) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57730333810761) (lf 138001997414448) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 135253084520516) (lf 1908841) (lf 1908841)) (lf 864780748853870616))) (node (node (node (lf 4630683653) (lf 13691805772) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260774) (lf 85221278351368) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544182333624451366932) (lf 8781316786604770230280) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132506990739664) (lf 7674728341350577111096) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 7527046286980775231620) (lf 7084324429206577840156) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416622745) (lf 1130512367651176462) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 6051171644292049518604) (lf 14564368585) (lf 14564368585)) (lf 794689)) (node (node (lf 118207768879239) (lf 109962706092076) (lf 118207768879239) (lf 118207768879239)) (node (lf 1614019) (lf 15570526312) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 135249997512726) (lf 1990887) (lf 1990887)) (lf 3424599)) (node (node (lf 88255274414894044026257412) (lf 116561118134336) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107132035269) (lf 1130511270958104632) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 129757942218856) (lf 1941613) (lf 1941613)) (lf 864780749122306076))) (node (node (node (lf 4764803079) (lf 17047249022) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 1071941932593037320) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 130851011411976) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443416757) (lf 7969930296323065118788) (lf 16443416757) (lf 16443416757))) (node (node (lf 13959807116) (lf 8855355975473992138780) (lf 13959807116) (lf 13959807116)) (node (lf 1400987) (lf 1130504671472320532) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 90169483231246) (lf 1826971) (lf 1826971)) (lf 3293453)) (node (node (lf 48929945329673) (lf 9371954890327439704108) (lf 48929945329673) (lf 48929945329673)) (node (lf 8412634141899923931268) (lf 1044925283906158628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 135250937036836) (lf 7852564517) (lf 7852564517)) (lf 3178861)) (node (node (lf 3825606695) (lf 8855355999663247949896) (lf 3825606695) (lf 3825606695)) (node (lf 1679437) (lf 1130522266879852612) (lf 1679437) (lf 1679437)) (node (lf 1080994217999302828) (lf 1098968476816900132) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 878297596391964716))) (node (node (node (lf 7305658333200028598407) (lf 6346382606463792283672) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857885867424759972) (lf 137998104920076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 972852292208689160) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577896665) (lf 8707836089169320017990) (lf 16577896665) (lf 16577896665))) (node (node (lf 99516071190675) (lf 7527136360068471586846) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685058205) (lf 747682760361295894) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 8781623034677966864398) (lf 6510338079) (lf 6510338079)) (lf 3408159)) (node (node (lf 972878684850667656) (lf 8855355985369596788782) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 44535120453701) (lf 1130522264866586662) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 15972810800) (lf 7047274535) (lf 7047274535)) (lf 3252619)) (node (node (lf 11745468587) (lf 8855401037858544992332) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 1130534361642156102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144046262788341934) (lf 7969876236634862157862) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 11678277678))))) (node (node (node (node (node (lf 90117) (lf 954862087988478004) (lf 90117) (lf 90117)) (node (lf 8633859947400709554314) (lf 123159664394326) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192781) (lf 1130531063778312272) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 882806686598234160) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13490004103) (lf 7895981166252251250712) (lf 13490004103) (lf 13490004103)) (node (lf 12416606375) (lf 891797947766325260) (lf 12416606375) (lf 12416606375)) (node (lf 9076798002144061472918) (lf 7674674271766769500168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443580633) (lf 8560262142076933308496) (lf 16443580633) (lf 16443580633))) (node (node (lf 86321931657349) (lf 109961766567966) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362592287) (lf 1130504671606538262) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 101165002326036) (lf 15101321375) (lf 15101321375)) (lf 3424565)) (node (node (lf 1302683) (lf 139649654702126) (lf 1302683) (lf 1302683)) (node (lf 57729796874311) (lf 1071947981182058534) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 118759604551736) (lf 16040927463) (lf 16040927463)) (lf 3219847))) (node (node (node (lf 1597579) (lf 1144021520621748288) (lf 1597579) (lf 1597579)) (node (lf 1062952877763625100) (lf 698136016694919176) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309199059) (lf 1130538761970434152) (lf 16309199059) (lf 16309199059)) (node (lf 62129454063665) (lf 972891874627551280) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13758472331) (lf 131951596797976) (lf 13758472331) (lf 13758472331)) (node (lf 4362543157) (lf 1130485979371716622) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509781) (lf 9002902895471056437256) (lf 123709622509781) (lf 123709622509781)) (lf 1148555360443678942)) (node (node (lf 17044108140563) (lf 7822230229749414133804) (lf 17044108140563) (lf 17044108140563)) (node (lf 11806208975238779568176) (lf 2056240) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876645) (lf 8781541973183208931348) (lf 876645) (lf 876645)) (lf 3342663)) (node (node (lf 999903581552459926) (lf 131953475846196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 114912455614661) (lf 127553751547952) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 130855172161606) (lf 132506789404873) (lf 132506789404873)) (lf 918823944382414872))) (node (node (node (lf 13221568645) (lf 1144026468625399884) (lf 13221568645) (lf 13221568645)) (node (lf 35737416622125) (lf 1130511267736879112) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704470319301) (lf 7674521149379438624776) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 7969930289725995352120) (lf 16309182643) (lf 16309182643))) (node (node (lf 10671480967) (lf 9371720694350722990108) (lf 10671480967) (lf 10671480967)) (node (lf 1548467) (lf 1071941932995690510) (lf 1548467) (lf 1548467)) (node (lf 14564270233) (lf 118756651761676) (lf 14564270233) (lf 14564270233)) (lf 3285391)) (node (node (lf 14429708439) (lf 7822338316140471222316) (lf 14429708439) (lf 14429708439)) (node (lf 46734412161093) (lf 16846274670) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 7674737329858134196246) (lf 1925283) (lf 1925283)) (lf 3391835)) (node (node (lf 1026919682631049378) (lf 7896161332227578953792) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107668971721) (lf 1044936279022436408) (lf 128107668971721) (lf 128107668971721)) (node (lf 110016382146554406048989228) (lf 135255768875116) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 1144003926019784732))) (node (node (node (lf 4765048839) (lf 1144030862041055299) (lf 4765048839) (lf 4765048839)) (node (lf 101716973740197) (lf 1130538755527983112) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 6789140484234552836104) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798732086116386390102) (lf 8560262135479863541828) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10134659219) (lf 7896161312436369653788) (lf 10134659219) (lf 10134659219)) (node (lf 4362575901) (lf 972862741596012564) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 127552879132686) (lf 1663131) (lf 1663131)) (lf 3277077)) (node (node (lf 84122774184073) (lf 7822284274044454305838) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027664485213765386246) (lf 91269867372582) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241445) (lf 129753513033766) (lf 15638241445) (lf 15638241445)) (lf 3162479)) (node (node (lf 7046750217) (lf 139651399532616) (lf 7046750217) (lf 7046750217)) (node (lf 114912724082885) (lf 1130534361507938372) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143666995246) (lf 7969885242734605287460) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 918828892922937388)))) (node (node (node (node (lf 286727) (lf 900827140743299136) (lf 286727) (lf 286727)) (node (lf 59926672416781) (lf 139653010145376) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085556937) (lf 1130531064315183192) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913457) (lf 1044936275599491120) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 900803497552822404) (lf 7084360455804573614104) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16577405079) (lf 1130522263121756172) (lf 16577405079) (lf 16577405079)) (node (lf 48934106603593) (lf 7674728314962298044424) (lf 48934106603593) (lf 48934106603593)) (node (lf 135256306680024) (lf 8781713142954398154832) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 117108257235077) (lf 9371864810638310735902) (lf 117108257235077) (lf 117108257235077)) (node (lf 8523341855) (lf 1130517865746268182) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 118757188632596) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 1279055281468424212) (lf 7822284277342989189172) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 57729259986953) (lf 1107976778201088038) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 108864805060676) (lf 16577847527) (lf 16577847527)) (lf 3506557))) (node (node (node (lf 1089541) (lf 13423370312) (lf 1089541) (lf 1089541)) (node (lf 61026184060943) (lf 698140414741495816) (lf 61026184060943) (lf 61026184060943)) (node (lf 8929188018558074372242) (lf 1130538762373087342) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074449) (lf 1044953867785797680) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11610988677) (lf 9371900836136794882072) (lf 11610988677) (lf 11610988677)) (node (lf 12953526453) (lf 1130494775464869902) (lf 12953526453) (lf 12953526453)) (node (lf 15101272279) (lf 8707800026287440527368) (lf 15101272279) (lf 15101272279)) (lf 1040497)) (node (node (lf 87421443301523) (lf 7527136367765052981292) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953567420) (lf 16845930564) (lf 12953567420) (lf 12953567420)) (node (lf 106994141370981130044981282) (lf 101165136543766) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244369)) (node (node (lf 319523) (lf 9371954894725486215220) (lf 319523) (lf 319523)) (node (lf 119311039013063) (lf 130852286480432) (lf 119311039013063) (lf 119311039013063)) (node (lf 1080992019110461640) (lf 129756331606096) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 1080953530968047640))) (node (node (node (lf 11074183301) (lf 15033983072) (lf 11074183301) (lf 11074183301)) (node (lf 7583703085) (lf 1130517864806744072) (lf 7583703085) (lf 7583703085)) (node (lf 119311307415701) (lf 101164197019656) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852564565) (lf 7674737355146901635140) (lf 7852564565) (lf 7852564565))) (node (node (lf 9597722761) (lf 8264952078723155656732) (lf 9597722761) (lf 9597722761)) (node (lf 1564851) (lf 10403086356) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 7969732107153134878732) (lf 1810643) (lf 1810643)) (lf 3514795)) (node (node (lf 13745439023113) (lf 116559775957036) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681115941660810297348) (lf 747687708499165220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 107763145932836) (lf 1876069) (lf 1876069)) (lf 3162467)) (node (node (lf 11745419399) (lf 8855401031261475225664) (lf 11745419399) (lf 11745419399)) (node (lf 8560262142083443769540) (lf 1130537659237564472) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507057823917) (lf 6789149506826970382372) (lf 132507057823917) (lf 132507057823917)) (lf 864777994370547742))) (node (node (node (lf 13355786375) (lf 1144031961552699459) (lf 13355786375) (lf 13355786375)) (node (lf 101716973625493) (lf 1130484879725854732) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 6789149491433807593480) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023667) (lf 8781713136357328388164) (lf 2023667) (lf 2023667))) (node (node (lf 1220629) (lf 7822194193255813709854) (lf 1220629) (lf 1220629)) (node (lf 499765) (lf 1130533258775068692) (lf 499765) (lf 499765)) (node (lf 15101304989) (lf 6789140487533087719438) (lf 15101304989) (lf 15101304989)) (lf 3375389)) (node (node (lf 119309428007063) (lf 7527172397661583638574) (lf 119309428007063) (lf 119309428007063)) (node (lf 127008023044231) (lf 882796796832153638) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547845) (lf 12348489776) (lf 16443547845) (lf 16443547845)) (lf 3342703)) (node (node (lf 3825508361) (lf 8265105225299742343240) (lf 3825508361) (lf 3825508361)) (node (lf 114912724033677) (lf 936857584546742342) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192058031) (lf 828753594659766310) (lf 132507192058031) (lf 132507192058031)) (lf 954857689941966892)))) (node (node (node (node (lf 1204357) (lf 13087801408) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 9371909876321398472788) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206733) (lf 1130538760896692312) (lf 15101206733) (lf 15101206733)) (node (lf 7584194665) (lf 1044942872669356080) (lf 7584194665) (lf 7584194665))) (node (node (lf 11476787339) (lf 7822284261949826400280) (lf 11476787339) (lf 11476787339)) (node (lf 16577257623) (lf 1130533258238197772) (lf 16577257623) (lf 16577257623)) (node (lf 48934106505241) (lf 8781532959386884407304) (lf 48934106505241) (lf 48934106505241)) (node (lf 135255501242552) (lf 8781713156148537688168) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 117110136283269) (lf 9371900839435329765406) (lf 117110136283269) (lf 117110136283269)) (node (lf 17114341567) (lf 1130533258909286422) (lf 17114341567) (lf 17114341567)) (node (lf 123709890961617) (lf 6789140490831622602772) (lf 123709890961617) (lf 123709890961617)) (lf 3260741)) (node (node (lf 846763051944411276) (lf 109963242962996) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57730333745221) (lf 107762541953072) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 129755526299716) (lf 16577781927) (lf 16577781927)) (lf 131954482479139))) (node (node (node (lf 1409392645) (lf 1080973874818842696) (lf 1409392645) (lf 1409392645)) (node (lf 131404458746023) (lf 738675560167014408) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610133) (lf 7231790284410349322248) (lf 64327403610133) (lf 64327403610133)) (node (lf 1085498367919587536) (lf 1071984262045827120) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13758734477) (lf 8855148809891132719132) (lf 13758734477) (lf 13758734477)) (node (lf 1581241) (lf 882790748645785614) (lf 1581241) (lf 1581241)) (node (lf 123709622493385) (lf 8707836055084459556872) (lf 123709622493385) (lf 123709622493385)) (lf 8523751489)) (node (node (lf 10671562903) (lf 8265006130714777223212) (lf 10671562903) (lf 10671562903)) (node (lf 581699) (lf 16846028880) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 118757322850326) (lf 1876163) (lf 1876163)) (lf 3473749)) (node (node (lf 1466531) (lf 112163071557696) (lf 1466531) (lf 1466531)) (node (lf 119310502125705) (lf 135250333057072) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726059) (lf 129756868477016) (lf 15906726059) (lf 15906726059)) (lf 1144021517937393688))) (node (node (node (lf 1006706695) (lf 16107724912) (lf 1006706695) (lf 1006706695)) (node (lf 16308936883) (lf 1130531058946473992) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406084) (lf 118756383326216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662517) (lf 8781541999571487998020) (lf 16443662517) (lf 16443662517))) (node (node (lf 9530605704) (lf 8265006121918684200988) (lf 9530605704) (lf 9530605704)) (node (lf 1466539) (lf 1130494775867523092) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 8707836057283482812428) (lf 1827027) (lf 1827027)) (lf 3178765)) (node (node (lf 48929945346057) (lf 8855392013067104190508) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377247941) (lf 891802896575283236) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 127554355527716) (lf 7852630117) (lf 7852630117)) (lf 3211625)) (node (node (lf 3825524773) (lf 9372026958916594040896) (lf 3825524773) (lf 3825524773)) (node (lf 8560262142083443753096) (lf 936856485035114564) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8855504637150434525356) (lf 828752495148138532) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1144001175226966046))) (node (node (node (lf 11208417415) (lf 1144037461594194016) (lf 11208417415) (lf 11208417415)) (node (lf 134702859460757) (lf 747682759690207244) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415303) (lf 882780298319101960) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023639) (lf 9002947965552190685254) (lf 2023639) (lf 2023639))) (node (node (lf 46732801187861) (lf 8264925058224903012382) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559213) (lf 10403102742) (lf 12953559213) (lf 12953559213)) (node (lf 1008927826794610844) (lf 9002749776382260445198) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3490077)) (node (node (lf 972861642219094152) (lf 7822338317239982850094) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8486466154191170060422) (lf 936839992360697894) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 14496235568) (lf 7449944167) (lf 7449944167)) (lf 3309941)) (node (node (lf 7046897713) (lf 131955086458956) (lf 7046897713) (lf 7046897713)) (node (lf 8117504253868195217548) (lf 1044943975603830854) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788374758) (lf 1044926379994775590) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 1144021519279570988)))) (node (node (node (node (lf 1204359) (lf 963877535526600768) (lf 1204359) (lf 1204359)) (node (lf 1062952877763674276) (lf 9372026971011221946454) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16174948553) (lf 1130534363923857512) (lf 16174948553) (lf 16174948553)) (node (lf 7584194609) (lf 972886377069330480) (lf 7584194609) (lf 7584194609))) (node (node (lf 42334217805837) (lf 7822320290746845429784) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107986675349635222) (lf 1130537656284774412) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12691792317210438565960) (lf 7969885227341442498568) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 2056427)) (node (node (lf 7822230218758660702340) (lf 8264925065921484406828) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226783) (lf 11007123492) (lf 12819226783) (lf 12819226783)) (node (lf 123709958095056) (lf 7305739396888977145876) (lf 123709958095056) (lf 123709958095056)) (lf 3211591)) (node (node (lf 10551960965571011592206) (lf 8265060178308352278580) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 48933703852041) (lf 114359611818032) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258185) (lf 114362497499206) (lf 7047258185) (lf 7047258185)) (lf 864774695835664408))) (node (node (node (lf 4630814725) (lf 954875282128011340) (lf 4630814725) (lf 4630814725)) (node (lf 1071952929991475342) (lf 137997836484616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308436063486623764) (lf 9002677715489687502856) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1990771) (lf 7969876246530466807864) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 7527046286976412385308) (lf 1171471) (lf 1171471)) (node (lf 12953526425) (lf 1130517865209397262) (lf 12953526425) (lf 12953526425)) (node (lf 14564368537) (lf 90169349013516) (lf 14564368537) (lf 14564368537)) (lf 3162371)) (node (node (lf 14429659287) (lf 7896107278036934131756) (lf 14429659287) (lf 14429659287)) (node (lf 1630403) (lf 16846225512) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 7674674279463350894614) (lf 1892547) (lf 1892547)) (lf 3211609)) (node (node (lf 125906229502117) (lf 117660629778496) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455598217) (lf 891813891691561016) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742797) (lf 130857453863016) (lf 7315742797) (lf 7315742797)) (lf 878307490923020316))) (node (node (node (lf 1543626759) (lf 963886881576763476) (lf 1543626759) (lf 1543626759)) (node (lf 64325255864357) (lf 1130534357481406472) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 134149546344456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134705544077493) (lf 8560226106682844512324) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 13959807112) (lf 9371864809538799108124) (lf 13959807112) (lf 13959807112)) (node (lf 2056363) (lf 882790749048438804) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 91268994875406) (lf 1728715) (lf 1728715)) (lf 3211535)) (node (node (lf 48932092846101) (lf 9372026947921477763116) (lf 48932092846101) (lf 48932092846101)) (node (lf 8412670170696942895236) (lf 1062939682415673380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 11140464678) (lf 6778560549) (lf 6778560549)) (lf 3195245)) (node (node (lf 3288653833) (lf 9371864833728054919240) (lf 3288653833) (lf 3288653833)) (node (lf 59928820162629) (lf 1044942876092203076) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 8560118002699601379364) (lf 1957999) (lf 1957999)) (lf 810742501865848876))) (node (node (node (lf 1122313) (lf 7084252369413516525592) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759956) (lf 828747552983023628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 1044909887320358920) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896633) (lf 8781623065464292442182) (lf 16577896633) (lf 16577896633))) (node (node (lf 117108257235091) (lf 105563719991326) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992669) (lf 1130494776001740822) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 82473304375316) (lf 6376054815) (lf 6376054815)) (lf 3440927)) (node (node (lf 972878684850651272) (lf 116559910174766) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 48933166964805) (lf 1044926383417786406) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 16509747248) (lf 7986864231) (lf 7986864231)) (lf 3277175)) (node (node (lf 11611234443) (lf 9371909871923351961676) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898083468) (lf 1130537660177088582) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983726) (lf 7969930279830390702118) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 13087653934))))) (node (node (node (node (node (lf 286725) (lf 1080962877555081268) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 131955757547606) (lf 1417261) (lf 1417261)) (node (lf 1513271052884082760) (lf 1062963871671484496) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129856946225) (lf 891813885987192880) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268778629) (lf 8264916047727113371672) (lf 10268778629) (lf 10268778629)) (node (lf 12819308711) (lf 1130512367516958732) (lf 12819308711) (lf 12819308711)) (node (lf 9076798001593970114710) (lf 7969822176946659196936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443580601) (lf 8707836094666878156880) (lf 16443580601) (lf 16443580601))) (node (node (lf 99516339658901) (lf 9371846796239801221150) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523358271) (lf 882790749182656534) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 107762072190996) (lf 17114587351) (lf 17114587351)) (lf 3350935)) (node (node (lf 1269907) (lf 7896161322331974303790) (lf 1269907) (lf 1269907)) (node (lf 44535120453641) (lf 1130534359494672422) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 127555697705016) (lf 16577798375) (lf 16577798375)) (lf 3375485))) (node (node (node (lf 1335443) (lf 918844288233209928) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1130481580922486792) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1130534364192292972) (lf 14295916691) (lf 14295916691)) (node (lf 7583965233) (lf 1044949469739221040) (lf 7583965233) (lf 7583965233))) (node (node (lf 95118293049483) (lf 139648178307096) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737953542169) (lf 16845488142) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564384981) (lf 9076689871766028861448) (lf 14564384981) (lf 14564384981)) (lf 1148555360443678910)) (node (node (lf 47830836387863) (lf 8264952087519248678956) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115624304824) (lf 12349300792) (lf 106115624304824) (lf 106115624304824)) (node (lf 942181) (lf 8781587009179482718228) (lf 942181) (lf 942181)) (lf 3457353)) (node (node (lf 999903581552459918) (lf 139650057355316) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 119310502125765) (lf 138004279394352) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257865) (lf 135253218738246) (lf 15638257865) (lf 15638257865)) (lf 918841536568459288))) (node (node (node (lf 10000375941) (lf 14228676692) (lf 10000375941) (lf 10000375941)) (node (lf 4362477615) (lf 891797947497889800) (lf 4362477615) (lf 4362477615)) (node (lf 117112149942421) (lf 90169080578056) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 8560226100085774745656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 7084333436405832597532) (lf 11745222791) (lf 11745222791)) (node (lf 1548459) (lf 1130534357884059662) (lf 1548459) (lf 1548459)) (node (lf 8265118743802991411352) (lf 127552744914956) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3318163)) (node (node (lf 14429642887) (lf 7896125292435443646508) (lf 14429642887) (lf 14429642887)) (node (lf 42336097181701) (lf 16375832692) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990819) (lf 91270471270436) (lf 1990819) (lf 1990819)) (lf 3318163)) (node (node (lf 1026915284114751620) (lf 8265096213702441074752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013001) (lf 1130531062167699512) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507057873101) (lf 135255903092846) (lf 132507057873101) (lf 132507057873101)) (lf 1144000075715338268))) (node (node (node (lf 9597689991) (lf 1144030866671910996) (lf 9597689991) (lf 9597689991)) (node (lf 99517816152213) (lf 698136016963354636) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 8560027915313891016712) (lf 65426915254295) (lf 65426915254295)) (node (lf 1684411689229664342) (lf 8707836088069808390212) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 14161191059) (lf 8855392004271011168284) (lf 14161191059) (lf 14161191059)) (node (lf 532541) (lf 1130522263658627092) (lf 532541) (lf 532541)) (node (lf 9224371956932425629850) (lf 130851414065166) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162391)) (node (node (lf 119307280507029) (lf 8265006131814288850990) (lf 119307280507029) (lf 119307280507029)) (node (lf 12027736542807803314182) (lf 137999849750566) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443613413) (lf 130853024677926) (lf 16443613413) (lf 16443613413)) (lf 3244399)) (node (node (lf 3825606693) (lf 7896161336625625464904) (lf 3825606693) (lf 3825606693)) (node (lf 114912724082829) (lf 1098986071620747332) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735787) (lf 8560181053094384680996) (lf 140203907735787) (lf 140203907735787)) (lf 918841537910636588)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918841539252813888) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 139654083887216) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178579145) (lf 1130533263338471512) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211025) (lf 891820483057057840) (lf 7584211025) (lf 7584211025))) (node (node (lf 1006739467) (lf 98966247473176) (lf 1006739467) (lf 1006739467)) (node (lf 12013854871) (lf 1044920335097200652) (lf 12013854871) (lf 12013854871)) (node (lf 48934106603545) (lf 7969876220142187741192) (lf 48934106603545) (lf 48934106603545)) (node (lf 135256306679992) (lf 8707908156658962727000) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 117110136316053) (lf 116558836432926) (lf 117110136316053) (lf 117110136316053)) (node (lf 1581247) (lf 1130522263792844822) (lf 1581247) (lf 1581247)) (node (lf 6510288977) (lf 129752305074196) (lf 6510288977) (lf 6510288977)) (lf 3178821)) (node (node (lf 1279055281468424204) (lf 7896071253637961613364) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 48933703852101) (lf 1130538757541249062) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 114362363281476) (lf 16040911047) (lf 16040911047)) (lf 3539325))) (node (node (node (lf 872488965) (lf 954873083104755784) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 1130485978969063432) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 1130538762775740532) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 1062968266563715120) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13758472325) (lf 9372026936926361485336) (lf 13758472325) (lf 13758472325)) (node (lf 12416622745) (lf 85221681004558) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509721) (lf 9002947931467330224136) (lf 123709622509721) (lf 123709622509721)) (lf 1040481)) (node (node (lf 10268893331) (lf 105564659515436) (lf 10268893331) (lf 10268893331)) (node (lf 12953567416) (lf 13288824902) (lf 12953567416) (lf 12953567416)) (node (lf 1892581) (lf 107762206408726) (lf 1892581) (lf 1892581)) (lf 3375445)) (node (node (lf 1351843) (lf 9372026952319524274228) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 138004682096688) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 130855843250256) (lf 1925227) (lf 1925227)) (lf 1080971123154092056))) (node (node (node (lf 13221666949) (lf 16107044899) (lf 13221666949) (lf 13221666949)) (node (lf 7583834161) (lf 972862740790706184) (lf 7583834161) (lf 7583834161)) (node (lf 134705007206597) (lf 107761266884616) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852433461) (lf 7969885260326791331908) (lf 7852433461) (lf 7852433461))) (node (node (lf 14026924173) (lf 105563585773596) (lf 14026924173) (lf 14026924173)) (node (lf 1564843) (lf 16845537300) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 7969741114352389636108) (lf 1810635) (lf 1810635)) (lf 3178761)) (node (node (lf 31337759301653) (lf 123156845821996) (lf 31337759301653) (lf 31337759301653)) (node (lf 97926681115943859833552900) (lf 90170355744804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 108862657576996) (lf 7315726437) (lf 7315726437)) (lf 3195235)) (node (node (lf 15503581351) (lf 9371909865326282195008) (lf 15503581351) (lf 15503581351)) (node (lf 8560226109437932765320) (lf 1130538758749208632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057627309) (lf 8560036937906308562980) (lf 132507057627309) (lf 132507057627309)) (lf 878307491057238046))) (node (node (node (lf 10134610055) (lf 1144031966183538774) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025317) (lf 10403020812) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 7231871349203642138632) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 7969930297422576746566) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004497941) (lf 7895981169550786134046) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009373) (lf 1098963531162615828) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 7231862345302922264590) (lf 14832804045) (lf 14832804045)) (lf 3391773)) (node (node (lf 101715094446217) (lf 109962840309806) (lf 101715094446217) (lf 101715094446217)) (node (lf 1035945575462789314) (lf 1130511269750145062) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547813) (lf 13153894448) (lf 16443547813) (lf 16443547813)) (lf 3482023)) (node (node (lf 7046897701) (lf 8855401035659521736776) (lf 7046897701) (lf 7046897701)) (node (lf 130306960629957) (lf 1130517868967493702) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735727) (lf 882796790993518630) (lf 140203907735727) (lf 140203907735727)) (lf 1008900885470511148)))) (node (node (node (node (lf 1335429) (lf 954870336271843392) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 9372026969911710318676) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948557) (lf 1062977065811017832) (lf 16174948557) (lf 16174948557)) (node (lf 62129722695761) (lf 1062957271447273520) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624270987) (lf 8265006119719660945432) (lf 13624270987) (lf 13624270987)) (node (lf 855785096216887446) (lf 1071941932861472780) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332287332425) (lf 9002893888271801679880) (lf 53332287332425) (lf 53332287332425)) (lf 134155989614776)) (node (node (lf 6641530511650192507012) (lf 9372026940224896368670) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564847) (lf 1130534358420930582) (lf 1564847) (lf 1564847)) (node (lf 1013431976714764496) (lf 9002749779680795328532) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293509)) (node (node (lf 990878240020267148) (lf 7822320306140008218676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166948361) (lf 138001863180336) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 130855037943876) (lf 15503777959) (lf 15503777959)) (lf 774708756306296856))) (node (node (node (lf 4630618117) (lf 1144024269602144328) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 747682759421771784) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 7305577260705321746440) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124990160) (lf 1071986461069115440) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 95118293049477) (lf 9371657643955939688476) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515673) (lf 1130511268139532302) (lf 1515673) (lf 1515673)) (node (lf 15101272277) (lf 8781623031379431981064) (lf 15101272277) (lf 15101272277)) (lf 925793)) (node (node (lf 118208171548823) (lf 8855301941074556616748) (lf 118208171548823) (lf 118208171548823)) (node (lf 614467) (lf 14496784472) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 127553416003606) (lf 1876131) (lf 1876131)) (lf 3539285)) (node (node (lf 1351717) (lf 7896125303430559924288) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 138005219033136) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 130856380121176) (lf 16040943787) (lf 16040943787)) (lf 783715955829489692))) (node (node (node (lf 1543577607) (lf 17046986878) (lf 1543577607) (lf 1543577607)) (node (lf 1466515) (lf 1062934733338279944) (lf 1466515) (lf 1466515)) (node (lf 8117540287063797563540) (lf 127552476479496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547861) (lf 9002902928456405270596) (lf 16443547861) (lf 16443547861))) (node (node (lf 114358739894408) (lf 9371846795140289593372) (lf 114358739894408) (lf 114358739894408)) (node (lf 1466523) (lf 85222083657748) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 6051198666989325418510) (lf 1827019) (lf 1827019)) (lf 3195149)) (node (node (lf 48932092846103) (lf 9371900847131911159852) (lf 48932092846103) (lf 48932092846103)) (node (lf 8412670172896167502018) (lf 1130512369127571492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 129753378816036) (lf 7315693637) (lf 7315693637)) (lf 3228009)) (node (node (lf 2617548809) (lf 112163608428616) (lf 2617548809) (lf 2617548809)) (node (lf 13758980235) (lf 1130517868833275972) (lf 13758980235) (lf 13758980235)) (node (lf 1080994218401956012) (lf 972867685371478052) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 1144021518340046878))) (node (node (node (lf 13355901063) (lf 1144046255204073539) (lf 13355901063) (lf 13355901063)) (node (lf 134702322458773) (lf 1130494775330652172) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 891787497708060680) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 9076734941847163109446) (lf 17114783959) (lf 17114783959))) (node (node (lf 83418980840614172431630340) (lf 8264952079822667284510) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953559197) (lf 16845553686) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 7969741115451901263886) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 972878684850667668) (lf 7896125293534955274286) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1035945575395639430) (lf 1130517866820010022) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 15570108464) (lf 7986815079) (lf 7986815079)) (lf 3162487)) (node (node (lf 7046832137) (lf 8855392030659290234956) (lf 7046832137) (lf 7046832137)) (node (lf 8707800064226900869260) (lf 1130531063107223622) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080995317913796782) (lf 7231952430489609371686) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 900815593925050414)))) (node (node (node (node (lf 1335431) (lf 1008911880586788928) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 9372026976508780085344) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16175079633) (lf 1099005862830047336) (lf 16175079633) (lf 16175079633)) (node (lf 62129722499121) (lf 1044943972181000240) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9887797121270128132100) (lf 9371864807339775852568) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1107989974287171734) (lf 1107970729880502284) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12691760790363645214744) (lf 8560181037701221892104) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 958573)) (node (node (lf 7822230220957683957892) (lf 8855220876281263800364) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 17114325167) (lf 11141341222) (lf 17114325167) (lf 17114325167)) (node (lf 123709958062288) (lf 7674674278363839266836) (lf 123709958062288) (lf 123709958062288)) (lf 3227975)) (node (node (lf 10551960982613777399830) (lf 8855355988668131672116) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729796874249) (lf 138002668585008) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161865) (lf 118760544075846) (lf 7584161865) (lf 7584161865)) (lf 878307490654584856))) (node (node (node (lf 9463472261) (lf 954875276826345539) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260750) (lf 828747552714588168) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308436063486509076) (lf 82472499068936) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986913395) (lf 8560172056890246201400) (lf 7986913395) (lf 7986913395))) (node (node (lf 1215997189164187654) (lf 94568469331996) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 516147) (lf 1044920335231418382) (lf 516147) (lf 516147)) (node (lf 15101272265) (lf 9395634188) (lf 15101272265) (lf 15101272265)) (lf 3187075)) (node (node (lf 10671546515) (lf 8855337969871575646252) (lf 10671546515) (lf 10671546515)) (node (lf 1663171) (lf 15838961772) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 7305793441184017317910) (lf 1892515) (lf 1892515)) (lf 3277145)) (node (node (lf 125905692565637) (lf 123158187999296) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906181) (lf 1130512370469748792) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584194637) (lf 135255500439656) (lf 7584194637) (lf 7584194637)) (lf 10469531676))) (node (node (node (lf 2617368583) (lf 1008922877850550356) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864341) (lf 1098963530357309448) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834291348) (lf 135249057988616) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1103514964915290292) (lf 8707800059272789360708) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 13959790728) (lf 123155772080156) (lf 13959790728) (lf 13959790728)) (node (lf 2056347) (lf 891797948303196180) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 9529851918) (lf 2056403) (lf 2056403)) (lf 3244303)) (node (node (lf 48932092846089) (lf 98967723868206) (lf 48932092846089) (lf 48932092846089)) (node (lf 8412670172895966150788) (lf 1071946881670430756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 101166210285606) (lf 15906709733) (lf 15906709733)) (lf 3244397)) (node (node (lf 7046832167) (lf 117661166649416) (lf 7046832167) (lf 7046832167)) (node (lf 44535388872717) (lf 1130531062973005892) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574827) (lf 7305793448880598712356) (lf 69826572574827) (lf 69826572574827)) (lf 878307491996762156))) (node (node (node (lf 4899151881) (lf 9371657641756916432920) (lf 4899151881) (lf 4899151881)) (node (lf 9002839869819446395028) (lf 1130504670935449612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 1071931485487235080) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577798361) (lf 8707908146763358076998) (lf 16577798361) (lf 16577798361))) (node (node (lf 99516339626131) (lf 8265006123018195828766) (lf 99516339626131) (lf 99516339626131)) (node (lf 864795044384964764) (lf 85222217875478) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8523603999) (lf 7674521155976508391444) (lf 8523603999) (lf 8523603999)) (lf 3309861)) (node (node (lf 237595) (lf 117659421818926) (lf 237595) (lf 237595)) (node (lf 57729259987013) (lf 1130531060959739942) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 107764488110136) (lf 7449927751) (lf 7449927751)) (lf 3309943)) (node (node (lf 15772000427) (lf 123159530176596) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 1130538759688732742) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 8707836071577133973542) (lf 1974385) (lf 1974385)) (lf 900818892459933748))))) (node (node (node (node (node (lf 90119) (lf 1144013272338382900) (lf 90119) (lf 90119)) (node (lf 26941055082509) (lf 139652339056726) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271053890756680) (lf 1130537660848177232) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7584211049) (lf 936849882931986480) (lf 7584211049) (lf 7584211049))) (node (node (lf 13490004101) (lf 7527055291976643887128) (lf 13490004101) (lf 13490004101)) (node (lf 12416508055) (lf 936833944040112140) (lf 12416508055) (lf 12416508055)) (node (lf 1777753) (lf 8560117987306438590472) (lf 1777753) (lf 1777753)) (node (lf 16443449529) (lf 8707908152260916215888) (lf 16443449529) (lf 16443449529))) (node (node (lf 117108525703317) (lf 112160789856286) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243487) (lf 1130511268676403222) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 108861583835156) (lf 14967038111) (lf 14967038111)) (lf 3375425)) (node (node (lf 1269899) (lf 9371954891426951331886) (lf 1269899) (lf 1269899)) (node (lf 57730333745223) (lf 1098969578946330662) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 129754720993336) (lf 15638257863) (lf 15638257863)) (lf 3416479))) (node (node (node (lf 1597587) (lf 13422362659) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 698139315229851656) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309215443) (lf 1130537662727225452) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 1062963868517138480) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112710479093899) (lf 7896161310237346398232) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825639449) (lf 738675560569667598) (lf 3825639449) (lf 3825639449)) (node (lf 119311441764505) (lf 7969930263337716285448) (lf 119311441764505) (lf 119311441764505)) (lf 1148555360443547838)) (node (node (lf 47830836371475) (lf 8855247897879028072492) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115624304824) (lf 16845832248) (lf 106115624304824) (lf 106115624304824)) (node (lf 942183) (lf 9002983966861419020308) (lf 942183) (lf 942183)) (lf 3178833)) (node (node (lf 8191210140077751713934) (lf 7896161325630509187124) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147973) (lf 129752774836272) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145189) (lf 118761215164496) (lf 16175145189) (lf 16175145189)) (lf 954852741401444376))) (node (node (node (lf 11074117765) (lf 14362894422) (lf 11074117765) (lf 11074117765)) (node (lf 7583703087) (lf 1130512367248523272) (lf 7583703087) (lf 7583703087)) (node (lf 121510599237781) (lf 91268592222216) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007157) (lf 8560262128882793775160) (lf 2007157) (lf 2007157))) (node (node (lf 11745353871) (lf 7084360458003596869660) (lf 11745353871) (lf 11745353871)) (node (lf 1548443) (lf 1130537656418992142) (lf 1548443) (lf 1548443)) (node (lf 1558297153620230170) (lf 129751768203276) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3326211)) (node (node (lf 7895918115861830975622) (lf 8855355984270085161004) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97926681115943860034904130) (lf 16510050422) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1597603) (lf 11006246948) (lf 1597603) (lf 1597603)) (lf 3375457)) (node (node (lf 1026919682161262724) (lf 8855392024062220468288) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035209) (lf 1130533261190987832) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873069) (lf 135256305746036) (lf 132507057873069) (lf 132507057873069)) (lf 1144021518205829148))) (node (node (node (lf 10134560903) (lf 1008923977362178134) (lf 10134560903) (lf 10134560903)) (node (lf 134702322573477) (lf 1130481581190922252) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 9002749773083725561864) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783987) (lf 8781623064364780814404) (lf 17114783987) (lf 17114783987))) (node (node (lf 14161207443) (lf 9371954881531346681884) (lf 14161207443) (lf 14161207443)) (node (lf 4094074925) (lf 1044920335634071572) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 135249460641806) (lf 15101305045) (lf 15101305045)) (lf 3408153)) (node (node (lf 101715094462601) (lf 8855301942174068244526) (lf 101715094462601) (lf 101715094462601)) (node (lf 98531217821732469624815622) (lf 828753601303609382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 134151559610406) (lf 15906676933) (lf 15906676933)) (lf 3285391)) (node (node (lf 3288637449) (lf 8855392028460266979400) (lf 3288637449) (lf 3288637449)) (node (lf 130305886871693) (lf 1130537660042870852) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192090799) (lf 8560262117887677497380) (lf 132507192090799) (lf 132507192090799)) (lf 11544059948)))) (node (node (node (node (lf 1106053) (lf 12886237248) (lf 1106053) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 8265105231896812109908) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027432137) (lf 1130534362850115672) (lf 14027432137) (lf 14027432137)) (node (lf 7584210993) (lf 936856480001851440) (lf 7584210993) (lf 7584210993))) (node (node (lf 9597722763) (lf 8264952076524132401176) (lf 9597722763) (lf 9597722763)) (node (lf 16577355927) (lf 1130531059214909452) (lf 16577355927) (lf 16577355927)) (node (lf 53332287348809) (lf 8560172030501967134728) (lf 53332287348809) (lf 53332287348809)) (node (lf 135256306548920) (lf 8781695132953935151192) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 99516339626117) (lf 131951999451166) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953575599) (lf 1044920335768289302) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457315920) (lf 134150351650836) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195205)) (node (node (lf 103914386137229) (lf 8265006135112823734324) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729796874309) (lf 101165472088112) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 118760409858116) (lf 16040911015) (lf 16040911015)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 954873085252239432) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971431) (lf 10402988040) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 6789032397843495747592) (lf 64327403610181) (lf 64327403610181)) (node (lf 1085498367919587536) (lf 1071975465952673840) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11611119757) (lf 7084261378811794538524) (lf 11611119757) (lf 11611119757)) (node (lf 1515701) (lf 137998239137806) (lf 1515701) (lf 1515701)) (node (lf 14564384969) (lf 9076734907762302648328) (lf 14564384969) (lf 14564384969)) (lf 1040449)) (node (node (lf 118207768879251) (lf 7822284272944942678060) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953551032) (lf 16845946950) (lf 12953551032) (lf 12953551032)) (node (lf 1925349) (lf 108861718052886) (lf 1925349) (lf 1925349)) (lf 3391829)) (node (node (lf 1368227) (lf 109964048269376) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 134150821412912) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 135253889826896) (lf 7449976939) (lf 7449976939)) (lf 1144003925751349272))) (node (node (node (lf 13221798021) (lf 16107462768) (lf 13221798021) (lf 13221798021)) (node (lf 1482931) (lf 1130522262853320712) (lf 1482931) (lf 1482931)) (node (lf 121510330671253) (lf 108860778528776) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724904574675183108148) (lf 8560181070686570725444) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14026924169) (lf 7822284264148849655836) (lf 14026924169) (lf 14026924169)) (node (lf 1564827) (lf 738675560972320788) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 972854491231944716) (lf 2056413) (lf 2056413)) (lf 3211529)) (node (node (lf 48929945346069) (lf 131952938975276) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111747322053) (lf 828752501791981604) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 114360215797796) (lf 7852597349) (lf 7852597349)) (lf 3342691)) (node (node (lf 1035923583015338118) (lf 8855446067257749012544) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560262138234951729288) (lf 891820488761327684) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080994218402152652) (lf 8707610890496253411364) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 900827138461597726))) (node (node (node (lf 11208351879) (lf 1080987066810892384) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025301) (lf 16845471756) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 8560036922513145774088) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089207) (lf 8560226107782356140102) (lf 2089207) (lf 2089207))) (node (node (lf 46731190542357) (lf 8855211861385427648542) (lf 46731190542357) (lf 46731190542357)) (node (lf 499741) (lf 1130537656821645332) (lf 499741) (lf 499741)) (node (lf 14832803997) (lf 7305649321597894688782) (lf 14832803997) (lf 14832803997)) (lf 3440925)) (node (node (lf 119307280490633) (lf 8855337970971087274030) (lf 119307280490633) (lf 119307280490633)) (node (lf 963880284776317062) (lf 891803996086911014) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15369543845) (lf 13288128560) (lf 15369543845) (lf 15369543845)) (lf 3195253)) (node (node (lf 7046733833) (lf 9372026963314640552008) (lf 7046733833) (lf 7046733833)) (node (lf 130305886822541) (lf 972886381565771846) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485231) (lf 891803990382477350) (lf 140203773485231) (lf 140203773485231)) (lf 1080958479508570156)))) (node (node (node (node (lf 1597573) (lf 963875884313002048) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 8855446079352376918102) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353737) (lf 1130533264412213352) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695729) (lf 1071964470836232240) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7453250302387237781643) (lf 8855301930079440338968) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974287270054) (lf 1130534357749841932) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 48933972287513) (lf 9076680864566774104072) (lf 48933972287513) (lf 48933972287513)) (lf 2089211)) (node (node (lf 7822122132367603810436) (lf 7527055302971760164908) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564831) (lf 1098963531296833558) (lf 1564831) (lf 1564831)) (node (lf 1013431976714764496) (lf 9002758786880050085908) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3342661)) (node (node (lf 990895282651873428) (lf 7896107282434980642868) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729259970569) (lf 108862053597232) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 134153572876356) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 810737553325326360))) (node (node (node (lf 2483200005) (lf 13691543628) (lf 2483200005) (lf 2483200005)) (node (lf 855780147877691534) (lf 1130494775062216712) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308436063486623812) (lf 7674512142180183867400) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507124957392) (lf 7305793459875714990136) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 112710479093893) (lf 6641602571436743295004) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953526453) (lf 891797947900542990) (lf 12953526453) (lf 12953526453)) (node (lf 123709622493337) (lf 8707908112678497615880) (lf 123709622493337) (lf 123709622493337)) (lf 925761)) (node (node (lf 10268893319) (lf 7527172396562072010796) (lf 10268893319) (lf 10268893319)) (node (lf 680003) (lf 16846094424) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 130851950936086) (lf 1925351) (lf 1925351)) (lf 3408215)) (node (node (lf 3557138469) (lf 9371864829330008408128) (lf 3557138469) (lf 3557138469)) (node (lf 119311039013061) (lf 882806692436803640) (lf 119311039013061) (lf 119311039013061)) (node (lf 9224444023324234301610) (lf 135254426697816) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 810737553593761820))) (node (node (node (lf 2617319431) (lf 17046683715) (lf 2617319431) (lf 2617319431)) (node (lf 1990835) (lf 1130533257969762312) (lf 1990835) (lf 1990835)) (node (lf 9003002018649834406036) (lf 129751499767816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547829) (lf 9076689904751377694788) (lf 16443547829) (lf 16443547829))) (node (node (lf 114358739894408) (lf 7896125283639350624284) (lf 114358739894408) (lf 114358739894408)) (node (lf 2056371) (lf 137998641790996) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 6051207674188580175886) (lf 2056415) (lf 2056415)) (lf 3244301)) (node (node (lf 31337759285257) (lf 8855401020266358947884) (lf 31337759285257) (lf 31337759285257)) (node (lf 7822338331541218279556) (lf 972867689868099620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 134151425392676) (lf 7852564549) (lf 7852564549)) (lf 3309929)) (node (node (lf 7046750245) (lf 7822338331533634011208) (lf 7046750245) (lf 7046750245)) (node (lf 1053954476615417994) (lf 972885282054144068) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1067481769849749676) (lf 1044925280483147812) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 783720904101576748))) (node (node (node (lf 13356032135) (lf 1144046259834699888) (lf 13356032135) (lf 13356032135)) (node (lf 6936804533563976614036) (lf 85221546786828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164759) (lf 936823494652854280) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577896681) (lf 8560262136579375169606) (lf 16577896681) (lf 16577896681))) (node (node (lf 86321931657363) (lf 9371756724247253647390) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685058221) (lf 738675561106538518) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 972855590743572494) (lf 6510338135) (lf 6510338135)) (lf 3359007)) (node (node (lf 7969822186296669536392) (lf 8265060175009817395246) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1646665) (lf 972868789379727398) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 15838576688) (lf 7047274567) (lf 7047274567)) (lf 3211639)) (node (node (lf 7046897673) (lf 9371900864724097204300) (lf 7046897673) (lf 7046897673)) (node (lf 8707854109071898132620) (lf 1130533262130511942) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144046262788374702) (lf 8560118003799113007142) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 918829992434565166)))) (node (node (node (node (lf 1597575) (lf 1080969474624847936) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674252) (lf 698134917183275016) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839167571) (lf 1130537662458789992) (lf 5839167571) (lf 5839167571)) (node (lf 7584161873) (lf 1062958370958917680) (lf 7584161873) (lf 7584161873))) (node (node (lf 10537246859) (lf 117657945423896) (lf 10537246859) (lf 10537246859)) (node (lf 1107989973884518550) (lf 1130538755796418572) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12691792317210438467608) (lf 8707754990291166740488) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 208914994790460)) (node (node (lf 7822230220957885309060) (lf 7084360466799689891884) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 17114325151) (lf 16845684774) (lf 17114325151) (lf 17114325151)) (node (lf 123709823844560) (lf 8781532965983954173972) (lf 123709823844560) (lf 123709823844560)) (lf 3260743)) (node (node (lf 855771350710796430) (lf 9371864822732938641460) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57730333745161) (lf 118757658394672) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 127556637229126) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 900809545872900120))) (node (node (node (lf 10000343173) (lf 954875284275494988) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664227982) (lf 1130504670667014152) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530437) (lf 7231799291609604079624) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662515) (lf 7674737348549831868472) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671480971) (lf 7822194192156302082076) (lf 10671480971) (lf 10671480971)) (node (lf 516139) (lf 1130531059349127182) (lf 516139) (lf 516139)) (node (lf 123709622395033) (lf 107761535320076) (lf 123709622395033) (lf 123709622395033)) (lf 3227907)) (node (node (lf 14429642899) (lf 9371846803936382615596) (lf 14429642899) (lf 14429642899)) (node (lf 1728707) (lf 16846258284) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 7674728322658879438870) (lf 1990891) (lf 1990891)) (lf 3293529)) (node (node (lf 125906229436549) (lf 131954281152576) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502109321) (lf 1130517868027969592) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584194605) (lf 130857722298476) (lf 7584194605) (lf 7584194605)) (lf 13087506460))) (node (node (node (lf 4764852231) (lf 1080980471888609364) (lf 4764852231) (lf 4764852231)) (node (lf 64324987297813) (lf 1130537656016338952) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 6125057697579801018376) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 9002947964452679057476) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 131951865233436) (lf 1204243) (lf 1204243)) (node (lf 9224227824150015983770) (lf 1130512368053829652) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 107761669537806) (lf 1728667) (lf 1728667)) (lf 3326223)) (node (node (lf 10330573028832560988180) (lf 8264952088618760306734) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1630279) (lf 1098968479434702884) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 107763280150566) (lf 16443580645) (lf 16443580645)) (lf 3260781)) (node (node (lf 3825524745) (lf 123158724870216) (lf 3825524745) (lf 3825524745)) (node (lf 59928820162573) (lf 1062957274601717828) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574767) (lf 7969876235535350530084) (lf 69826572574767) (lf 69826572574767)) (lf 900827139401121836))) (node (node (node (lf 9740205143286557491204) (lf 7084324427007554584600) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9002857884217955877012) (lf 882790748511567884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 7231952413996934955016) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577798329) (lf 8781695123058330501190) (lf 16577798329) (lf 16577798329))) (node (node (lf 117108525670547) (lf 8855301933377975222302) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 137998776008726) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 90169885884436) (lf 15101321431) (lf 15101321431)) (lf 3326247)) (node (node (lf 253979) (lf 123156980039726) (lf 253979) (lf 253979)) (node (lf 40136939708425) (lf 1062940781927301158) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 108863999754296) (lf 7986798663) (lf 7986798663)) (lf 3449251)) (node (node (lf 11745452171) (lf 131955623329876) (lf 11745452171) (lf 11745452171)) (node (lf 53331750395977) (lf 972891879123910736) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 8781623047872106397734) (lf 62129856946281) (lf 62129856946281)) (lf 918833290969448500))))))
set_option maxRecDepth 524288 in
private def p23173 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c410146a38d2e1a8a353c6970d4d1aa634b86a887af0cf41eb41938302064a0cac1810329071e0d681c6838706b40e141c5835a07121abc33906ad0d7619c835c86e70cec1b9442b867e10aa0e0c1ad038106860c181a0834f060c0d3419f8306067a1acc33906b10d5619c83549f170c64282474b8d2e1d2a76cc3391db133a602f806319d13e261f583589f0f108423d4f85825600a2111c0bf0051087610e82c504453e0e33986909d730ea476644a19dfa3ae42504f818bfe167a792c0391e493dfe0358f7d8b1a3b3214ec3b3067611cc14e4f4d8b62173a795cf2b06c93a9e2b38f4c84670c54753422f8086022a0e7c1af039e08bc11982829ef7182c2cf46ff8e0a1bfa7bcc16f007e3dd2141c28305bd3dde02183bf1e3d3dd6034808a8bb313c42ec472f8f0e1cba792c3310aa23c92755ceab06453dc61998f70889f01dc7634445889e11121a5c33106953dce2bb83649ee3118c1b34f5d82da3d72220c44109c93dbe27684569edb161c1b8c33b00d60dc23adc7830eb53dae02185611dfe12ec0454f698aae10d432747658ef21d927b3c20b0aaa0f847a84f6582de3d72799c5611e653d8e280851a9e67112c7994f6181c2053c218803901e93d7e2ae85b10c4e174a1b1c33306c51496198815b0a491df619d8587076a0dc239fc67305351c3e0b1808a88bb1ab424d445988b2132c22e4525886200e424e873b0e7e1e0c3a2870f0efa0d2c29286649ebb00fc0454f5b8ce612027accf2b1df90d6e19c835a9eaf0d947aac0bd0dba1c727a9c4ef032917d629785f48dcb0b1411b4129807210c4070834b02521c343c086e49e9b0ce40248f4c9ea316bc2e14f4f8a7614f40144f4d87de0d627a5c57d06c93d262f98f478cce15223a6c0591e611c563c1874d0a551b1636287148eeb1e043ba4f458e42178c3a287689e8708a42f14f41866200c41a54f3f8b6217d279ec6270b0617d279dc6271d953cce19c8f329e73189c2fa4f378dda1be2100c20105bd3cd60188efc9e6701341de835a9e630ccc2bf846106cd3cbe18f8f2d8a12068a795cec10e353ca63908f290b3d14fe29f85fa9e531d143ab4efd8662155c217834a89070cec1d48efc890312042698482822301dc0884f27884211fa792c43106953c8e2b584491dfd17e619c85f89e4315fc23383669e3f05a478ec06701150a762c8806b06e50a6e14d82cb05391b763bc86dc9e37003c0a3436d86760db2140c07106e109f614082c304f93c6627384ff0a2d1dde08384ef08ad198e29586630e9a1e0c3bb4f17899e132418c86a682bb057468181591b0505760ab815d1a153b8e3378ee29e2b30c462d825f18893c4e0d6804703813c460718114882f105c25e851c8bb300840538ea08bab176429785d48e031db43804445888a1392714c0e3028d241e09289069c4f038c08d451f9c4e38a42ff8e248a3b147c264851c9e1f0a4c348419983020662211c4230c893c3638d876f8f061dba785c1b103f600a2784c30f06493c1e00e85489e0b16041b2c33306c91dc63b387709e070b1c16c82189e0306bc2c7854888df039c237842a839f163c03481ce8f133be439347198e321e04366477f8f121cc63bf87309dff0ce41df8efd80860d6a77dc5490d321904272434986620d221b0c33306c13be63c087189def3bdc77c8d6103a2354a77cc1e903ba351277bcd471aea075c6ad4ef589a2138c1f94ef3866215441c78348939f038c08b474b8a120c7c35446fb862e1d2a33ac4ed069e0fca282c6970a0a19d435341a38306068a235c46b0d931b2437d411f823e274435589ce823f1adc3578a1c82330464009811e865f06b4020856d04da071a196c32f05820cb2778c04d06ad3bbe34b86670d4e134c32246e98efe1ba2776c56106a93bae2b185aa9dd306bc0e74ee7835e16540e74ee5856a1a4a771c3190d491136221844d09c93b860d78589039d3b7e32c86908e7b093c14b46c38d861cf424e4edd867206b402780289db7108427243ed8ace0fb41aa4773874e3b4a370c1f90431002600480010dc11d8e3c087628d8b1b143b94ac3958a2b0c2724ed98ade013c1ac4ed78e8a1c52370c0f50dc2127276ac3ad1da7161c766489b8862226a768c029012f061c04b4ecf8ece1cf21b7c33b06dd3b3619d83708def165411c411186760442133c2670ada18fc32e410b82161bda765c5b10be504462ca837082171e3c3a340ff822203fc01440fb81f6042c0144ec983f208f21bac33b06e93b1e19d859506e93afe0c08ebe9d8b0bd41954ec38e221b5e3bc86d69d7b060475e46e38ece1b8a3aec7790eb93ade27483f28dc33adc3704ec18f061c3a39cc6ed0e911b2636487389d7f13c475ec2f503313aee24e8eb98e1e3ade3c1873a8e071c0c3bf86ee8d4b1a5c3524eb58e1e1e0c3a94eb383f208e23c5c52d0a5e17ca365c6cb0f153ac617983249d5f06c40d982de9d5b07e410f4eab8e121bb63c386ec9d530cf419f84e49d4f093c752c1f905ee0b7a0c5c17d03153a8e17c8105032d3a860cc819505f2046a74fc10d02f51d2e0c18133034517e62b5835a8bef17dc29b85f88d7b1af43a5852a9d3b038c01441a58306069274dc42108ad1c1e3838e998f1e1bda74bc2c3052d3a5617883248de70bdc10d46cb8d961bca0cbc181032d16de2db82d909c9) (q (ReplayFast.packedGroup 6 0xa021d3c3a706b13ea60168fa68e3315f402c802d0e320d927d3c0531e961c6638c807e842709a41094cd982e233627d2c3c900823c7a7d1c56d038d3e86127831505313e7e264847e9f3b14b47664f9b85ee3ab27ccc12f01d13e36033816701153e2602080691ea93dc62b181c49ed710c41a54f678cb21162109c21303813d86231838106cd3d562c485631e4b3ba40e3823303893b462b781c69d8f0b3410f4ea18ade07126a8c72708c61b0e361871e9a5301040e040e180720cc4070800d1ec133661d9808a87f701ac3be43f587ea13341fd489f8b9a18ca111c0e3044638a2223c2350ef5110622384408e83154475a87808e4f01847b843258c7a3bf433287410e25049e0938cd885630ac41924521806a0f7420287290e4e3b0477c85209053017c7a5822b1ea9209e12782768dbb164c774452384ae108a24fc523080905563a9859e824f3b1c02f8d4f0dba049c0aa849f05120ddc6a88d5907920efc2bf8d531a960d942a88ef90ea23d9c2cf45f99e520d9224fc155024e35246a883c910510556763805f1a9e0d7c36e812706ee121c79283410796055414482871ab217e4798850d0e3e3b3c24d842f1da1055609386dd1d8e0d7c6a78069090e017c1bb8d490a1a127c6ac82930bf234a40448155113d127e6a4848708c2127c0a48155104e34a47508a029e4b3c940938d4b0782354a792cec700be049c1bb857706ca1c743958d4f024e0ddc7928d4f1ecf188c6a34f258a1a101a779c5370b9d148e2b987270e561d8c3aa85e30a46167a763cec71a993ad675a859e9d8f1b740348ec69d870c4419546dd8dba3362678c65908a51b766a28cf1024e0ddc76183c90782351c6a58d5100be3c14113871d0dba02f4001871b1d823bf40ec8d491da31a146ab4ec39a8e07746a9476d8eda1e026f0c555011a00d4105809d1d860d22678c12719e23bda6eec3db1de533ce274851499e30ed46a6449f9e62118424f4cef858a0662676c54f0b3d33ae2a686150b3d335e137845299ab16341ba49dd8e1a3be47824903863e14240d2489989d20fc2413ccff1a92056c6a84781806a3e22093c1271bba1e044138d28911b155c1a5482791322774092882712051afe35f80bc8f033d9c3c08689111932e602189938ac20d62446cd491ece3e543c081271bba34a46a78f991e463ccc6ab827d19fe053444646e389aa146a093c6e302e205bc0938cb90d06264a65cc1711a9220a64148d52932b0bd40cb482983e6351a24fc71f1d9e127a413c317033d049e6a78f9b024e00f47b547819f2a3c9235dc7811bb6372c0ee8dd2824f37746a78f8d0dc605bc0b88f9b1f2a049c65c8ced19ae33546758cef0d7633c43418cf304fa097421a84bb13291b1e27881948d7701846f041279976353c6ee8f8d0dc605bc7cd8f951a9634a4046803507ba0cc402d89dd104e20a4415808501023b4448181271a9a1aec363870d0e4614824ebc43513ad3e6e7ca8f999a9a0de46a546bf8dba1afa795c4ed08aa136c1f94de1806a3e242bb8f2a8dc73e546a78f8d0dc63e623b6c72b0e211b8e371806b0eda37846ef838f1bcd3e367c68f9b02de05c4791899384fa264c7ce8d489da306842698ed09f3b33fc12e8d569f373e547c68f999bba17e44ee4f978ea2167a2fccd4d1aa2118c694445188a217e27cac06b06dd3e4e035876c9f1b010c7b5cf670ac20d6c25d8f6b00d63c92768c19f03420b2c16684d501d23b427b5cf670e8a3d9c3b68f259e4a353a7b3cd4f1ed601ac7b34f6b9a9e0dbc7b34de587aa025a5aacb5316aa1392290c3490a420d926eecde500ce3e340098147062e377401e80431ed53e4631385aa9bbb019c6ee876d1f1a00fc02180131a9e1b8c0b48147062e069426984c90a061314341845a9bbb37940338f8d0026051c18b8d4f008600f46ee8f6b9a9e069426484d507e627546a583dd197537960428f8c9bbb019c1b78f6b1bca0e3c6ee4de187320e346f04f8d80ce3e3404581671a913e3e2c683728f1315dc31183650f12101a7c6cf1f1f193a5e74b83269f1b353c033836f1aa23c946a689dd08c235641498d4503b2351a7c4c3dd1de53dae1c183791bc109ce13984529ecf354c1c18d4c9e4b35441c08d4c9e43027c014488d84ba2232750ce291bc70c5c3c7c50303491e1e2c18eca8f0713ac0ca47818f02375c0ec8dcc8f0307840f98dc88ef7163c77446e38dc6378c1bc8dde8dc70e341c08ddc801b1b8c00647798b2a0dca3b6c58706e504a60a781288ecf0194766474f83023a823a2c3bd1ed516de34d85b68e870ce47c4470b8c0a3d9a1a6c3331e4106e60d481b8831b05f40c6418982fa06221a3c331068d0676198834c82ff05fc0ce419b82fe066a0e4c1ab03910d9e19983668e0b0e4c79246f58e161bd2363c7050d8d1b7e38286de8da31c1436847218e8a1c8236cc7450db11c963b687248d831e1c36044c78f1e131a3a0c7670ef51cae3bc872a8dab1e0c36a46bb8f021aea295c74f0a55131e3a084c68d831d0c263400d8d82003235fc6bf00191aee35d800c8d8f1b1c0064f5383023d4a7a5c05f1e953c662518f188e9b0e243a6428186760a02211c699084511be19f846e9e0b018c7824ef186723bc2758c30f1d610fb619c83ec9ddb0ce47764eeb8b123baa074c18501d1191634c86448407) (ReplayFast.packedGroup 6 0x138c26883f90fce2902532c2c705b2087c3ec82cf0fc608f427184d1008601041fc9071019e41e44a04a55886a097c49147f38fe6013c0218a328fe729040208b508fc71f8c3f98a55146641b40fa8ee90b122d6252ac7f30fc641b40f381e91dd2162452847f394da134427187d900860fe416382d9043e1f8c83880430fe61f9c5a847f3808607a40e8894107c22f6c7708b6a8fc713442718187030a3b741fc87d900820b1c16c821f0fc6287c0ed8a731dd216240fa8a8c8fc7082c3f187e787c225023f1ca4103b62dac77485890fbf07d45ed47d9858e0b6410f8b7f0fce0b1c16c821f030a136416781871736299483887e30fb208f411c81af005229545488a950c0a1fc43ef8a8d0d521fcc350869d153a19dc54c4a9186720f845944a5586722a445ad8bdf07ba301406781e714a91f6683887d9030e060c0648185030e2b0c0d79074a0e341cc8388a9094cb2e6c3f382c705b2087c2718185059e13440c383f9067200a40d78239174e2b0c3ec907314ca2a42839c20704162d6a561cac30456089c5c14ac389c6136426884df155208a45614ba7830e060c0644b9b8fce0b1c16c821f09c6061416784d1030e060c5d38a7717562d345cd820d07f20ce401481af04722d8c3ec822d01922ab23f3c2c705b2087c271818509a2061c3f38ba714ee41ec5a6820d173641cc1fc4b9b969a08340c281870fc60f7c1f08b9b17260ce401481af0a6a2d8c1ac83bb20fb075451c507b858e0b6410f8b7e94cb29cc5328a71044e08243ec4b7f830a061c83d47e796fe0b1c16c821f030a061c3f38209041629c483dc1c5035a14cc01447e7858e0b6410f87e68fc706140c387e30fca00a283cd07907be0f6c53f5079950e0f845e947e7830a061c3f390758fd200a2839c3390fce00a2837cc15078241b683681d103ce28d2836cb4b03b628ca60acc1503d207745a54c1596b207445bd4b7f858e0b6410f8185030e2a445bf8029035a2d6c10387e696ff0b1c16c821f182a2dfc83681d116b53056271818509a2061c0d78029067214cc1fc906f152230540e28b5a982b0ce45ef85330b1e081c3f283dd180a07a460a862b03ce16ac1e38a54a0df1344271833907f241bc10487e520ea41cc83bc1e9151941ce26884e306720fe410487e520ea29fc1ed9073150d41d6104833907c20f7c5e981e917b641ce315861b0fe141be299833920e6082c3f283e1038a2d423efc2c705b2087c548859914ee18cc3ef906ea0e70714538506f94ee077453947d9830a061c3ec87d700511f7e0c28187035e00a419c8a7f20de1f7c838c20914e141be0d78185030e07d450f8041005241b629981c48fbf0cec541837d08361f7a361c4610d863cc27e4c59500ee3f22835c26d038541a604d818c9ecf17ac76645c58b8a17242a4411382263d9a833c339067a0fc20a1c3170a0e050c0d14133862e04cc0cf50658a0e04d40d05063862e05040cf505b894e416a830ce5b19520dfc7374c8186f20e44640477f8c9a1a7c3bf905f883e123421d423f863a141211dc23f059a08ea82ec1071ea5411e17c9046a0b7041c22a50598a020c74354505789d63a8a82ac0b10329414e2609020a0930aec824505186260ca2823c10503250b9e17682e70c9a1bd43c69046a09f0adc194504d8ad2070a825c66f0d4d1b2e17a90088313411c36581889fe7139c7f9504985ea0ca275fc0b11d7d411e2e0869ea08b17b4771504389821472820c4ff0a3540fe25a9020a07b172c2e38548a0770bec057819301ee040c0408f0b203933ce2098cf2a07302ac0508028a06f093c13d503589aa0fda819c3f32063159c1ad502f821a115a816c5010a3140ae2b58358a05313ac0cb50278e2a1c6a80fc2fb203d409621280e8a04707546f947358dea1cd2810c41d0a39407e2758feca03b02bc0c9821f0432040c80dc569038d40661798ffca02f02bc0c9501589fe12b428c501380de00a2808c2bb0659403e135804b038d403606c80dd043201947f8500b8b9a02cc10f5009861a401e15983289ff70c6c7fd50058b220db2801c0ed031540062808ff69fff13fc25585189ffb0c3c1954ff389fe3fca173c2e7013603cc0c44ff7896a3fda7fdc0c70f1d3fe625b8ff789ce14627fac3131d893fce25185189f9b1e2c7e64ff18082022a7f7c59106e13fb605781988dcf1bb43734e95861a0aae1558e949fd7012c0e04fe985660cb27f3c8ef013622ca7f2c56303853af62758ebc9fc7070c0e0852d001e3ba27f0c4eb03313f7e03a836e85630c341584e2982c638a275dc15b086200e475d834a9fbb158c7edc04103893e4e1da8f928323011408e81810322139274ec06d1d393f6607280289faf14043534fd580e23df2446c43511193f4e2b783b70e85111e03784469fa318ac2d54fcf808e07127e6c5830b553ef62b78fbc9f6b012c7da4fcb8a0e06927e4c56f009e3c927e3c04b04e2070417d8f1084eb012c2b68275038d3f16024835688f311e41ba45b58ade013c1ae42038b6a080a7e1c4e501ca10aa7e0c0e304d6046a7dfc26d038d3ef6027835a88e311c423684e49f77112c7784fb98ac20ee43a14fb7809e3d52228c04d08a11d0e0248742874f15841d34fb58ac63ece13581c68ee701dc3b94fb180ea3b4a7d5c5871f553ebe2c385aa9f5b093c14c4fab875a))) (q (ReplayFast.packedGroup 6 0x6b402080291dba2ca426884df07ba0de44128b1d03ba076459c8b2507923ed422a8b35159610c441f4a3586762cb236ac04116fd001e1bc8035080a148439480070daa0272511c55d1445289e3088404944716c431385d0943f157416a84df0b621524342867f0c890c9619280dc930b189c2e7452596e62dac5a583dd040e24da192ca69064a2ce2193c1f117850c965488b2100560b64163855d0c5a2b6c10c8a9d143e26145a78a4514b215f40c381851dba290401a82d9058e0b3c2d58377078629945268a23174e08e41928a61052619fc3398a2b064e28f4231860f0642272a192c5ab06ee11841928a5d0d0a09d451e8525144d261652c8187030a3b7416c82cf0b12161c2c287df146a08e40258229130a1a245674985944e29845228a4109b2134426f8a4d08f61154218846113092a7654e8b2115c62a445ad85890b0e2aa25adca9d16422b8c16c8a91059e08f4015862d0aba2d3c7748aa983b629cc5c18b6f14ca2aa25a7c3ad0b552a760c38185058e0b6456d82191dba00ac316855d06ee2d3c7d78a9c969f2c8416382d915b60864015862d06ee061c0c28edd0aba1a242d5858703e22eec1bf8bb695c70b1c16c8adb043200ac3168a91059e2b8c1bb8eeb168b08e45d34b418aba3bcc2d54ae3830e061416382d915b6086476e802b0c5a2a445908b2900622d3c5a0871b1d8207c459286850d123ed45718b4496832d047d58b2d0afa0b640c282cf030e060c1b3845f028e0324579823908c63bac1e18b34969f3eac5968059030e061476e8b2900620b641678183029201fc3678ec1019208e477583c3166a0ad479a817b04ea2d12571c88d1e6a2b8a576c1e703e22d3a56dc02b0aba18b42ea85d10a6e2b6a570c23d1dd12b6e20785aa959f28f416382cf064e183c1908966953b2a741c4837f17ad2a765e7839517dd2a465348a9116712a6677c845f06cd2a46548802b0c5216c426c82cf0d4e2a562c185f29523160c01585b10c5219bc2f946f785b20b3c0c3818301921bdc1404a69964207d45174a65811a20a252ac6a70be50d9e02c836694a316c478049e783ae2d323d4c487030a134426f81871726276c56a84550862053c3d487a70051276e0c2818109a2137c08b8cd7022925160c2818308ea051a4a1c05700aa2d8c1438afc924307dc0f78b8f1f662d3245dc567076e220e1f48358910310bc36147e3973e0cec5cb83391726136426884df0d0a19fc5d78453176611ec217846110b51f7e0c281871e9d1f6635089da8b6f0b6416781870306160c2c482390191097629b85d6846b18b42d5402b96422cf43ec82c705b2087c015823504ba1f7c04384df09a2010c01f845509c60fe42db820b11020f844a1888315c61f8c7be8adc910710c459a488180862ca23f3c08d01391f8e27184d106820dec1fc89368fbf08d4517425d858e0b6410f87d9005608d451785b700862ca426884e300860fe401f804104160f843ef8acf04ba2b8430e8947010e24dc0e8837915a22b742c78f671dd109761f084d109c60fe416382d5078a3df449b8add06fa2b9c341827f0d1209723efc043008200fc3ef81811176021444080ed01de248432c89428fbf060445d82c709a20b5426f827f08b6248407989428b6f138c2688a1f0086010401f83f920e229c40f48a8d0b6e1f7c83c868314d229fc26884df1512115421889428fbf29a453f84d109be0f1c3158ed515061a0c54484550c360dec21889e68b6f29a45388a7f058e134416a84df153209fc22d8a54846b29b401587d9058e0b6410f85b70fc61f7c3f381f5157a2e9c11a81db16f51f9e0fa87e717b6013c3f9c1e716b11f9e1bf87e08fbf1f7c0fa8bf28fbf082c27184d10b1a3b341d183f908361f7c1f089470c2e2ce23f1c07b01b916de0f385b68c7718ec5f5839b17dd18ee1c2838917fd097626884e307f2060426f845b04ba248445d89430c9a03cc576425d87c241e45db8be515b618ac12e85bd124d16de2db807b20da082c3ec82c705b2087c271818509a2137c0c38edd0096158c1fc81f10c7641ac22d81db16d62b445c383e1086a250a31dc1db16cd16de0f8802b0b06082c3ec82c705b2087c0c28187088e3ba431d8edd1fca16dc2f38eeb055e0ddc5588bb70fc30f846f0463b858e0b6410f84d909be2d3c143828915ee2d843448b5708fe11940a982b5110516de00b82c705aa012c2b18fe51e0216dc329827a8b6f0b5426f828914a100ae3ec8015002e0b1c16c821f09c6136416784d105aa137c2db87e304721f9c0f381f503e21f840158b5d183218ec5e447e185aa137c5388a8d14f618ee2b1858905122992015c4d109c61f6426c84df0b6e0b6416787e304721f9c0f381f503e21fcc1fc823d0056005400b82c7043e18ec59c87e107c241e47d58bce8fc3082c4a0463b8c762f6c2aa870b07c20dfc3acc7611dae0d2231dc57d0666082c2d78589128a2d3c5db85630aaa1c2c1f085490eb21f8431d86bc928b162416a84df050e0a244a2856314cb1524528d06b0c89251626c835f09be12145a88af716c20f8423389448fe7005400b82d509be013c5ac8a91169d1f9e16c82cf0fc608e426884d909c6137c2db87d9002a005c16a8a650fce0d043f981e903ca294451e8a918b12158414485490d0a19123f3ca65143e082c16382d9043e) (q (ReplayFast.packedGroup 6 0x1a845cb8485175e191419984670c7a15642d646638b1206bc50f86890fc516b6331886d0b5a15223b8d06d16c641f45a6476796022ac45dd8bc114f6054c7d446d58ee2193a362c04501a916de3628f68864b021c51742178ad2085c0e24087864a2c740348087164200ac2db8766864b021c59281d91641021e15a82d9059e134426f8087064a003c032806900ce08dc57c8afd154207740e88227161e2bdc7da832f114e2b2458b845b160a10d44bd4325810e06140c1802b007a022c2db86d515e6051c14583248dab22e41438af715fa07a458745b7842e1b52192c4d909be0ed41e4847a810f021c007803d0055049e08b827e81c306140c38324810f1f5c07087f9010e0194034806b117216dc344812109b2137c23e89db116e074409345b78b6e01ac03480650cfe2462043c7f90fae038409084d909be022c04380cb0fbe22e41da83c908fa276c45b812703a21ea45cf47df8fbe048416c818509b20b3c26f8187035e0a247748029047a0cec2a08485024e2c840f48b390c4e29523fcc7d701c2247c04587f9035e22fa48fc12105b2136416784df00ca01a40358237117216dc33f8485024e24640e88ac316de23045c5491989b2048426f8485059e0b6411b8aad172e2d8c5d58bb3045a2306233897c9173305445c48bf878241bc45ccba313ce2d8a3ebc0e10ad21f5c0e248a789a2137c1e090310d12115a3ebc2170056020c16c82c720190386068802b010601a43eb8569038e09ac07047d79e061f5c2ae862d0b5614dc2e840e181a200ac0358069019e05a426884df0ad20cbc0e3845b01c21a243eb40e18056014409084d909be11f445b81ab166a09644538ab7179e2b74541808d01c1229e56588a7165122de26f84d108aa1364090847d16ee2dbc5b58ad1114f118c218814f114d22162b68fbe91071a2413d487f86fe0d9243cc185030e06bc03b802887630a1c2c484d909be01dc1448ecd06ea0ec423f4837801e03223fdc06f01911fde5d1838b172d1fd603b8ee68fb70a2423f478987061e223ebcb211672077458e47b58f6a2d8c0fa8b7a8f6b076c0f18ba28edb07c45b345b7803a007c2c18a1e81eb15742c18f90801b003407a45258aba16aa192c5330a6a00a20b4c56700860eec441402b82d22c8401581ad035e3052015c325005601042928b2103d22c6a015c5251642061c0c2802903e614cc043832500560b64163876d0b6e08640e382af16491db60f481f301162c6c59282ad038d16de2a085330836103c2e94525967205a60438325164200ac16c82c70aba18b41e385ab0b0616243ef8041019e086456182d9059e08e448c82c7059e092c124832b12cd021e2928087088e0362043cb3116420c94292808702d206bc3fc802b030a061c2db85690082071c0148e950eda2ca41ee8a6c8edb0cec27184d107e61f6c40645b796420c94292808702d206bc3fc82d9058e086427184d107e625042db83dd0f6916de5ed81e916a105a610286d50b6e06bc3fc81690eda0e3c546820716b11db60d787f902d21db43dad07714e11db610383dd16b22d743b68a26810f0c945908087040a3f743da45b7950e081c6a74169952229fa043c2d9059e14942c483251dd208f40d787f9164206140c385b702d2021c01487d710261f6e1268b3114da2cb4594800787ba001a3ebc2c7059e401a0b4c2d9059e14942c483251dd208f426c81af005616dc26887f9164216e4163818109be0cac28d87d702d21f6c3428f5d056a0abc229900d0fea0b943fb88b7117e230443c877f81e21dfa3fbc7fb0fee252a3fdc6b911091fde0778aca8feb247c45c887f126224bc17480ed0efd1f6e3ed8813030a061c01480410ecd1f6e1908b2482d30b3c26882d509be19f43418f650d12116c14c816909891f5e1928b2109b2137c339847b090a1a247d287679636079459245b7876a1d9a292c5b70a491ed654e8a6c8a4b0b6451a8b2100560b3c11b8525158630542c0c5b11e79149659087db059e0b6411b8581058e28d410c83250302149429e87d70f6a081c04d8b530fee3ae477a45259642160451a83250ff214941bb8c1509c6136426884df1da61fd23fcc185030e0ce402180288a4b2c843ed82d90b020b1c51a8219064a138c26c84d109be0fcc60a8525076a1fd63fa8b6e8a4b305427184d909a2137c76985250feb07445aa47db946a1f6c5904581946a2c842c087db94e607445384581859e0b642db823709c61fec1638a3504322cc41928b21005613443ed87f507e629a41ee87f90b02081c04389368b032d2c6748aa70b0202341138f568ff306140c3883700511fd616782d9046e1f6c0c2818700861f7c01485430fea2b0c79c8c148feb41bc3fa47db830a061c1bc8a6900861f7c01485430fb63ce456187f894d32d445598b6b040e089c48c45b7946a2c8453485b718292a761038b1a8fb70b1c16a837707060e048188b59181211242258207183a2b9c13f825f0fb516de01582c705b228d410c83250aba16dc7af86271dea0f042d54a6985b20b3c5a247fb8ff60b1c16c8a35043200ac27184d106720fcc59082cf174e29a411c4a91840e2d423fdc2c705b228d410c802b09c6134419c83f316420b3c11b87fb158629a67af8c14946b2cc40c381851dba138c26883f3035a0c940208029146a2c845368187030a) (ReplayFast.packedGroup 6 0x114a2f8c047008a09da2f7c5ef0be12d360078116969713f4185817e96730be459c4b4589860f4a598cb31008209da59cc105162e411a4acca5f0d3a295a439c6af12b106fe08781bf04f9207640e86af10e52cd60d881af04712cc613b8b050389194e12786570ca62862100c69b04012cb60a0813d005128f634c8a3c964b13b476d4b1d98aa311c0eb8c448407024c101415f8dd2057a58bcb051f9e09da587c31920952c1613b856d04f528ce1278a32960300fc08b478d83da37ca37ac6f50f192bf66358c5f03da31ba352c5e90d492bb626e84cf08a92ade55b8c4b1aba078c6c2446b89f611aa373c6e702c11d763ae8dd7204631ea3aecaed03c607bc6e447558eba1d5257cc2e315ef03bc0c54aed98c2075c6344ae78a7615042f94ae3802e009c08b4ae183b231b2334c4270cd2194c1294add8962120256dc37d19312b5612782948f1b1e3434f4ad185ee043c05a8192959f356c66e822d1af12b265618a3f03e6294a561ca3b172207dc5d24abd97222d940ef8a3a950f164c5434ab7956e07840ef8c54956f35840fb8c469567099416f4ab1849e19bc14b4aad9c5e38ac2ff8e2c955319bc3fb49eb8b9627aa553c6bd1f2d2a862238296953b1964548c10d04f92a362e6821c8f531d2c2f287a89513132481a4a8780de3ba2541c6af141529fe0988f848eef129c210877694f706141288ea4913f103444f4a778c7a16da37dc5090df529ce27984e494e303f4087802894930c6412785a9149a3b8c3378a490d263e2c2f285e90fee0a5c14c84c309a23c04013814694db0c0418188f294d30bdc1698265043117d629685f494c3163c52ec0731dd1296607c802884a7094c3224a55855235aa2dbc5b7111921c613c827b00960712437c86f10e21522526c2530ca63bba524c6570d1929160238f70948316a431b4a3d84a60b7a110c22104fd07f616f8eaf03fa152251cc1bb04391c1e3838322946b19042a4426384c60b7a2f8c5f10a9122fe27788be94670c5c16f4a2b821a116250fc91f038a01041e94a198a9228640e6829684430b4c11046498c921c5250cc66b0ce2152250bc2f9032d27ae17b81bb03f2086a2f5c5e70bd6152243fc8a7207514861bc85208edb0e7c3b64663878e198a1d8c3950761176600885d88ecf15cc3b3477f80b221fa175c2eb0efd279e210905a93b70ba48014719870a1c624bdc0611ec1259e01c8f6a928b0bb483447f389761fca4a1c2ef0319250603a8944926f0e5479a488d8072223223cc58d08f124c60338e2892430bec7f64213808e084a1a6c0610699178e302857d045616bc2f14879867621e248fc04f1d4124661e08cb88ef301dc3bc48c19db23a9c10c48bf832e066404780fe917303bc45bc2ef0315229e0579046913719bc14c488195162a24272446b88d605fa006c08d006600323fcc4fb024a05fa3fbc509063e1a9a3f9c4c909a61f8e32c902e8fbf08e411e808f20251f5e27881988f6b0c742f686a48f530c7c284874b0d4e17a47a347718aca29422f0c5af0bc11db62a88eb51e6908562b4821503891d9e2a68f80845f0eec117474587823db2391c0690e89198e2c484150b550e8e0c28187074518ee1f485ce8b5b01b4064457b8af62fbc5f5838d179d15ee2bd8bd707022f4a2bdc37b06f22ffa292c22b13010fbe2b3804907de12e41ae451581962b82271c22b12d913662ae823489a3007c78343b182b2226a1d1c1ad008e00a2193c55106910c961d1808787d23b62016cb3d010e0c943da84d1042e00ac03b8087064a134410b802b064e1ed4037807305b2136416784df005a07d45f98b0f157a0ec4144823d18321214610822b118100b604383250f6a134410b802b00e600b2268c4d1174607bc5a644d183ea1fca1d8c5b1010e0b5426f87b5064e0a1c01681f503ce2d642b482170056007c0078f01038e09b41448644805b021c19387f715fa2e5c5d1894303de15dc5a683650ad2085c391802b14ee1b44007802d00fe24840a58ad4864f0c9c0fb81f5171d0c9e1938ba2810f15741d881ad042e00ac00f84e30b0a021c2d886271e91021e0438a2f0a4a13445d581f11791134604383b1042e28bc292802b09a201dc2d684e30af614522d6cb9703e22eea2bdc3771dd618b433e863a8a2b15f404383b1042e28bc292857b005a00ac02883650e461b4428a807e8af729dc0f88a7a8a2b0ec410b802b010e28bc29284d100de01dc27185150cfa1d9c0f8815115f9149633f84e389c6145604383b1042e00ac03680d289c70ec410b802b001e15740e382af059e0b5414c44d189a21db45b144d183b6077c5c74217808e085a1d8c0870ee216241d88a391466079451e8287010e079451e8a2b09b20b3c26884df0d121a1433f847f149a297453086a708ca138c31686271492145452c850d0d422862271c087149a119426c84d10a4a138c2d68a4889c70ddc1d683b9148a2904030834d00763d621d8c0870ee2162427184d909a2137c1d88b4d15da0a1c57b80550d121a1433f847f16ae2d7c5b0815308ca15ec29283770cc60eb41dc8b5511022d42331cb5709b213446a785ad8a2a18942868a168af72d5c26c84d10c5a16a46a78515073614344f543b183d6079c5c78289059e136433186a917560a1c57e81a90b1206bc2ae82d509be2ecc1d886850af6)))) (q (q (ReplayFast.packedGroup 6 0x15a410f43259e3e3d9407441c983922cac1bb8325144a0104035808b06761a6c27082dd0592135c26782d709ba06b42b78703090633a45d3810d0daa115c1978ec28dab3c8c116432583923cd41928bdd0b3b3cd40d6856f19d2166e5be81db17490c960e48377073a166c2ce81f703c60c940888b6c864b0cec1af869b09c20b7426b84cf035a013c48f856f0e063a6c76c8fbd040a33a45d382590b1a0f64216832516d22e345c288851ea22e243af863d0da9170e2d785ff0b8528960d681c9148615bc6748a371e6a289452946ff8e86087a0e4c33b0d36138416e84d705a2133c16b81ad039233a45d386ff00ea0a7a37fc05d072e06b40e48ce906ee0e4c1c786ff1ddf28dc512c1dd14751bfe0d6833b19d20b6c27082d709ba01040e282811e3e3d9407480292072025c067852b973a07745ba4281974207745bc422d9eca05c413d41c980ba0e4c1cb837700a315b42b4852d0aa20cc416882d705023e74028807500ee01ac51b8a4f14ae297c51285791dde296c2d7822d0392298c3408294839306ac31e852b0dfe072206fc33b05b6138416481ad01a2022c04b821f005203e40e0405d9e6a2cea006c1ab04b2022c0a4833105b6138416b84dd019e034455f8a8f012e0174014826901be03a4574800d1e3e10c46054f35835a158c5b54ce98d361a6419d8ce886c311841b045bb8b76001438a44499f7a112c2244f098c4618245d64f0780963f02781c37d111918ee34d85fd0c46185c525863b14ad3bee2a883971e813b9e02782db05923b9a77acbb50c7a2ec2777c69b05b60b4434b858d1faa08dc2fd4ee79fa622ec10f4b6b8d361a6419d8b6a9dbb11247de432596ea2db45b8832517013b6e23a8fde9d870b4416b82969d5f3abc1c1838f17a13abe5f6837d17a93a96752837d070e2f62752cbf107262f42750c1631c4d3a6e34d8699035a0ce42b785489d2f154c21783db068d39b62bb857916e139362a8854f17cd102e7de840b0b69391e02f8f729aa315ac6e64b4f856e3c22362c2f5032500061bc83db0aaa0d9400083488ab32c740f781e31a8906e601f86c4806f00dc2ac81b88edf09b45a7473b9aa2118c293849d0c9e1dbc39d470f80ce00fc3874e298412253a6fac15308c612723acc3e1006a1d643854dd59bea37543378dff8d6e1aac4e04df59baa169c4df866f1be71abc5064de181a208726edc9ad0c9a28526ebc0691dd1128621784a0969b006c5a64dd58cfe0cb26e6c4e709463a6a67cc8b71e6e05fa67bc9db1e6e1fe267ac58706d933c60378ee095630abc5584a49855e29223c4c05f0f111bde7ea86f68bb306042ec4b3585e63b0a23cc07508f11f7e16c802d0b720b1c10f4351966a1f7a19fc2fb2039088e036822282530cc409441138cb20cfc0898cf11fb21162080c65906a2040422b4c8d991a0e3c6584bdb84f2114413b4bd397a633d467c822919ed2f4e5ed8bd31be12a76160829890b70ae454e44958032003c05c4251891e125442d40f981f20942570cae11bea076c63f4ae183e22b826e4cc731bda077c7014449889209ea6b2c3030ff133a62ca8548987730ec7158c7903ee3822110c22106ad31b66328c8d18da32c21b9c52d06e5337616582c104f1335e082817a9973039408b4c6f835a31ba3aec4c307a1098e3ae8263174a28ec564c1e316c92b0e5648ac2990f31246ba81e31ab532161cb8e589467060c5194ac9959207c40fa8bc498cb3194731837f1ced31be0d8821a98db0df464d4c6587160e5c72644299f7a0fd2128c42904a11b7636e8fac98c33b641aa8ef10ad609f261dcc3b03e207cc6584c3b990a07d47234c218abe158c13c4c1d8ac20d6a110c04f044130660568028982b15a47ed425184a23e6212ec52d04b90406080802883fb0bdc0fe4a59808a2962604ce6d1d060e2c6534c05848a1d725ffc56706a909a601f8a590115042e085817e84c709a41314afd97fe302460281d703de2bf2604cbff03ee078457e4c0598c6078c6e54bff97fe30140e981eb15f930166fb81d5190d2ffe6ed8dcd03be3192110c2f7009201341104bf38a7210aa5f7c25101f203a25f5c06d00de2b525f2c1d31a8d2f7e11582271ac92f6e11582271bfd2f4e1168e2e8faf02c43eb4bcf9c5a333c1068dd4979313bc4904b518036003c08e46518ca22d42353c2c10d4d2f0e10f804b20352f067898feb0325279e27789e6851f0a3c16f4bbb816a2ede0818192976719340798c3a96df0c4c5b74a359d5228d42724baf8366009400e8147053d02de2788103016d2eae0db8d46816f02dc0ca4ba78b223bea5d1c343086d2e7e078905e96e714b45b94b9b85ea3b0a29fc5390a7d2e5e008802102352e4e33984a50d1d2e3e0768d029717181c6ba4b87843216c45c1c5690b9d0986174826103152dfe179900896f7095c14b4b778c52087232ac45508ae19541ac435d801e0d725b9c52f0bf50986079826096df0bcc1954b6b8b0e15225b3c2c305312d8e18b8fca84630c343378e9682bf057c37742038462080a5b0c21916bf15a45ab4b5d839608da5adc1f91d5a086c0238b598ac6071a211c2570ca2108a5abc041038d2d56339813b0e7e1fd456e4b538ac608720c5c2e901e6062a381c04f1da10986381826096a319542a446f585de1bd44a14b4f808e3e8a19fc33f0672) (q (ReplayFast.packedGroup 6 0x2e822a5c54b166d17763ac8a8e8a9705942a5800b0bfa15fc08981c90aa217842fe857f039207dc2cf87511df20d342ee8a308bc3167c3a88ef915860d340d58b028bbb06ac57a454b8226138e5ee84d1977207cc5ca432980822f642a8857f0392133c26e832f08a630442cf87530ea23b0477c8f03069a2b94586826b1d41002e0b2800b0afe072434d8329181e2f8c2a884d1184a085c2b485cf152e2eb41ec80350c42138a268c5510afe0724309859f0ea23be41a68b150356296c0fa8bac878b2b045f0805f0aa217e2194c57f03921a6c34b85f70be6163c1948751078a2db42a8859f0c422d921e2c2db05a207740f18a3b019e08da194c1c91df20d3419481dd03c628ec5d081ab15fd0ca65bc8afb035628dc0fa8b64835701041e28f1e80170594303835f0226002c29681650356197c0e484cf0d2e1374194868d201e116c35089ef142a130c25e88ad143a1ae44e982b7135a376c0788aee86530d7c089816503561a1c0e482c905a21a5c35089ef097a287435c832913a506ae32f81c90d2e1a8430389ef079e1a2c0b7c32f0d2505960898b3a80db0c844e9400b8226072434d86990d2e06b40d5800b0a9201b434386a1106a0f14561406d835a1a6434d8549002e071c268811305920b5c59d816504f601b456141658d2e096413581650d4221da0b2c1c90c162b5c5ca8a77176101b61e2816f0115002e089856900162cfc2ff8b3a8017044c0d5856d0ad214cc2a5857f03920b2426781ad0016305c5f08c270b3e1d4c3a88ec11df23c0c1a68f4b15d62c4c560804b02ca038c0368029011e2a4c01a834b085a06644e7400b835607240058697095e1a844f7400b8ada152c0d581130392002c192c69d183d002e2d7857f06661a5c2cf87511df21d8c1a68f4b00161af431e8b19158e01b4192866113de17841e2822514be3ba42d2c1e317110c964f68367078a297a005c57f0b3e1d4477c800b1ee506ae2bf865f02260d7c19981c909ae13746058bd908f6154419285690ada303460885ff0b5e18f42cf87530ea21c5477c81ab069a2de4348828716190c962a881c90d36138434c84d7099e1a5c26e81ad0a920c9460682170b9e22045d083d9006a182c271ceb506910c962ff85af0f2621dc4348661154d044e34d86990d2e06b42b1832509c60f0c20d840f0832089c2d285490be6044c6068c0f0bba304c350860110ed177633b869d1821044e0d686990d36158c2a4802309a2133c00b8b5902261a5c2f98059108e2214478886f0afa0ccc0e488830bba0d9442287910e36192c32448f197c63094217883f0b7a217a442c885185619dc6144885835a1a6434d85630a921a5c4428677184e1804437c8770d5a21ba442cdc3185a2fa413a8af10862180442f484786be135c26e865f08c211ec42348838d2e210c43285bd17c23034218842f15d609d461344e38ac61b545a1857d03920c9402c83650e361d6c27180cd16562c8c53781db0e162c7c59f862d1dd5138e2b186d505a2072416d823d16862a942718b22864b158c0e48325042e220c1e386d5019e2d0c5528b2314ca29ba441c563064a089c316840f1476158c0e482db05a21a5c36a8eeb14b628dc11c822912e21aac4b743258fc60c9452b47e39fba08b616d82c904590c96521855512b2290c0e482750d0628a452786850cee28fc53184611d75089e34d862d0b9d072619287e30e060ddc7de8227039214947998b2f14620e2459b47e3844e07245978a3106fe2caa36ac5831fa10fc627084cf07e6085c1f845258592133c16b84dd0cb2220c22b4325967607241138b2f071628c2116c0d1043d089e11681c90daa019c03482d105ae089c4428eaf064a2fd433e829e864b08b404081c90daa089c757806700d2019400f869b0d3206b419285630a92168429246dd8d0609ea113c6d5045a07241bb891f1d363b6416882db00ca01a411b806705921a5c040900b0bee14945f68ab916e22e641138bf88a4b0b4416d82370d2e17dc36e826915f62bfc5858aa3162a089e3088227130109a616882db046e0b5c29282691749149634b85f70fc62dd45558b850c2214923f1c4d70d2e17dc16881a70fc62aec56288898c2208a44c047e38d2e17dc16882d70ebe09a460d475f844e135c26e88f1111226040ec81250c222efc4be8c030cfe121236ec3830a551b560e482db0592034459786d506fa2cac48f8169043d1b56116806900ce007c168869b0d320b5c0d68b3b0ac61524134c585053d08b602081c906ee0b6c164808b04d20ce4299853b038a071c36a80d1043e08b4752823518162fd41bd8bdc845b0ddc04582c905ae08b43418b3b0dba0df459746dd86722caa36ac37705920b5c4428eaf045a1a0c5fa832597ba0de4601426986ee010404582db09c20b2416b8269064a1b743f186d50e051b7627082db06ee010413483250042022c0e482c905ae06b44428f6502e21b7481c8b1703811b7602083770116072427082db04d20c9444281711e3e0b4404b80c10ebe1b745128b2b06f22cba512cb9d177e07645ba432581a2033c04b426980820ddc04582d709ba06b401483250fc603443af8269025a03a23f1c3770082022c0e484cf09ba221438187e31f7922164428a2517e20de46004a25871a0dec5f6488597a22f541c08bd88ebf0b6c16481c1038e) (ReplayFast.packedGroup 6 0x2a3c1a48a670813111c1d8840916ca07d40658a368813078c0ee80cb14750ec653c81dd14e90d262a885771e52391a0b5c0090c720d342fe84e3006a002c0e4856907622e940b58abf088e2df20b5c34d00120fc40e484cf0d2e13740ed81d914a62f14197900f02d6307c22d8ae9069210d438889f70e561ab420444e380be1482203cabf155e077455543b18aee1d020bbc5a91049002e5a18009069a0fc42718177080e152c60b860913e600241f8834d06be138c0bb81c9080e152c60b860913c20f341ee8a93001614b416d82d1076201a428a400b869a0f7400483f10a962a4c26784dd175207cc5e3900f0ede116c0058c27086a27fa2a5c69b170505de00483f1069a0d7c27181c90d361a6426784dd035a17f42a582170ad2175c102857d02ee40f44158839079a0f7453c81f314fa403c197845b00162a6c21a884482ef0d3410b800907e21a6c2b485d7040a15f40e4853b02ee0f7453c81f303ea077453e8a2114ea403c19780410b26002c54d81c7153e096453b4177869a085c00483f10d3615a42eb82050afa15440e489d502ee0d2476085568afb001c54741778ad2085c01c803514d605dc53c900f03e629f22abc1c90e5210122a5c00907e20d3431784e383921a6c34c81ad0ac6138c2a4882b10720f6c2d4869b0b9e214c3088ba889c7158c34d85890b42173c20383b185b60b4411c83b0880f0f6c30189f287632e044448ba8869b00241f881c90d361a6434b81ad069a2f742b183b117c2173c3138be3080e15242c285a317d21a844f143b1869a2f740048bd50d361a5c1d885fd0c062a545f143b18aae2f8c2be800907620d345ee856317aa0fc40e4869b0d3206b426884e307be1da4540872106ca01642a54557876216e41a68bdd0ac61a6c16d8699059206b42c18549002e071410f844716da2e540ed854b8196290a271c34d17ba158c0e481ad172a138c2b885830b122f8c5b685af1e85138e34d86990a9220ac2d4885289a327cc4ea88390b4615221d8c34d17ba158c0048bd5039206b455a84d10e3a0ec45ca44d180be1a6c34c86971e0a0d947a58b6d0ae22f8c780845d8be6101e2d4882a87631a6c34c86970e561d9420385e317c6160c2a483678d5a21621a6c57700122f540e48b9503e607d40ee86231772290c5b6832f051239345f4859f0ea23be41a68287160d0a4e004863882ef1a6c34c81ad042e15a454785490b46173a0b5c5510aae307a089c009166500063a987511d823be4000400b87b60f74575821714d50026005848702260d7c0e4869900120f3c0b58bdd14a601641b3856d04ea2bb4574865d07620564218826d02ee1b0c5e28c2303be0a4c5be4367822605ac5ee800914a6002c0e48c1f085e24dc38687131df23b3c3a68df518462c44149859a82d700240b58a4303ea2e520b5c1130016121c0048699158605ac2b6827506c309b4576865c82d7044c0058009090e0d7c1e78577158615440e48699099e1374229816b0ad2403c1b08a5f147628a421781dd111a20bc51b8ec114a21d4c7bd8a5a86c31a5c0fa8bb1085e1db435589e882d700240b58a5f03ea2ec20b5c69d02cb295c0fa8ba88013044c0b28275065e2cec0b5800915b207cc56b416b8226059419784e280130724089800b02ca0cbc59d85770e0a1c3477c8727001205ac1b38b6903ba2e420b5c361179900260e48113001601040b28fa304b22cec2bb87050e1a3be4393843103e600245da81f303c20d9c5b2400982b6118400486c282cb044c59d800b039215dc726816517ce11743938b1902d60a1c23ecb8903ba2ec20b5c16502d511760e4871b1d82259c577816702d705ac5e54167a01e09ac2b4822d1fd5059672685770016121c26e84cf08a60d7c0e484d702ca0484231872708fa1c7c3908ecf0eae167c3108697172a10bc22e8a1282cb05940b3849b963e0784593416782ce2bec0ee8afe82cf01040e482db05a21a5c03381670116106c06780d1046e17dc24d8a7515562d945328b8489370774591432988c22e320b2c00b090e137426784531c9a0594089868a82cb15dc00581c905120a4c0b287270651059626e835f09ae002c243829308fa0a242bb81c90d2e1c7c3908ecf0eae167c1b384d1085e05921b3c29305120ca658181f315fd05962318a130d62126a005c00b02ca0ca459341ab8d2e06aa194c1f3164505ae0f98bb08017002c0b58b48835722ac35688a882d71a0400581131816304c2bb867b18222f646058551039205ac572888d1d821d4c2cf8621174105ae80785690d3a3032005c00b0836152c005832916561a1c2fe857f022607242f081ab02d60d9c2a885a5085a3c1c2dd8a5f0cc21d4477c864a8cc317f40e4859e8c9715fc3bf45bb8aa217f42bf84350b3e1d4477c877f145116961b38551022617f42f0816b03561a1c2bf83330392133c26e85a5201e116c2dd8a5f14523ad444645bb9e82198454c870c8b4b07242b482870696169452f434b8aa218f42cf87531d823bec1a583470b76295a1b3c1130bfa17840b581ab0d0e15fc0e484cf09ba307c529864b0e1a3be41b3845f0cc2116c80785690d3a305a330c41d0989192e2ab81c9111a3d04574842d1e0d178659d81c90afe15442cf87511df20d3457a4329801617f40898c0b0a960ca42f08a4e8bf31d4c3b345e183ea))) (q (ReplayFast.packedGroup 6 0x1c0c2b781ad07a233a406f4035a01e115a006c113000a3a6c381800d077a00d42c780de8227001474d80350b1e00341de859a81bf01ec16d82dd05a22b0c0fa826280ef18543018c1a806b001400683a507fa0ef403d85b91d3615c448f81c905b60b2410f8633006a18740fa81db16fa164c561876f17ea307c60d8c23066601642a985af0c7a0d944269026806b001400683bd07fa16e4319891f05b60b2410f83a500f63a6c2b8870303920b741688b99175a2e9419980590b5e180c2a68365109a2b0c131871b0ede164c77a8714801b16e41fe8005123e13842678ed901660fda002c00d07fa001403d81131e6a00d42ca807702220dd425783d2806b00140898f350692166a004c1db16f9001600683fd07e200240e4869b0d3206b400285631e6a2f4401a80df17ee0f6c26840df80123cd45e88563001a0ff41f881c90d361a6434b81ad042e152c0b58a8517f20f740bb85490b0a168c3ec8bfc806b00240028f35173200341fe83f10bfa18742a58bf6800b044c00280df006905560ee8a3681bf055459f833b0d361a640d6856919d215242c680de82ab06b40aa8be10ad233a41a68b9482ab07242b9800d0c1215442cf87531d821e040d68b3f042e15a467483b0806b001419d800d07fa0fc40e4869b05b61a6416884cf09ba06b460b8bdd14a6085c2b48a8f19d215245d283dd16fa163460d8239045225ac1d98369011207646058975110e2f14246815508a625ca002c035000a2cec595804105a20b5c0b3806b07660a740458f1f02e20a620b3c16700d606b4674856d0b2a0dd47c184d709ba0a1c3ed4167801a0f6c30a80410b720cec1fe83f103921a6c34c84cf09ba06b406f858d0a9215b40b38b8904d62de4229842f0c7227d2135cb8900d6133c26e83b31eca2b4c22d89d682cf01ac2bc81dd03c22ec45c8805119b22e820b2c171011501460288e9681bf2e140ee8bac800b00d419d800d03921a6c34c81ad14a6296c521854d0b1a0cc41ed85490ada297c06f8ceb0ea61d4476087751bba3a5c1a38005149e19242948eef0b1a01dc1ba845f08e6199453140df94a615e42ba8a3714c60a245614035806a28ec006803514860f6c1988a530ae6153430185db0b720cec1fe83f103920b6c16882d709ba05943ac863312f2288411c804715860a1c144835102aa03a45318a5f04d60d2c326899c806b003430185db0b720ff41f881c9006a15341928633064e0f6c3ac89d907660d840658167151615b406f8a9a86c3176c16d82d1047a1fd44bc822b080d0c9e30185db05b60b4419380cb047a1fd41a6c1dd16d90c9e2dc82db0592087c54083df0416251a06fc0df1d2d01467608050864b003430185db0b720ff41f88b950c660f6c4f9416780820714102854d001a07240b38a8107be08b63b387550b85059e02081c5040a15cc2a6800d03920f6c2e1875b00a31d4c6754035801a180c2dc8bdd07b62e945ee85db001a0ff41f881c9099e137431989d90766302c01a856d183e114c21789f4806b072400683fd07e227642ed82d1035a33a450f8b7d1d6608a44bc400d80120724599800d0b7200d4028816717ea2f745298555164603442ee834c82cf3cd43f18a4680a32ccc006800900a208b40048bbd001207c45cc40519e6a2cec01ac051166600340b380350c2e044c1a68a3a806b16640048035165e0d345614035806a0d3451d832706490d361d78f7f168500d6006854d0012072452380351d821d4c2cf85751cda0a245fe4167966600340048167069a08b60aa822c869b00240fb8bbc82cf2ccc0b38327069307d4564416780f6059a028c0511645055634c856d04ea0552116c69d17f5037e76085f880a32ccc00685b902260144020806b075e033c11680df06e60712028c05103ea290a193c4d709ba165403b828705123b341ba83ab08fd014659981130ae600342ff854d0b7207243ac816703ea28843b78a5f1d6a0cc42b981c9111a28a48078051085e0d2c53181dd051228da028ca4f075601420b3c5991585059611282290fea28da089c009165d00d60048bd103920cbc5fd888d02ce2b7a006c009039200345e88bf70ad22e640b28bf50692291c02081c704b200d45fc860b03e62ef4197826b17f6044c56f40358692291c60a8205042e2a1401a816517ea2e640e486290a960f6419387110dae1f9c55c844703ba2dc21a4c16517ea089e0fa8b9882cb2e642b482270c5a059452381db16e2103c77541659732072416d82d1078e198c36a8b7117f208e4114860f12dd00360d6833b1e6a05945ee8c170ad233a45d28b7d03b6294c020806b075e00340e34165835a0d24674856902220ebc0b2434996460c960ee8b1e82ab1a1c1b041138aa222342db8ec10a4e0552004c0090225002e1f088388013072434d86990d2e06b400580090ac6160c22e854882d71a6c4c24009869a05ac1ed83dd0012305c10b8a8e8013002c1a6816b07ba1a6c34c86970812002410b856914f20ec45338f0106ce1e22004c00b069a05ac1ee84090aee0f6c00485fd03920f12004c00907e2152c60b8409052505ae005800907e20d7c0e4816b0a960d2460b8293174a111c30e8b7d13b207641e68bc5065e0c921a4c00902d60fc430f89f285271a6c16d82d10d2e17cc2fb858f046d05ae005834d039217f40b58293042e) (q (ReplayFast.packedGroup 6 0xcec19c83951b150a0619d8c4e84f70cec19c8d8f1b3a0dfc629426d824a33ea135c31b034909a6274906684c7007c00b808a84730cec19c82391b160e0c6c8423986f20e3c6cf422d872e2b6a113c2f1169d081620c851c83931bbc398843883571a5c2808ea8834f2b846e4419d886a06720bbcf890c5a08720b7c285050505ae2d885b3047905560348f5c82270bd47fe41018a06146206fcd9f03d235ba043c0871a5e11946d2408788c6118469c4083810634142178d0e810710cc2188d9680ef36c46b981f31b0500d60f4803480c73b64059891e80bb139c28b4035801a07b4703400d9c8a07947124009809e001443c8fc8800b00245998035000a1c0c00683e90cb216d201ac0050e06003448f82db059219642da83eb043d00360068b37000a1c0c48f8205001a00d42b7900f099e137422b840b1f7a0eec1dc85b507b20fa459d8339039228c434d869900ba309c2a681e317123c041168c2880bb0ae4566843302b206aa01ac005006a0ee40068694806b0014164891f010e0b6c2b786fe801b001438182c905ae003401a83b7089100d602e8009006a300a02ec00d000a1c0c16482d7077a3ccc76e40358012017401a8c0680bb00340048bbf000a3c8c0fb8a4a806b166400680050e0615bc16482d70c8e09ec2258eff15850036006800916650036002800d0d360ce434c856f1e021c0c136804f117600d4612869d185100d600283b71db20f6402788bb006a3a6c00685930ae2247c10281c900ba370c309854d0b861d542cf405d839200141db8ed9006a1a5c30386a1082a27ba01ac0051d3600342c48b3a801b0024002891f1dce00343448c02801b0024002891f1dce14aa004c0050e06247c02782c905ae0ff4004800d006a0efc791844b1db209ec0b8808b00ca02cc06c4035800a00d4006805d0b321c0c32c8694806b003400480050ade133c26e832f0069003626b80050ade00242418eff09ba3a6c006859308f6247c7de805d0b3216d434d83390d323c0444f8f09140a018c5fc8c2b08c2303a031c05d000a15bc00484831dfe16d474d800d0b261a6c19c86991e02135c26e847b1e12247c7de8599113e281403183d90e06072403b8225093d01de4c082451d2a26fa031cb99176a11845d0400d800a16d42b780091dfe3ef402e8599123e0034784889f00c62d945d081e1172227fc197900f176210cc56b4063800a247c7de805d0b3216d4006889f1e1215bc0048eff03ba020c5bc832f201e2e240b58ad2801b00142b780091dfe017414080050ade002477f8e9b0b1601742cc800d01be01dc13a900f0d21003626b80050ade00242418eff09ba3a6c2c5847b0b6a017400685710e06096448f81c900c60cbc24d40df800a15bc0048eff00ba1664219816f08f9020e0ee81f316d101de56b81dd15a5018e0318c271762173403b40638a9e020c31180770b3e17343a88bf71702370c77c80631e61020e5cc8b65176a018c31e8f311e1a193a03bc623142207741948b7080bb0024002805d07822cea02ec00900ba001474d8703123e013c76c8fbd00ee0ff416d82c901060434387808b00ca01a4805826915f62c0c0ec8afe81070b2416b865904f501de1fe80051f7a3b64004805d0e0615bc48f804f05b60b2426b82d109ba0cbc8078f6f1eee05c4045806500d2402c11b81a7052614945be8ba516222afc3af8c1a801300140048077010616740028e9b17ea16245cc81db16e1020e03b8009044e00143818077035a15bc674859901bd002603b83fd0d36001419c86990ade00247808e9b0b26162434b8637020207d460d8c230c22020a080c3fd0c6e1a5c5d28bad176a3c24041407787fa003452b821701b900260028e9b0ade01dc0048a3b0c761844529858314b5002603b81010c461844131800500123a6a080c077000a3a6c381810101be2e92080c5830c1a2eb203bc00d000a3a6c0e48077020205545d48ba516ca085c2c18a79175a1c6455e8f051f6a1c7456b872b02b210145d083d9022505560e480051d3601dc08081550013160c004415580b200340028e9b0ae207240ed8b7d17022e1410b81f114ea0d945b487190e3a3ed43958ad3144e05641ec8b7902270ef476c410185b60b4451d8a3714a6160c11c8a5b045225b42d1898080ef1664002870301be3bba006c00d022601dc5298a3b02aa044c006807714a6185400285b907fa3a6c2b783390d361a6434b8f010b2618cc52d8a6301071a845064077800a01dc48f85b905b60b2410f811307fa032c31c829280ef001448f85b905b60b2410f811307fa01dc3198005039227841df8703123e0ce426784dd035a02cc0508083020216d20b5c43313fd044e002891f0b720b6c164821f001a3a6c2b881c90b323cd42c1858902ee044c05989188227291c51d8a5b146e16bc1148f451e0900362dc800d02260ff40028e9b02d63cd42c6863282d7001474d85a1000a247c16d82c9043e01ec1fe83d101663b62089c00d00f616e41fe80051d36044c2ce817704d60f440b5426b89ae13742c2858908f609ac0ed8ba117322ed42308a0484d7135c26e847b16e22de41948a0484c72eb40ed8b8482ef18743018ba50b062eb2089c00d00f616e41fe8599022605ae002856f09c2133c26e8ed91f7a0fdc561876f02cf403c7b741138b32003403d83fd000a) (ReplayFast.packedGroup 6 0x101600585488053002c01443dd9d9a14dc1eb43a79daa003c1d34167865e059a1d1c06b1d710cf6157873c8673010c1ab42cf80d214b4774427b898a1a1c22d426b8842128c229423380160c540fc824f046629ec0c387df0be200a45f58b5c83130bbc04d818884d3013c48f8f9b1da1028e00580a31831094600580a91e4108e66958c4b0296340a0dcc00b037200a404f811482ef002c1d1802a806b004c78d4027990e009c62a81db1ac1009e0fa81dd188d002e005840680470ab47d0401f818e04ca005c4090015005e063831b1d91002e203802300161d2c13480348017094400584b509563fa4013801f028e08e43ce881b102a1f34092801704d610143dd40179fd208e43ce8251001612ac40d87cd024a009c00f8147096a0ddc2a08533002e0ce4275901f0e9e1f74058880d02ee175c2e08d4084730944134800b0046151c2a0853b0a660cf434b85010d521a8c1678a350cfa144c11c42519fd2008c013801f07ba212c12884bd095612d4243880b0f4220c4417841f04f61f3c0a38303024a11ac69b865f0d4220d4239c5010d4509ee7f48251097a202c011874b04f5119605d8bdf159d118e057821888c3106c520445d86161fe2218c6bb086207940f481d11bed10c621881d30f19112e2d4869286e715543ac433b87060e74644429381660fca135c251004e005c26084b5022d008e2a0853b07ba212c011829304d6204c1ee884b00460a4c134c6af10b106ae18b81a280470f74425825109823fa4011833b07ba212c2088269089613a42dc802d03560dcc19c833d09d20fcc04c825112861bac74c845d10461ecc3ea8d65095621b222ec2510d5e1f343ce830b0ff212ac40d444b9fd2008c19d83dd1096104413484e90b7200b40d587bb0d5e1f1a19dc33b00460f7420e884a88170b24195433b8676150429d840b20322dbc2fd440b8676150429985d700460f7442582510c721a24196433b8676204a1b9c3dd1096150429d8ffb0bf50cee225833b07ba212c2058251067212d457186af10861f1c432883506e61eca225c3dd109611262808b0e887735dc1908d8686770f7419d44339b96374c0ed8c62886337ac0eb8e0a88170f7442584098982094219dc84b097a0942194c0c716c505de0bb880a84db1c1c6b2426b822617ea131c0c704d5008e203802307fa2b9c149826304da1efa131c26304d109b620484bd08122b9c011840b04da1304149833b067220ac20084b506522b8c68283791a0d09b6420826d106612d426087ad05260ce442f8ae306e703bc1b9426d8fa20a4c013801f097e12cc2548ae30f5a217c0a3886901de09b2205caa915cd098e2a085330b72173c274802d0355008e218840b15ce102400b833d0672008c203829304c602e420988988863102c2a085330ba1098e2a085330ba21a5c280843109d2144c1318daa8863150429985d1067a0ce475483f904c62cf2205c85315ce2dbc35b881288130944203c3dd109508e611c833b067236346cd837d1b5110160778cfa87ef0c4c82443f18716322a1f5caf701de1b9a1eec6b9006b204c159832d1025003601a800c87b7143c39c89da878b0c64159866f16ce40221dbc30719ed0ec60028f248757196425d8a2a874b045422d437583161cd421d416180fa05821b9c3431a090da63268d0e86cf2f2408d819286cb19346ab43618b52022a1a8c4f120a90d36127831911350d2e1bf8c54869337646e881db18cd0c46188904e868f16a431c4329907e03bc3d242b785e20adc828432786322ac2149c18109d606aa13dc6af1069098e13188410b821fc2131c5bd0b7e1f92128c51d083220ac005c00b04f60ddc80882628017002c4094235811a1dac36f80bc8017002c19d8339046a0a4c128829d06f635fc192c3211add0a766be83211ad90a4e14e829284a30ddc13d801f1eba005c7c6800b0a7614cc19d83390b561a1433f841d08b21204128429d87260dec19d8d9e85270cec19c8d91070e362a11ac00b046a0cec1bd838d1b3508d619d8339001636341c08d8a82ef20341a1881480170a7429980170526071c00f827b06ee022c29d8325057216ac6b981c5000a0c9c19480d1046a10540158177001607646c1400b999a002c6fe432986ee005c00f827b01160a4c6b98533038e14ec15c832706f2001419d83390af6390c79281d91bf50c9e29980170a76001400f833917ae38ec79281d91bf10c9619c8d8f053a0df46d8429d86763672149c33b1b3a0ce4149829d1c560df4708429d85260ce4193832506ee14cc29d85ab04f60ce40688235082a08746678e11053a38b2193c3770a6614ec149827b064e034411a8bce864f0ce4192ce2306f23842149c3770a7614cc1498325046a0c9a192c3391b620df46c7429386720a4c1928db085270a4c1bb85330daa0c9e00b801f04f60ddc0458339064e0de415a8328864f353c0f282b51c850a4e13d82930c6a034410e83268653377c0f28e3a864f0c9c6f48ccb04161fa2193c7e90412081c669429d87c21f92149c339064a09ec1bb853b0a6616ac1498de105390c961be81e91bbd0a766f38e8d1d1e082430287f085270a4c72c837d1d050a4e1c183791cc50a166328389073e0e54727428186f60e1c647425184a2219c245885c84f709ec140838906f60ce4626428387263272140c27b0502))))) (q (q (q (ReplayFast.packedGroup 6 0xd8c0438073050e15146c481e51ab1000e6bd81b519ce34446e285c306ee0f041de882918ba36dc00181591f4d170e0da83fd0b861714290c04312321c8c06c8069035e022c15a852102e917161fe80da8b8735ec6b481d11ab2036c06c83c100c516766e1869d1b8d06d60da806500de31746b481db1af506d60da8d590b3a36dc6bd8b470a8a35a434485bb83b236222dbc1651b1116d634e8dc28b3b35ec0da8d590b3a31745a385450b67076c6b4459d890e013c1e0808b08ca3ef415c86590d1d06d66bd81b51b5e079c2ce41b58b4a06d46b445af888e37120dacd7b036a0f042d741b58b6636dc6bd8589036a15840f38c5d0e8a032c48c85ab1b4a33241b48381040e24e22d9cd7b0e4616be0f38c5c8a9315246c445a583a235ea2d1c1e91b7916760678c5c8b370e542a4c6891b6d000600085488b1719ac12b82988b0b003c1b7453b8342067c264853a8aff01047ba457d8e060fd2006c00d1a9d15ee2f48ee2886b12ec77182b50cde17942f484e30d1d0cfe15784348623229c19f4025804a0982178c2f10621067601c819c85030e24140422d871e08b22a2c0051f6d150e0028f548a570ad42ce45278946149a135c4e704d50d361e48f7884bf0abc1a6403784be00da282c0710ded12ce0028f8888cb158c5ab4463875e3dfa21ac315096508865ff822084630acc118442584ae1912205c3130a09002e796800b120506ce2128454824f06cc0d7812686d302cc546434985f6118a15ec465159e33941148cda857706bc0d6843303a2079c635427f8c5208ea13bc2b516a90826076815e824f2ebc15a8296804b140426080250d4e049a012c015004a06b426084b5022e0822093c58b002a00940d981ad096a1a1c093420b84fe1a1c13b42098d0219e413e41b18afe331c1058cbb041232f20b6c6810fed0456186840b035e06b415d82bd065a05b40d882f105ea404408a86851ded04560d781ad1dee007400a808b022a06b434485a907820d242c2857b08b2168c2d941b182da0aec0d881b305be06b458d8209164105b674a82bd086a0da208ac015004a05b408a4435835e005400e81ad2022022c2d48ef686d31fbc13086b50fd90af615d832d0d3a06bc0d685b505790d26680820919fd0af615e834886cb031c11b436198e207546f542bb835a06bc77b85430a6a005400e836506c235dc6ad85750ba2075415d85a9011631221b0c5430a6a06bc00a801d03a207940f38c471aba358c15d83610ba10d960d681af1dee150c29a8015003a35146aa8d4703b6174462285a92022022a15ecd6703aa316a130c2610b5e14f429a81af002a007401281ad0b36022c15e84eb132a046c25a90210b56156215ec59b057a16bc29a8015004a15140d68115086a19741b487970f2a0d943d344358b3614d400a84e7096a3fdc28e84d308260d6422a4369804a005408a85350a8a19741b48535002a00741bb807d01160d6c21a42bd84c20bcc2d785430a6a06bc00a81b1003a06b41968c6f043202cc2e784172042022c344855884c3203c2d785430a6a00540128545035a098427588010a56197408d819705f60d442eb82bd0afa16942e0879501e21faa2d2c7a301e220ea2becd5504be370215ecd0d1a1e19342be85c10fd509862d78535002a00942a281150a5619742d282bd0f6e200c077826115521abc40342bd857a03c42d9c0ed0f810af6687864d08920af2295c4b5204214aa21ac1ad189a30c478a8c5b086a200a1b4c015004a046c29a85450cba1e7c3fe882d01e20da22d2c5af0b49167e2cf85b28b6b1a142ac45b3903e1aac41045598ab22c746b081d51aa516be2d785b30576203a2d9d0530a7a14d40d781ad0b6602242d584308b67414c29e8535035e06b457e85ab0832410a2d7d0530a5711242cf42bd8d5e2182130c5a5004a005408a82610f721abc22487c284c3200432685350a8a10b432e818b0dde1cc482f86eb1d32005400e844904c2205c3e488210d5612ac3398b4b103e349c0a9852b01162eca130c1af1a2e06b468a818b0dda1c2417482a504c20af40e883228b4b1e6435784490f5d168e07780f10f6d167e42a86b3109d167609d873e8b3712f4102458b802a00940d981ad04f209dc32c81168af716fc40245758aea15ea2c2c5bf0f5515fe1058d55040e35da105c20d0416351a2bec7ff0c9a20ea1b2c1b706c915ee0d781ad0af335246ae81d11ad515d60d781ad17ca356a2b8c571188634ec0ab8cfc8ae315c461b81511a3915c60a6814b1905155e1408c8882bf057c45b43ab87563b6442d45518032003c2a845558a0614922a9c31b018e067a2a8c50309a2030c0d0400b817e002a2a6c5030f1e002c0d1437581e60dd22a5c67302762b722a4c5770aa20df42cf409d841602722a3c08f008a002a2a0c1a50a770b040cc447d8a6e0abc12785390a5a11f2299c07106dd14ae25e85a90d1514a63378ee48a4f13fc7c3452589d2104c28d4521825a04dc051410b89f2042c287400b80163a720fec00b03f9145e0058a588a2b002c53844e380161942270c00b165913460058a7e8967002c32944a9801617ba24fc00b0f51126e00588be8917002c3b84483801640f223ec00b143111ae00585ea81f7002c07d445b8016171207fc00b01fd114e00590388813002c43f42238016088a203c00b1e15) (q (ReplayFast.packedGroup 6 0xce7c5866f1552049a012c5010a3a146c2758024805f00bc40e40318cf209e2017c6b90d5a2082011c1af035a10cc15d8360801318dc2d88638800f0a4414682de8007016c04686be800335ec0038dbd00063664000839718ba0df46d2806b072636dc1bb8030800300240008c5c8013001c0318dbc8003001c6de80330002370c0178d69000e36f45a38b49008230546bd8215042207cc0b78d888003001c6de80031b3235ec0fa81dd03d207cc30b8c5d1ad235646c4800119921f841b985af19cd00061978dc70012001c6de80031b322d1c5a48213039e37142b980011b4a0ebc1d980231b5d000600080d11b5d00060038dbd0ae6000c0008d988013001c6de800900c63172004c0071b7a00cc004802f1ad201a40038dbd000601046bd81f3013a36246db832f1f1a05540438459010612044f2403183d202740208d5880130024017c0071b7a07746bd402380a236da003c0071ad2013c0118c5d07f6369401880071ad2000c6cc802f1f6a0cbc6888dc713ba2232017cd89000e00bc6b44031804631740018d9906ee00c46db837b1eda3692018c0071ad21a246c4802f83b235ea011c0031b32008c6c4859b004636240038d6900ae000c6cc8031006e03d46888159005d00de2a4802382ce001e011800718ba000c6cc803b1a2200e46bd803719ce014c02a87170da201fc0f883950a91015602a8d7a806f00dc011800718ba000c6cc803b1a2200e47d58da506fe016403f86cf1d8201560038c5d00c207c46c44037800e31745a38daf006e36240f58d5900aa01bc2a1804701b9015600380da806f001c62e82871a7201540018d990722008c01d8d11007200be03f86cf1d8222340ef4023800e317401d8d1102ae052c6c482871a71001e01d8d110b122d1c2598d59004633240038ce701b2000c6cc8039078e13646e183e1041a35ec3f3802f0db236943b084630e163712017c20d000636641f080390fc21f9c1bd86d91b6e1bf434180371b8d001e0118cc9000636645a384b31ab2156c0348589007634442238d7b1b8a001c6d783c71f5613646d28dc307c20dcc385837b0ec236dc76b8683033a371a003c20700063664308800701c5008e06880cb19ce00f40348daf004600bc071c77d1b4900be69c805b000636645a384b31ab2156c034803b1a220d7c1bc80e31b6e0f240b2802e81c7021c0944023968e12cc6ac8287004500ee0d78003168e2d2401d845f036a074462e834d00d200fc7c98db71dc20c5404380e302c624c41468029044606940ff84d30992135416f8097031e06e413989ce83a307440dac03b036a31740f083c3075a075c6db41e18b1207846db86831b8e13642da41e1836a317401d845f0ef2075e043828703ad06d601d845f069a0f1c7c98db70e1e021a01dc1b50076078462e83c702a907860018d99050e34e403087131d9e1a243428db71b8e0e540a9842f093901860018d990d121a146db89371b8d00ee0018d99036a3ed46ac803b050e34e40e88c5d069a05546db8377076a369403083630e363b0477e81df8d0a371a0e8c1b51f6a35646d780031b320e4401d82871a721a243428db70a1a371c0a984a0836b362401781b518b900be5a384b31ab2008e6c481e51af5000e5a38003009a077c62e81e71b4a00bc6de85611e660f0448c8db708a2371c0e88d690b1212cc331815500d23ba46ac8daf1b12022c38780230a96096c1c08087132d07466bd8003005e36f40e88d591f6a16ea017c02f006735640f48d7a805f000c01782751b8d00be017837703ce36942bb81df18ba0efc6db80331a721c9c3908757077636bc30f8cec806715bc0ef8c5d000601345a38b4901c6019c0b180331ad207140e38fc7080e099414882de8067000c0f080331b11079e0ef8c5d0e8a0ea40178dbc83bf000c0318dbd01eb03d46ac8fb503af36240dac1f11af5059e0ef8d6881eb079c6bd406383ea35ea027c5a51ab100be001802f1b1200cc6ac81ef03ae31740aa8d68806715bc807402f800601340fb81ed03c231746ac8d690afe15bc7de810d038d000e0018d7a801304446b44003800636f40318d59009e00bc0048ce700ca00cc1df809d83e616da019c09d005e018c6ac800301ea0eec6d78dbd0c4636946db83870aee00cc69c897b0e421d5c6768dc7065e059a019cdbd0066059e0f98d8880670a1c01940f5800600bc0318d590ade013c7de8ed901ea059c76f81c681eb018c6ac8fbd085a02746d280031b7a36dc1c3800919ce00bc032856f009e110c6e3854f0d223e340e3808b1a7209640a4873a813b00bc0018dbd07461654019402f805e3172031c0030b4500260018dbd001207a46ac40098ade013c05d80031b7a2d1c0178c5d013a01a400483b11b4a163c02f8dc50c1608ac03183771ee6299438e8cc90eca085c2f18dc280c73b6403180d902d210541348980813b000c6de803383ba35a2017c00303ea36f2001cd7b000636943a28c5d0ee616ca001cd7b036a339c68880031b5e3ee41dc8cc9006600bc48c8ed918ba079c6ac402f9f72332404683b90ac20f641f48dc3013a1b4c3b186d50bc63712001c1b519ce017c6bd85611a220ff4001802f077a010c1ad85211ad207446ac846501ea19642ce43bd836a1712017c35f168e0ddc1e083bd18ba36dc01781db02b235a403f86cd1df2) (ReplayFast.packedGroup 6 0x8fc00440bb801208fc05d80c58d720eb2060c0c1018a00720bbc00502ed021e1578086817700241878ec500120c3c20580bb0d5a1ad415589ad11d203b41598eb112b60b9c0c48a150c8e2e4a05dc0090d5a02ec20588e081771ab42058911044e102c5bf830d0dd63a6427c822708160c3c33982b320120b0c162829705320734090819b017608f42f3826912a226941738a00861b276c4a2892885eb100c487412381b2036c01e80b88013048c20586ad0012260a15dc40311bd002600486ad0246102c44e8b7f05ea236c15d814312150aee18382ba85eb252417a8e9507fa267a15dc4f9061a19cc15990091d2a0b0c1bb899e84bb3b141668e9506910026091840b00121ab45bf85d50d6a256c2e082411aed0026091840b0d5a229412e812308161ab415d80091d2a102c4a88405028624141fc88f7116a0ffc17383db122613d41a3440585ea2e6c47b83fd978209045d542bb966a102c488425d82461ab415d830707fa13e4205830d0ce60acc8048ec505860a64090817f02161be4376894511aa12bc12e43fd860e13e4205830d16fe19cc15990091d2a3b14161892911860dde14c80ed024233e2085c3ff02150d2617a80af06922f0c3624009883600221a3c4a5061a19cc15990090d260ddc1618ee1052d097633982b3089500262d4834704ba00221fcc87d093224121f8c5cb14710ed647789451165025e203809682fb004c0be43378c3a0ed2138c271066d047e1d1811e813b0c5404e408785ee021a1f4c9b307fe26ba1efc9451259048e35c8f8b0759000e091800287b303bc4c5434788360d1a1eac02501b1043e17c810f03250b7e2ef89be82ef07e40bb41cb84ae008a0c6ced91182086a0bbc1cb031a05dc16f418d84ae07340c643c98aba2d4a1e1c043007e11521dfc47f1f6211ea0aec1511861056e0ae8c311896056c62943bd8a5a3bca1ddc5310a7216aa1dcc51f076a3a1c3058e8a876b181430b8e88801318dc00485fa843f087c2b48218814b072c0a2873e812f0074052809687631ab44db43ad8d5a27021d4c39f0726322a085c49902150e8e35c86ad0d6a274a01dc6370c6a168401d422186aa15ac1104377884211ec03a8f2686e73ef410e434b86e60ddc1be834a86ef367c1cb8c4e86e7362c6c8838b18990d8e76c856115f90d8610f821d0096101a04ac09507ad0d7e2658f9e867f0f54014426f8d1609bc3494337800a2aca19ad061045a0fc47254333880e025a0dec1bd04390cc60888fd51d650cbe2138644816b04e419740a5814a02d2197c12f00390bbe35686b511590aee20588a48523006c007811a816b02d400e40538cce014a073c64101ce10aa146c2af1f41017625b805c813302644e586ab1399095617d8bba81331abc35b8a1a80070264001423381da03bc4d3421381de33e20ebcfc51de21e0a0dcc2f9035d06b61a784b9035906d6260902c835f13ac7f08197008a059618b8165011e1e3a0c6c03b036905f60418bb68133026412a88568133075c35a8233042605f45878aa91f1613d40d78737031a214458784f509aa134c3378f171dc60c643da85e90bca02620c6c1d7056a0acc3cd88190f9612440dc409984260bbc19a833702fa131c375818d0f0a1d1c396826904e6191c34f8099051a008a04cc5b90c8e02640eb8331066e169c2b5869307f2121c287843707be20f2146c58b14ba2dea139c68d0b4e1094011426980b61a342d384230045099610b81a484c30d3c0d6400b863e002a106c351016213c405b80f70419041608280f9208e020c09c808102e5095635681d684a30bec80b42338d72075a09bc12d026e020a111c2170a7508360cc82c1042e067c2a08131041a015a10bc215017e00720b7c215062e13bc0cf81a5027a1354041816f04210856061906284271ef40eb86cb0d722042108c0291ea5083626a816e83af075c424420785ea0ac20ebcfe903ae20420fac36d06de14b4007835883cf0d6413541d783ae1adc810885083af121c35784ab089221ac0eb87d303ea079a0ebc4490d5e075c3e284eb0d6e21d4281841d0a35075e25a86af0892075a0fac4fb03721b246b241e789821ec20f0c58506ad075e43184870982075c3d841df85c60a9475589da83af0cc419b81d181de072457c41cf8a0613ac28d41b9866e0ccc0928468836b07e4161825504363ab4023801c835f0cd419b86c0835b16a420683d2833b337456a416f810633bc04b416781ee020a0b2c50302c701640d1412987d22ffa093c1ff012d04560258b5881ff0bec0cc40fb818e08ea00ac0150869002e00a800a81eb00542a340e3802a1542051c0150a99027600a847c810f00541194083802a094203fc015014501be00a8b6a80c7005428b4061802a145202dc01509c5016600a84e080af00542684055802a0cfa029c0150951014600a849e809f005424d403b802a120a01cc01508d500ce00a80fa805f005422d4029802a03fa012c01508a5008e00a8404803b00a400ac01516fe045200ac02f035e06b400e8431007200ec01287990066167c2d480151012008c03e81d903ca317a012c01d005e06bc0d68431009e414c29e85350b561064012404fa0a6167a01dc1af035a0c842bc40398aea007601782af04c1005629e8535002a00742d59053011500be0178033863200ca01bc2f90fad))) (q (ReplayFast.packedGroup 6 0x761fb86b9039a002e005801d1d7e031200ec00b0312066c80880c500170354089801d0016016c0d684150162176406c8065019106b62d48415016206b41a784b90cea0f2c035833f1e55016e00e80d50016105427880b10226117c2858ee3161e19bc2bd805b09aa2a2426283f30b0200bc818868b0c7e003c01a8ee9053d007606a8415016202dc3eb835105860b0416280f705660072191c66d0d490ace15a8ee30cde2a8206ac0d51fea1ae402740d58d72117c06a8089056605bc2d48323089e1c0c2ac40d59fea13dc22f83e91366102c4d7850f0e921cbc06a82ad1372262420f864d1745044e35c8113064e0732027c04f11210c9e82286b902260eb202dcee3161e19bc2bd85e51512016c291802e80cb02c420a832700ca0372206c57f04390b7e16f89c087630ec44dd440b935e123c4dd43ab85be25820dec13502e504ae02b85ac818701444818f2f018602fc2e5812b00ae00940de422187560882087c449021d0da620a8368861f121c18741bf803e06fa156c8a705590ac617982b0809f052402744058212257a0c4c149031103d607a817a864716a419141378112101206ac2b5026d00766f2801d01a9101e084818b12c510162d484c3056a30ea1fac4150bda1ed433383c482171d24376810a853f0c6414f410b821626ca130c4bb0112098215dc3d714e50ace15c82b2855b0ab415d43df809240aa142c4a51dbd0a0e03f83f483ef381463a81f71c390a0602783de840331b4100828505020a0a1e5c34f081e0f2a201c3851ced0ffe341827c87fb3084438415d829a0572052c9ff01de237a00bc31b030607e44f582f7014a005a1fccaad07f218143058e8c87f33a4430b8e8e80c301840c9411f9d2a0c4c35c86ad023e27021efc6b90d6a225a1edc085003903d607a8178878b18d431b85a1005d0ed635c88fa86271ad435c89be85e33084348416f8b520c4a082c4b1020904264ae8109056e1ab44c1411f8a16043e7c5816e82131ae44b0400b882a002a004cfe900121ae44c4400985e21bec17886b9056e224415b850b021e047c0848008876312244dc43a98912123c4d842f18d720bc41d6400b81620d44005803f01b9095617e8202812f0944490825501ee133404b43698166173421483688213105402885a70b9218e2074c4b101d1018e75190470152027c03140e981d204240748135010a05ca1bbc66b08450d2620a80b30b9a15f41b443479e220c0e022803f01a509b6181826c823f2aa408f420383061a5c18f874b0fee240c1018f2e864f105405880d88647106c5a2431388361d7217ac1c316e641347f28630826304c46e985991a523f8c55b4163862e058a147c30f05e9080e101828e861f0c3c1d48230861f0e341cc839b191d054e6858cfb02a630c2186cca918120e1c64c42f5991a329a176c04d06b1078e6598e8d03c637f2165c011106d03a683280f9042d018e02b84cb0992068c0d082cb0186085c03180e88447105418b8215033e088c06c42e79e2634a40694223827a01fa098ce0b1fca374a04bc0af042e088c0988096826f12ec82e8107026e05d215fc4b106bd0076040801c8577093c59c42b38112130c66b42ab8b4e00e212dcfe904b50a5e2818ff684e3139c22b42638b4e172c31c425f8c9a0dd207ec2f9142e03f4041819884b7228422488910d5e229211fc23f0c1e2e2a11fcd790c4236ea118ce5b1d060e54654420198da0a142ab40f390f6224c079888a82bf224435b88a2809f013c100815e841f169c011420183123fd4004c04f0012057e35c89b28013002455481888013062418982ab0012013c0c4820f0402057c35a88d882bf08c4248890702bd08c635a899c841f0c4c46b89090d6a13e44fc82ab13323b8c1e280ed0bda048467c830712e9043e7978215120604f4041810f042d062635c804f0311057e07682a702bd013e35c804e81370a941708322809f083c55486b5009e083c04d8ff5137d026e107804f0136073635a89be81372dfc00481cd092213dc04d82310dda1d2417a850e84631ad41da409b839a08c415b809a84233b8c1938a6104bd026e201812509220aec108894f13460bb43788cf70e020afc04d42318d6a0adc24884f70462143c3a486ed07b62514493421188060aec4ed89a2809f083c554804e82170f7c466404f8012083c027850b02dd013e004820f009e3fd44dd90450cde3b8c2f285e911f604944b08989060e1fe408586f9135e1cbc2d4823d1372016c25c868a809f083c004850b009e05be12783190cde3b8c52482af0f6a17942f48269098a0272027c2010cde1ed44dd88cd11f626241db8960805308540b780bf009e084401482c30152020c02c9024841f3fa41d6409b8136170437a820f01da096c0af423d8c9a2e7a119c5e9004508c635a88de844f08cc46480f111c50806118866f1dc60f142c787b514b9021e34b808681ff02bc17d8ad101fe064c10a84cf01fa101c51941cd8d6a281205dc317034a02ec0cf41bf818e098c2a980bb899208540b7813d01061d3c069803f0329029651e8038813b1a4c14c82970b422972004c6b9001202ec7f4823f07610156339831503020be4157809d049e19a414680a50402008c09f8055160a06fc00e827903fe09c20c4cfe9076102ee05d850704c6002205dc1890176066e35688a48313) (q (ReplayFast.packedGroup 6 0x344a07dcec903f200941ea8629046e034c20d840c80cb3fec00f80c704b60c2c2a981bf068e016448186af058a2e3c15040598636031c0d284c909a60ca42a98ffb061a095400f81bf055e088c143834704b603ec1b2847903f207fc173812300ca016420d827f0c56080406881b08403068c069804904f608020a9c3cd02a6068a19dc20103450cde1a181a383463fa44d74335877e1a4a199c61b0c2635d211cc5c70bca18d20d1c2390892068a11cc6af13c5057668f86a11a41052e0a5825a82af08e40ae81568627135428c430b85520a9c1774309806a3c7217ecfbd17b50ba61ac8d5106ad0b8e1dc83370c3e186471842e1833e06dc0ca40f5883203d216fc0b5023d0a7e16f82ef05c60a7a16fc2e105d20aca15cc19b046d01960328312852f0a5c16f82b905fa326a135c1b1129d079e30686250c32187c6bc8d770f0e35d207ac4bf0616022407a80da83830704789804101b9030e13581e68017030c00588c684d709ac0268dcc81e3268c07680f0860b38e471f837f19050c06180829306120a3a180c30506020a02183c2a3060d0c363558aa9026d0c2e044841901b90bf616f838319610b7e14b82b907320e0464e42b9873a0e6c2014297861a30241cf83891cdd09666dd8c5907f6368a0e6c413039908b61d98f9482b316f44d940078fea001c242415384b20cd4116833a829f25041da414b82a6053c0a581591a65053e629814f187904767698fb10036003c0bc81730572047212cc33504b20e441bc8c9c84b3323c1c28e4e842f0eac16f8968840b1334371420389d2149454484d52065062e040808501a2033c19983da81e3268c07888e482cf3a0430b8e7e81c7038c28184eb02ce040c10b854082db2ffc1b941618d6e3fec4b0412189821a52032c8bd01da05b40ca806511de058409084e7205a256c18584fd1fe6255c0928cf8824322f40ca816d00ca23bc0b080ed04b2052408c89531a16062c24684970dd6255c49e8e99089219cc4ad8b4b02423d6c0a9835f075e41020b0c487095612d41ec895680cb22f40b09021090e12ac25a88ed00ca23aa0b0d03f117a09640a48119129603b420b818b0dd61bbc74c86e90892080c68584ab02c224fc22e893a8407105c24b893882c30a9c0b0416d832a05b42439021052e254c24b8205127905b645e82fd0796080c0b68fe912590f66032895282db12d407682a51a0605b43438d0f0c9a1abc4aa43cb85fa09640a48119096a065217ec8bd01da09640a48d0b02320a5c101c2591fd20b0c17e8203016d03d606580f4878306dc0cf43b7876e24742e08978876f16fc2de891682af08e461e815719f50ed65658a2f02962bca141cd8718ae055c686402f805e0a0a1d8c5610ace18e219bc337077218443118e92875b0f04021835a83e32ca40f981d903ca07c46c88d5f1a9612cc6264009801229b212dc00904b50ea6004891a874700244794375801227c21b3c009141d0d7600489c4869f002450143498012272219fc00911e90c9e00488fc8633002444a431380122492187c00913350c1e004888e85ff00244d442ef8012263a162c00913550b0e00489328567002446942a18012239a14fc00911950a660048976852700244b2428f80122742140c009130d09ce007801b06cd09a60fc8b871d59099e2ae8f4c84c31aac47f425f8d321a6c011405380a6081e18e8fd680a7014c82c419b85823b1a084c11f002b1adc1038255040e067c004820711ba084c00a820703360024501841f0c9a0424243837484ab0024504423180122372109c2070169083e1228d6a840f11241034209a0a62812103c6b720a637ca0e6c4e9052502de0048872816b002454140a7820e1ddc82e84a713ce0f7c05b81730d8e029c05a41cb851e0c3c0e582310722398a0e5c39d190906b60048933036e263a0d1c00913bd04be07b812f02e5067e00489a0833700244fe4195801225320c4c6b70d5e24520bfc5bf0b7a24aa0b7c00912fd04de0048a0a823f00244de411b8582068a089c0c31199042e072811a82133b8c2f2857b056a19bc18c90450a5202742d381ca818b3c4c7f5819480133fa406286b900123e2c4dd40099fd20022079c2c315390026004831281b3070416582e680133fa400440d5805e18d431c85e5041d030e079800b07b1013e1b78fdf00e2067a004c0090189002e07680f1119d0026004800b01861ae408f804f07ea2334448849101aa26240928cf704120bfc15083231dc619bc2f2826881ab049427b80d50212262c183821281ab276c1db86ef12c61cc411e40c38d72002c004811f01860d2417e88fb0692080a061c009009d019620f825e80131ae4004800b08be019413083b1026d01961fa82b5002a3b8c587866f0af60ea42f284d304e6191c46689b9083e0dd410889888013411400a86b908be019406a80090016030a06ac41b0b520224261816f08c20f4c131835d19a9030e27b83a907d2143c3a387491d321bb415a83191dc62c3c337857b0bca134c13980c3024205fc18384071189030e14d858b0532122c16182d304ce086a032c6b9001601942d484c30a5101961d484f707d2042c287405b9f2a0dbc00ec07101a5002600583b50012030c12c82548017002c00e8ebf0625007600e800b00b60624177405b801600747fa8280803b002c00e82070745) (ReplayFast.packedGroup 6 0x58e27582d10592028c0cb414384120eb207fcc7318ea0c1463d40b7802e0c3412a824905ea351c04bc3c1016d013e5cd811e809b0bec5e48251124202bc04b84c901fe0a445cb830d04aa0c5c0a18163002600fc026836101ba18b420d84c5009e0cea1edc34706860c0c6248d75123235b21eac1d903ca373a1e3c3d50c5607fc1ea83c70c560f662c185ab1f9a37541d343d588c60c8c1e9c41b083207fa191cd931b720c146d040f986e214b47ca806b00823f6c0e3808b01f212b4189818a85c718cc1718254857f0f4c19182bf068639421e9ce651d1a0c1473c43d1985e0c1c66843cd9b260c0c6d043ab875636321dac3b51c1d0f2e7488e81060639aa1e2ce151c3e0c0c71643b387660e041a38d8a877f388470b83031c5d0ee67018e05060638221d6c3ad1cb90ec61d88e1a876b31dc1838e18875b39c41838caa875731441838d9a874f11cc10385f4874731341948d8a8413082417c832919210826728837b193d05ee7f489bb04121acc0bd42098892281a0bdc449041205ea1cfc6af1425097e35789fa84131abc503417b84120524502817b137506964e1864d131905ee81f81a5082e075c81084eb132a0cb474a868905223d740bd42098412096a0bdc41d02f6036a00cc2ed088a14b412f80191d990e4e6d98c5704e60e041a38db91b260e9c6d0438b989a0de462a435386f636421a7c4eb01f90cd619a8cb2867f1a241ff4335865239e2153c2a713150c7e1838d4281ab104c1a880b101a90a4e1498e73195a0c1c72f42ff9cce394c1a38c9285fb315c6c983071b410b0e1618cb319220df465b42c3858639941398e6885870dfc1c08e8c857f0c8c734429f867200cc1c54293852639541948c9485270dec1d5428585520e4a12fc52f06a60f5a111c223136505fe0bf89350b7e17044f94241875a31420d6c1ad1179083e6298343189d04fe62a83b518a500be01784ab055e19cc149413b9f8a0ce406e4055873e3844711837b18f100be017813b0ce60afa017c02f00aa0c54088807f8ce60cf202ac02f0fea0abc39f8fb1049e0abc339802f0fea0cf4160820f0e7e11d409f81ff00aa01fc279841506d2072c5808b30805f07fc02a802f082a13cc1578659172501fe1578673050900be01781ff0c720abc339828507da0412017c1ff00aa132426586690ce6168423d8485094a051409f84f3005e01fc12f80dc841f2f6c17e84ed1db1041618f81051b220be46cf410586f20c6c6c54055855e13ac12084eb020a096c02a82a9041e05ba149c4c909960cd2136cd7f1afa0c146c242419d2a047a0efc249052609041614009823e3e2c00481ff208a084400a4009801241140ff40098422031c12d8aa90462084408f8009053e3e2c13681df05fe09141d142ff99ee0d3a136c405067e0bfc122826c836f391471c83051c7d04c60db824102610c8e1be83031cf90c7e6cd8d8d060a36a206ac4e90a36081428e8a891d6e01341ca4051863e0c3412a80510646105429880d4876331e41838e10870f0d1c1818c72870b0e1c1c2830506fa386a170c2c10dc90aae1708d4685031abc1404039878a0aac0bd8637076200e21dac37d18990ae637082c11d9109fe13f81f905710ece627830318990ebe64b82f919490e867308e75060e32ba048c09107410eb66d4837f1b190eae65182f919590ea64dc833713650e861f283d6873f0e7c1b982f118e50e7e63b83811c1d0e761658358873713fc59241e189620782150c00f06b503d607a82a087333e5429980da872f1a0c1fe4395896a12f48184393858a01f41f54391859a2d840cd435f86be40521c7c38d1b3e36c41818d90871b0e341a1837d1b150e366ce83051b1d0e2e02183570713139c32a4313899a0c4a1c3ce131c3a0c0c71543859c220d0c70643839be237bc1818dec83470e840d14381872a068a1bfc39703450df61c981a286f70e440d14379871e068a1a2c34503450dce1cd81a286cb124c0d1434b8716068a1a3c38903450d0e1c381a286530e140d1431b8706068a185c38103450c1e1bf81a2860b0df40d1430386f6068a17cc379034509ce1cf81a282db0e740d140fb849e03ea099c2fb04e503de7e2816c80c30be403040e381ee038a05dc133017505860b0830c84cf189c133417d801e05f2073c47701cd097e2b083ac82ef0c540bb41fd84be07f2178c38d034509261248245075100861658021022d0b9e32b82f0858b125c0d141ff83fe0952159c4b50a2614447e142a19db2318454884430cb60d641e18e9e82f7054c7ea863680cf019c6f181468183030411d415b82f6056c12d427b809609ec181414b969a052a0b9c17302950a5e6d6860f1ae10506009801b011503260a081a28043008400d80c884f702ac37082ca8397072c1e981a281e303c4126800a844710040d14201800a3b647de83e3164907fe35b81bf9fd2047a005c149001506b607680ef1245069620e80b106a2105c06e803f040505061828c8118fe0e1471b4123923e2f6a07dc2af17b501f603e81a2818f0c2c183831880cb0f4414b81a280b30ec41ad40179fd2031c0998016803f0d2c0d140179ff60c3412a825b003e005c02c8065055235ac124819480cb3fec08f401f80b2154c7fd830d04aa031c18d801f037e050409e834704b60c2c03282ef056603b407d82e7035a)))) (q (q (ReplayFast.packedGroup 6 0x6bc0064065948e294c1828a4280c700342678199032e011416886970fae027c0688419083a3b147dd81631ffe010426084b50132096c1488e27024a0dbc5168b09060e2c1a02ac4e50882042a028d029001901060c48261120100ee1e7833a806f045413a86948053163400ececd00d60072012c3b1004a0e1c706400d801a07fa013c3b318a636741838d8e804b0ec41c3838118e9003600380bf001a0094014803701ba02ac059825b004e16a4678899300fa31246238c4d18a207641788060804f00940138007004a037401b80bf0fea111c0a9806505c60fbc7534037804a001c06d40299fd2003400380a9018a02ba012c00d1fd2001c012803b05bd009601b800d017e14e46eb8029008209dc3358257065e001c31b84610d0a050405d829b05820514012839080830ddc01b800d1fd2001c02080a9021100a61bb8029018d010601b8fe9012e01040288348808300a405a403b84c600ea01bc0bf0422018a006cfe9017e001c0ef8093055e00dc02080550fea01fc00680df03ee0194257831b065231ea03fc0070b4233c46eb80da80ab0abc127873f086201fc2d482c1104e0e5c091870f00a901063398277055e093c051873f01b201fc55b82c11fb6010478e84af05cd00de0498fe9017e00dc15781df000e027405180d901362ada06cc91f055e093c2d48fdd00aa0e5c33e82c10679028e48f87f50146054c7b8800f1dc1028e1678fda813b3fa405f81df000e351c06c81ed03d6028c04e8c7b01bf375c2c78636813b02fc0518007013a33c406d40a39fd202fc0ef8d4701b2074c0f58093055e10c4634809d9fd202fc0ef8d4701260abc12780970b5216847c98dd701be1a0c33b809d01460b0407d40a381263fa405f82af03be028a06fc27d1262067206cc0931fd202fc15781df1ad500de01b80939fd202fc0ef80070125031e29f80bf837e411405a40bb8cd62dea057c2b1023d026e7ed8c150a5a14bc04d40a9815e102406e40a38772074c1c140a1983a00260218008813717ec171409383820aaa045c2f91881013620f848d03a1002602480dc800f3fa420e811f083a001c004904502dd0026357841d026d001e357841d082a001c09b819506ea090c2e08d770c523b8a003c009000e411405d4009800e002420d804d019e03442bf8b770571013620a825b08360024088804d003e008e76c8022809b10745bf804d05ee031c160841504b6001c20d8009022218b43158ec9019a087476c83b300fa0186625868918a5013620a800703f2106c0048111031a007c3168ead16b61bcc0508176800f002400380691dc21dec067841d08360444026822f0afe028c02bc0df1a99013620e841b082a00240038dd70a5a01a4770877b019e044415a808506b2028c6bf8d6f005f07cc6cf4007883a00245bf800719e2034c05780c5023d001e20d8415005e3b64003825b004701f46228c5503d23122003c02f16fe107420d84150012008c003822104ee0422017c41b0012044400f40078222060405782fb179224840c980d309961324267827b150e1fec0498311043e001c02b4023883a025a004c0091d2a0024179806101a20e441954009883a00bc01180090a560422004c023005e02fc20e8009033d008e20e806101a2033c05f82df02de0fc415e86290bca17a40cd8a4d004500be03080d1019e02fc20e841b05f6026c2048bc9007e096c0458133005e013426280a8805f00bc49040a994d20fc401487df02de2f4c314862b0a7e066c137867103f90186030825d017e10740b7841d0836036412d80a902c1018620e841b017e0364071825b00fa01840cf8e9501523122030cb7f001308c412d80090602018408f40e3817e10740b740d9883a404408f841d202202fc06280af05f60c440be80d305a60b340fd812b056a0a52062c009016902fe05f80cf01a209fa05fc0270c5a18ac759823b019a066a05dc41d2022084c08f40b783f20cc411b40a9848a047a051c0a9060a35b46ca80a319bd02a66dd8ce31aea028e115816e813703440c940979552018e7f482de80c303b445b86ed0e12026c122828080af13141ad833a80a300a4177835d064e0a3c18c845d0df21cbc11e404f8642014414e830718910136162836506cd00a60148037856e0024156810e805301347fa811f006e00a482280d9009d01461928e04809f0924155404d9fd2002201dc239046600ea01bcb0f16fe132449080088053240c05f87f71e5e039c3a585e50a12060c34b802900a20aea014c04d006e0824026841301621f5c014820d06a2037416085d9007e028a026c061009a140c27580e30f06065c054809f00ae046a026c04d04a2018400b804f00c6025c6bb81950b820c3c14c82a3056a04c204bd04d1a8e1bec04b406184b60314026804f04a2295405b80c5009a085407e84c9061a0954128825b0372059405d80bf019601820dcc287035505966ad8c4900fa0754013841b1a8e291406e40c5837202de06280af02ca02da17ac689003d094600b8249009d05960548164818b0314104c04d016f013c55480b6818b096c28184eb1fc21e0c2a082c1017e028c01f80dd083203140b0c07d1891031680f878309d6140c2a080bf1fc20b04051803f01ba10742ea80c503621e0c27585030a8202fc7f082c1014600fc06e841d203e2e6c4a7824702c1) (q (ReplayFast.packedGroup 6 0xca02ac02d01da01c4068804787a6012a016c07101a20f4c01680a3018e02a40138047009704fc042837f04e6363a023ced31f6204740a540459fd226fa016c3d3005a024429b8177008a03641b64045805a024429b852f01a201c400383d30b56007a019c03305fe0c0c025402d82120204016807101a2001c1e98cf5004e011403f83bb08dd011604083d300e2034467a802700f60f4c03880d1010233d4013802d09be1374066800704b603f4344868302ae011c02280e5022e01540c78643010609e47758078810300b426f84dd00e203441e980af003e11c41b6836f0a72006c07e842a808f01fc06c84df09ba064c2378156805b001401685b9015e00140168007010202ac0238b211636186c714408181fa020400282c705b2061c0c080bd0172086c0c2807b022e027c0e38689058e0b5436e4081800a0b1c16c8187030202f405c821b030a0b740388563037615b4040819100f6027e1e9800500e2034404f801e810304ac1d2400589ca00140574071817a0f4c3a18fc51db20124753852f018e024403880ed087e0204272800585920012040c181058e0b6406e80e080e30f4c05e807101a2020406883d3017a3ee40388c551b620d1c6cf407180e23f1206ec21b0929036e05e83d301c601da062cd311a5e0be469640c180fe02d2053cdb91b560c6c6d0409f829e096a01fc931007e0c5c09e8264812f0b1419b8df90452399a042c085027d023e04b8e131c560e0463d4089806a05ca042cdb107023642040c20f04e60d2c6ce40758d0a05f2025c307196900ce73d82ff07023282017c0f101be00ba00ac0df00ee03c401780850222001c0258f7d002a3b3407d812f014e0ef40418141021603e4161817f0206030460283b6802b037c03b80071d9a0ef400a80ff0065012e06f807701e200bc76c81cb000e0444766852d077a071c0e180470096034c0cd81bd011100ce09a807700ea00dc040800700660444766852d077a071c0e1804701a6066c044c0b7059500ce0888ef6802b005403b8ecd0b22066200ac139013e2d4401b8077013e00cc04482c3000e041c08680ff002a40440ac89be81133bc4038c0ff03e900ce03b803701b603740e58071011e00cc09d40858126020609d81ca80ef00dc01d82b502b605e417684511e1e0d8a01bc0b5006e0ad4017832d000e031410989be806f0ad407a80370abe375434740378112020401780f106de02f404280f51326001c0068b4102420ad419680d1019e16ac2c480c50476093410b84d300ee26cc3f981970b7a00dc1ea8e4882430efc30083c480ef093410b807713660cdc2de8e6a81eb0ad401780cf000e02f406284d509a603d41de8ecb0242049c6eb84311fb62d7c0c5812d17dd049e00380bd062a05ac76485d282430ad42b2812081eb0ad40178085011202f404080f106de03d41c283590ad6048207ac2b5005e0cb406880850112033c00380bd010203c41b780c509aa132426981b106720d6407a819f20ba1e2c00a812707f2085c6dd834302cd06c630d82be835f271c19b89f2801b0f6400641ad874e0032090c1210019067e14f800c82f705ec00640d581aa00320cec395001906661af800c832f0e2400641958736003207ac0f50019019e033800c83270acc006418d9d6e00320c4c899001905f6138800c82ef0c4c006417585d20032061c0c3001905be800800c82cb080c0064163840a0032029c05300190586103800c828b0734006414183ae003209bcf63001904ce0e7800c82634164006412b9ff20032080c1010019048e224800c823f149c006411b8aaa003208ad0430019043e820800c82173af400641099ffe003207fcff3001903f67fb800c81f7407c00640f98f060032078c4ff001903b6288800c81cf128c00640e3896e003206fc4ad00190366255800c818f139c00640c58a02003205fc503001902f6209800c8177104400640b58a3a0032059c51b001902be28c800c8153144c00640a389d60032046c4e9001901ee260800c80ef271c1258247125e258c0cd8ec880bb088c4df402f801a33cc15a8089010a02a40178d7f0146360a017c00d015233cc15a8089005e367403b805d1b4e04ec17c8d8e80ef003420e80cf01a201ec48c807680f700346618ce1011a367402f8d73071e07c41ec8db5045602f436d875b0e162d046d9402f801a02a4679808900f602bc20e80d1016635bc660802f071e0e346c583d904b22d041e683e10c0a27ca017cd6f123200ba059c08907b60d0c18181f112323b640f28d52815f003402e813b015e366c1818d8c815f0c2c1788d8a81530fec00680890a3a003408880f91ded028e1a183031afa264c6c2409f856a05d204ec3050539026e2cc80ff06960dfc7064097812e38441bf8c78812f09cc1be8c7281273c64006407f896a0032032c1b5001900c66dc8cc507c23642002c00d000a0b6c26b803100ca130425a811900fe001c06882190a4a175412d81b1035a2b3203fc00d083a00340328031098212d4039811905a20cac12d807d145203c451d4073897a0032032c00d0062001426b82d7098212ac25a84bd04162d342928fbb04b60dbc0318f6500fa0192031c00505ae1a24341827880630034168806320ae096c827841d001a12ac03f8697013201041a7812515ea001416882d700e60abc018833c80ff) (ReplayFast.packedGroup 6 0x30408286890002005402e801d053900560018d8d1ae2360419081ae8003001c00180d90732004c082867d00021a240068163011a03540c48145144604dc00b8dad1ae23604350806c8027003400180c1002604ea006c003000e03641cc80c1001a0024050819d0666029a006c00701b2000c1cc8015001a189402e801d1ad900360018105001a0a5a00ac003000e03641cc810502c606240a28a23002a0a5a00bc9bf0006001c06c839900f6096c060801713e6007400981050d120a72009c003011a04dc00380d907320304004819d06b6004c0b2401d800e000c1a082f9020a0c943448d7e802f281446f89ff066e013200ac003011a04dc0f34013802600f4065878b000e01ec7ba80548027000c00985610abe050c34e829280271e2c7f480030026045412d40138006054c009810f018204ec05883410046281446f89ff009a26fa009c0c7011a3f12003c0b50007005c063802d07a6004c001805b1fde00bc07880e708423c9c1e18f1c8007004c00b8003017a001c1e980151232010c0b483590052008a00ac01700060f4c00e8015017a001c1e98b41000608fc00ec01d002e004c05e8007078e0ef40b78eca803b000c19980270b72005c00183d3002b01fc0234013802e000c01683d301a60054009801d00fe00cc012401d802e00b405e83d3003a016c2828537012a00da009c0150006004c2b085670045004e00b801300fe05da011c04b00620112009c02d07a602f41ac800f00560bb400b801f02b60ad405e83d305da005c0168359001e00ac00f8013006e05cc0638101028d007e06380ed087e001200ac02d01a602f400383d3001a111c00a8ed91ded0056003801507a6003400f4017800e0f4c011800d002e001c05e83d31682008a00bc02307a602f400b8355000600ec023804f00ae3854344832d08760ea202bc04f000618046bc404f8006186c001860f1b7d011e090861b0c1e0f2a01dc023005a0fec7d580d28047000c01d8023008e0054025c04f006238c2023c02300760f4c05e801706aa000c023804f0096186c65b8e69060e39f2027c0310c1e3a4a025c3d3017a005c1aa802300060ccc1e34047807635d2011c0170096008a01dc3d3017a005c1aa8003000e011c2dc83bd0076012e05e80071e99011e00183d3008e012c1e380150c42026a025c6130005011e00180310006011631086071c6900ee31086071c6a04a470b837f060a31f41b88e208063180430d86131c65005e7f480171bfe000a011c23f0005005e003866f0359000e00b8003017a001c1e9802300860ce41ac802982de1e2a011c04b000600541e980bd002e017c011825a804f001c01440178006001c1e9800d0006005c1e98007005a02f44f98045004e005402383c7009e00c404e803a809f000c1e98007005a02f44f98045002e009c00a8047078e05c4018803b060a35b40ee8d5f0afe07a46a5404785ea013c21d829d07c20f42013c027008e012e003800300530f4c0064027802a000a00bc0bd000e17541e980bd000e000c1de8f3f1d96058418e8045005a09a404382671e9a268c2b38017008e02a4032825b054a09b400f8289019e0b8200bc111016d005601683d30051000e7f48007137e001c00180bd07a600b476c801501ee04a4135401582de37ca001c3d3004e005400e801f019e000c15e82251bad000e00a801d004e0f4c00f8fe9000e26fc03080cf047604c400a801d009600b400383d300060a740b8828902aa283412d80f902ba01fc052400380ae005400e804b004e0f4c18280171b0a05c4001825a802f0c846ba400380c2033c11d83d3029215fc18280bd000e27cc1a28017004e00b40aa828701f20c547648ce31aa6331469a8fe70352000a02bc061019e08ec0348015003a012c01383d3064a35fc0b88ff100ad0186003898080bf00b405e83d300ee036c06f835506ae14c42978013085601e2025c027008d007601683d3003900561e98007017a005403a83bd004e27cc025802d07a6036402d404b805a00c41e9801f0646033c01d830519be35b465f8d950456017c11a85e2807733041f08d8a802b00542c983d3022202f4296802700ee00ec023835505da0d6408f80430111011e1e9838e80770f4c00a8111004e02f42c9852d00760d541c7403b87a6044405e8077023e011c01d82ed02e60a1c0ad4047818e02fc05e83d3019e068401f806700260d640d9401580c2005406782bc802b009c0308225017a14b401683d301a600540c1839d008d005605e80270a5a0f4c00a859700760bb40b9828b02b5005605e8537005a034c04a8007004e0184112801504b614b44f983d300b600dc1aa808f012e27fa01bc0f1018e10840024015817a14b401683d300ee00dc02d836b01a6005407482cb06b2012a030c0bd004e0f4c03080cf008e3b642ac4061800e08ec4c0405584760182013c0710b12009c067823b000e0182013c0710b12161c7f480bd000e0f4c01380ed00ea03f43448055035e069a03cc0ed0152004400783d70056001203ac52d00fe0d52013c071017a161c29683d3004e0d5417680c702b602bc269807480e30f4c00385ab005a0f242b183d3000e02f45a0802d04d5018615e898080ab121c03f86891dda013c6bf829d060e0182022c007008900b61e980d100e200b407880ed00aa33d401340338c1e))) (q (ReplayFast.packedGroup 5 0x3cc01984390e661c9401b834d00a100de064800d02a2119c0d1403381d6014200ac00300f6096c19680d9002a04cc0bd812511f500560088015006302fc0d5401580f6096c196807300fe121c0188125121a22bc0778014806300bc33e8683002201ec12d832d00e6036403f848711a226d44e1829b01e60cdc07788b90dde1cc421e81a5206e0a345a68ee0805f000c00f802b80e6041200ac125121a22bc47c841f11720cdc0e4401382461abc48540118006004c06c8011126202fc01f4011802601ec00f832d00e601fc00a80111f4a00ac19f80f90052044c6bf829d05f23602014cd1d1a320be468d4015802600546b8801f065a01cc03d807f020a34247d2802b067e03e401440158026007c196807300f601fc08280151f4a00ac19f80f90642044c68382f91a0900b64c882eb139900ae039803d1e3d004e039801f002601cc00f83aa80530c840894027987234941948d22804b160c79d401f8006007a011c15f024a010200fc32d00e601fc00480590001007606c807319e9006e00d8d3f063e310a00dc01b06520dec69e401b811630fa00cc24102da0d4a00bcc4d01da3144009837919ea3152008c011036d001e0018007076900560018d711ade0be46b6401387460be41bd8c4e8023004417c83791c81004671e831b1c6d003e7c78636800f001c17c837b18e9001e63983291c1900160078005000e050c0088eed011a307402480128023001c008801506520d1c03f8e84802b004400280071ce20dcc03f83348023001464f800719560c2c19a800f02860044024807f18390046008808d000e004e54480b2802300140038143001e327c655830b066a01fc776400f800e00140078c9f19560c6c65b400f801e05b41948e7c801f3a1c1a58e70800f001462b80071b420d2c6dc4007800e001417e4007800e1584799807f00f61a241aa828301763fa40af40079b66315c1a38da1000b00140038c5706fe36e2003ccf501e2001c00780af011a0e4a007c0d919e9001e67a80d90169001600280070222003c70081db1c61003e6c98011000a005c59e8cf51da6003c00a8c1c8023001400b8b3d1b2607d4078801302ea00440078ecd07ba14b41aa844d0185005e60b8be10ac201ba00ac19507c6024a002c005000f324400380d9002900166c9807d0009004e00c8ef0800b09cc2cc800500261de40f1401384e605b40028e85167a03c410081ef1bd100160b68b3d0026001400a80e71f7a07bc6a7401580fe0dbc1b6852d0541004e12d80e303c1001605480ed07c6007c002846d06de0db400d8bf2801b0e841d7837b0652395a000c013001a000c00380d90732) (q (ReplayFast.packedGroup 4 0x324149800d000e005c2d38369038a1a7413e8005054e002c012802d0d42009a00bc073065a000200ac011003e00540b1818c802b004c00a80730cfa01ec01e8f750535005606c8073002633d4008801f00f601fc00d80c902a203540118119002e00740108a2f002900861648062803b004c03980d919ea007c3418293065a1a74002855d0022035403d807f0232046c33e818d01ae136c010825300a600e400e40238192006c0a8814d0ae230d417c8c32802b00440568073003e004c06a86830526023403d807f1972139434e83e70009004e00f80730026054c76d807301b2007c00981530ef2401414d4013803e01cc06c822d0209004600a807301b200443bc8013156d00760118098802b0074008401380220364116401180e6000c008801f018a00bc33e8003002201ec12d8015002600cc0188037053601cc00f80d9000e01ec03f857f069a0cfc11382a9005100de03f8125121a013409186af116900c6008803080670364019801500e601fc091839f066e097a003c0c90642001a019c07b04b604940098015002200c403d825b00e601fc486833711620b941424013802a000c03d825b00e6036403f813302f604944868033066e004a019c02f000601ec12d8011003e19f406c817b026601fc092890d00e6107c2cc84870536) (ReplayFast.packedGroup 2 0x602d400080d900e6002400180050d12001c005806b001d001e0028689000e00260008003000a1a2431c807f00e640c400180088017090400c838a800f000c015400180e63fa40004005800601ec12d80d900e6004c67a867d0d06004400f832d00f601fc00a80d5023600d409189cf0612))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23173 : (runProg 6 (evenMask 217) (s23173,get4 s23173 0) p23173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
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
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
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
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h62 h64 h72 h80 h84 h88 h91 h103 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s23173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4438 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),(R (R Z5822 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2042,Z6604,Z2042,Z2042⟩,⟨(R u64 Z2842 64),Z7618,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u72 Z172 72),Z4957,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1359,Z6064,Z1359,Z1359⟩,⟨Z2239,Z6830,Z2239,Z2239⟩,⟨(R u124 Z3088 124),Z7787,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z495,Z5267,Z495,Z495⟩,⟨(R u29 Z1555 29),Z6250,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3531⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5562 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1823,Z6432,Z1823,Z1823⟩,⟨(R u49 Z2591 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,Z5956,Z1146,Z1146⟩,⟨(R u109 Z2110 109),Z6666,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2858 64),(R Z7656 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z5031 u39 39) u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1413,Z6106,Z1413,Z1413⟩,⟨(R Z2268 u60 60),Z6852,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u64 Z3216 64)⟩,⟨⟨Z512,Z5434,Z512,Z512⟩,⟨(R u64 Z1624 64),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2490 49),Z7255,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3649⟩,⟨⟨(R Z772 u80 80),(R (R Z5627 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1842,(R Z6468 u88 88),Z1842,Z1842⟩,⟨(R u124 Z2659 124),(R (R Z7456 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4608,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1202 20),Z5990,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2166,Z6770,Z2166,Z2166⟩,⟨(R u113 Z2933 113),Z7699,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z329 72),Z5096,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1484 93),Z6152,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2287 124),(R (R Z6937 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3323⟩,⟨⟨(R u91 Z555 91),(R (R Z5473 u39 39) u103 103),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1712,(R (R Z6334 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2516 113),Z7357,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3733⟩,⟨⟨(R Z930 u84 84),(R (R Z5731 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1860,Z6506,Z1860,Z1860⟩,⟨(R u62 Z2754 62),(R (R Z7480 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z4162⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4670,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1330,Z6022,Z1330,Z1330⟩,⟨Z2197,(R Z6794 u88 88),Z2197,Z2197⟩,⟨Z3011,Z7746,Z3011,Z3011⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5171 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),Z6202,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3413⟩,⟨⟨(R Z591 u16 16),(R (R Z5534 u39 39) u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1786 u39 39),Z6394,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2551 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3816⟩,⟨⟨(R u20 Z998 20),(R (R Z5764 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1943,Z6552,Z1943,Z1943⟩,⟨Z2809,Z7525,Z2809,Z2809⟩,Z4333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4514,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1108,(R (R Z5828 u39 39) u103 103),Z1108,Z1108⟩,⟨(R Z2056 u8 8),Z6630,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2846,(R Z7636 u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z4971 u39 39) u103 103),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1395 91),Z6074,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2243,Z6839,Z2243,Z2243⟩,⟨(R u124 Z3098 124),Z7804,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z499,Z5279,Z499,Z499⟩,⟨(R u29 Z1568 29),Z6260,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2424 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3615⟩,⟨⟨(R Z692 u16 16),(R (R Z5600 u39 39) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1827,Z6440,Z1827,Z1827⟩,⟨(R u113 Z2605 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4558 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1155,Z5964,Z1155,Z1155⟩,⟨(R u109 Z2122 109),Z6692,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2869,(R Z7663 u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u72 Z284 72),Z5037,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u20 Z1430 20),Z6118,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2273,Z6857,Z2273,Z2273⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z536 u27 27),Z5442,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6310 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2499 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3690⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5638,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1848,(R Z6476 u88 88),Z1848,Z1848⟩,⟨(R u124 Z2671 124),(R (R Z7462 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4631 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1212 20),Z5998,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2176,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2176,Z2176⟩,⟨(R u62 Z2952 62),Z7723,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z352 u103 103),Z5121,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1488 93),Z6170,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3333⟩,⟨⟨Z565,Z5480,Z565,Z565⟩,⟨Z1735,(R (R Z6344 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2521 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3759⟩,⟨⟨(R Z962 u27 27),Z5738,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1864,Z6518,Z1864,Z1864⟩,⟨Z2772,(R Z7489 u88 88),Z2772,Z2772⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1344,Z6034,Z1344,Z1344⟩,⟨Z2211,(R Z6806 u88 88),Z2211,Z2211⟩,⟨(R u124 Z3028 124),Z7754,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z455,Z5189,Z455,Z455⟩,⟨(R u29 Z1506 29),Z6212,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),Z7082,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3434⟩,⟨⟨Z600,Z5541,Z600,Z600⟩,⟨Z1799,Z6408,Z1799,Z1799⟩,⟨(R u113 Z2555 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3824⟩,⟨⟨(R u20 Z1002 20),Z5773,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1962,Z6564,Z1962,Z1962⟩,⟨Z2818,Z7547,Z2818,Z2818⟩,(R (R Z4340 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4523 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,Z5839,Z1128,Z1128⟩,⟨Z2070,Z6644,Z2070,Z2070⟩,⟨Z2850,(R Z7645 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5004 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u91 Z1403 91),Z6082,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2249,Z6843,Z2249,Z2249⟩,⟨(R u124 Z3102 124),Z7823,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z503,(R (R Z5291 u39 39) u103 103),Z503,Z503⟩,⟨(R u93 Z1582 93),Z6272,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2466,(R (R Z7200 u16 16) u80 80),Z2466,Z2466⟩,Z3635⟩,⟨⟨Z715,Z5607,Z715,Z715⟩,⟨Z1831,(R Z6452 u88 88),Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z3942 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4568,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1190,(R (R Z5972 u16 16) u80 80),Z1190,Z1190⟩,⟨Z2151,(R (R Z6749 u16 16) u80 80),Z2151,Z2151⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7673 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z288 72),Z5064,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u91 Z1445 91),Z6126,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u124 Z2278 124),Z6863,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u64 Z3272 64)⟩,⟨⟨Z543,Z5458,Z543,Z543⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6318 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3710⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5710,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1852,(R Z6484 u88 88),Z1852,Z1852⟩,⟨(R u113 Z2708 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4119⟩⟩,⟨⟨⟨Z88,(R (R Z4635 u39 39) u103 103),Z88,Z88⟩,⟨(R u93 Z1286 93),Z6006,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2182,(R (R Z6785 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u124 Z2975 124),Z7736,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z392 72),Z5142,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1492 93),Z6182,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),Z6983,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3359⟩,⟨⟨Z573,(R (R Z5487 u39 39) u103 103),Z573,Z573⟩,⟨Z1753,Z6362,Z1753,Z1753⟩,⟨(R u49 Z2525 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3793⟩,⟨⟨(R u20 Z990 20),Z5746,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1869,Z6536,Z1869,Z1869⟩,⟨(R Z2782 u126 126),Z7498,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4696,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1350,Z6046,Z1350,Z1350⟩,⟨Z2220,(R Z6818 u88 88),Z2220,Z2220⟩,⟨(R u124 (R u91 Z3034 91) 124),Z7771,(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨Z475,(R (R Z5227 u39 39) u103 103),Z475,Z475⟩,⟨(R u93 Z1527 93),Z6228,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2364 109),Z7089,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3455⟩,⟨⟨Z611,Z5550,Z611,Z611⟩,⟨(R Z1814 u103 103),Z6416,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2575,Z2575⟩,Z3847⟩,⟨⟨(R u20 Z1006 20),(R (R Z5791 u39 39) u103 103),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1971,Z6576,Z1971,Z1971⟩,⟨Z2831,(R Z7571 u88 88),Z2831,Z2831⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4531,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1142 u88 88),Z5856,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u72 Z2074 72),Z6658,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u64 Z2854 64),(R Z7652 u88 88),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z247,(R (R Z5013 u39 39) u103 103),Z247,Z247⟩,⟨(R u91 Z1409 91),Z6090,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2260,Z6848,Z2260,Z2260⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z508,(R (R Z5423 u39 39) u103 103),Z508,Z508⟩,⟨(R u93 (R u91 Z1592 91) 93),Z6284,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z7238,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3642⟩,⟨⟨(R Z721 u80 80),Z5619,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1835,(R Z6460 u88 88),Z1835,Z1835⟩,⟨Z2628,(R (R Z7451 u16 16) u80 80),Z2628,Z2628⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4592 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1196 u88 88),(R Z5982 u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2158 u46 46),Z6760,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R Z2892 u88 88) u128 128),Z7689,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z298,Z5091,Z298,Z298⟩,⟨(R u124 Z1455 124),Z6136,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2282 124),Z6887,(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z547,(R (R Z5465 u39 39) u103 103),Z547,Z547⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6326 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3719⟩,⟨⟨Z908,(R (R Z5725 u39 39) u103 103),Z908,Z908⟩,⟨Z1856,Z6496,Z1856,Z1856⟩,⟨Z2734,(R (R Z7474 u16 16) u80 80),Z2734,Z2734⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4648 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,Z6014,Z1307,Z1307⟩,⟨Z2186,(R (R Z6789 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u124 Z2988 124),Z7741,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z5161,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u93 Z1496 93),Z6192,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3378⟩,⟨⟨Z580,Z5502,Z580,Z580⟩,⟨Z1761,Z6378,Z1761,Z1761⟩,⟨(R u49 Z2531 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3810⟩,⟨⟨(R u20 Z994 20),Z5757,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1924,Z6544,Z1924,Z1924⟩,⟨(R Z2786 u126 126),(R Z7509 u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z4316⟩⟩,⟨⟨⟨Z139,Z4906,Z139,Z139⟩,⟨Z1355,(R Z6056 u88 88),Z1355,Z1355⟩,⟨Z2233,(R Z6822 u88 88),Z2233,Z2233⟩,⟨(R u124 Z3081 124),Z7777,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z488,Z5259,Z488,Z488⟩,⟨(R u93 Z1532 93),Z6242,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),Z7154,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3462⟩,⟨⟨(R Z616 u80 80),Z5555,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1819,Z6424,Z1819,Z1819⟩,⟨(R u49 Z2579 49),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3854⟩,⟨⟨(R u93 Z1070 93),Z5803,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,Z6588,Z1975,Z1975⟩,⟨(R Z2838 u103 103),Z7590,(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R (R Z4390 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4442,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1091,(R (R Z5823 u39 39) u103 103),Z1091,Z1091⟩,⟨Z2044,Z6608,Z2044,Z2044⟩,⟨Z2843,(R Z7633 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z174 72),Z4960,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u91 Z1388 91),Z6066,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2240,Z6831,Z2240,Z2240⟩,⟨(R u124 Z3092 124),Z7797,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z496,(R (R Z5269 u39 39) u103 103),Z496,Z496⟩,⟨(R u29 Z1556 29),Z6252,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3566⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5565 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1824,Z6434,Z1824,Z1824⟩,⟨(R u113 Z2602 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4552,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1147 u88 88),Z5958,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2115 109),Z6668,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2859,(R Z7660 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z5032 u39 39) u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u20 Z1424 20),Z6108,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2269,Z6853,Z2269,Z2269⟩,(R Z3258 u128 128)⟩,⟨⟨Z513,Z5436,Z513,Z513⟩,⟨(R Z1627 u16 16),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2491 49),Z7261,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3651⟩,⟨⟨(R Z773 u80 80),(R (R Z5628 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1845,(R Z6470 u88 88),Z1845,Z1845⟩,⟨Z2660,(R (R Z7457 u16 16) u80 80),Z2660,Z2660⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1203,Z5992,Z1203,Z1203⟩,⟨Z2170,Z6771,Z2170,Z2170⟩,⟨(R u113 Z2939 113),Z7705,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u72 Z331 72),Z5101,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1485 93),Z6154,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2288 124),(R (R Z6939 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3324⟩,⟨⟨(R u91 Z557 91),Z5474,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1723,(R (R Z6336 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u113 Z2517 113),Z7362,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3735⟩,⟨⟨(R Z931 u84 84),Z5732,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1861,Z6510,Z1861,Z1861⟩,⟨Z2757,(R (R Z7481 u16 16) u80 80),Z2757,Z2757⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4671,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1335,Z6024,Z1335,Z1335⟩,⟨Z2198,Z6795,Z2198,Z2198⟩,⟨(R Z3020 u60 60),Z7748,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z5172,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1503 29),Z6206,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3417⟩,⟨⟨Z593,Z5535,Z593,Z593⟩,⟨(R Z1787 u39 39),(R Z6402 u88 88),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2552 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3818⟩,⟨⟨(R u20 Z999 20),(R (R Z5767 u39 39) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1951,Z6556,Z1951,Z1951⟩,⟨(R Z2810 u39 39),Z7532,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4516,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1111,(R (R Z5831 u39 39) u103 103),Z1111,Z1111⟩,⟨Z2067,Z6632,Z2067,Z2067⟩,⟨Z2847,(R Z7637 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R Z191 u84 84),Z4980,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u91 Z1396 91),Z6076,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2244,Z6840,Z2244,Z2244⟩,⟨(R (R u124 Z3099 124) u128 128),Z7808,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z500,Z5284,Z500,Z500⟩,⟨(R u29 Z1569 29),Z6264,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2435,(R (R Z7195 u16 16) u80 80),Z2435,Z2435⟩,Z3620⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5601,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1828,Z6442,Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3878⟩⟩,⟨⟨⟨Z35,(R (R Z4560 u39 39) u103 103),Z35,Z35⟩,⟨Z1158,Z5966,Z1158,Z1158⟩,⟨Z2133,Z6696,Z2133,Z2133⟩,⟨Z2872,(R Z7667 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u72 Z285 72),Z5041,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1440 91),Z6120,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u124 Z2274 124),Z6858,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z539,Z5455,Z539,Z539⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z6312 u16 16) u80 80),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2505 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3691⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5646,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1849,(R Z6478 u88 88),Z1849,Z1849⟩,⟨(R Z2677 u84 84),(R (R Z7463 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z4106⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4632 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1214 20),Z6000,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2177,(R (R Z6782 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u62 Z2963 62),Z7733,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u72 Z380 72),Z5122,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1489 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z6952,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3337⟩,⟨⟨Z567,(R (R Z5481 u39 39) u103 103),Z567,Z567⟩,⟨Z1736,Z6350,Z1736,Z1736⟩,⟨Z2522,(R (R Z7401 u16 16) u80 80),Z2522,Z2522⟩,Z3765⟩,⟨⟨(R u91 Z979 91),Z5739,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1865,Z6524,Z1865,Z1865⟩,⟨Z2773,Z7490,Z2773,Z2773⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4691,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1347,Z6036,Z1347,Z1347⟩,⟨Z2212,Z6807,Z2212,Z2212⟩,⟨(R u124 (R u91 Z3029 91) 124),Z7759,(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z459,Z5215,Z459,Z459⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6216,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2359 109),Z7084,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3451⟩,⟨⟨Z601,Z5542,Z601,Z601⟩,⟨Z1811,Z6410,Z1811,Z1811⟩,⟨(R u113 Z2556 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3825⟩,⟨⟨(R u20 Z1003 20),Z5774,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1963,Z6570,Z1963,Z1963⟩,⟨Z2820,(R Z7567 u88 88),Z2820,Z2820⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4524 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1138,Z5842,Z1138,Z1138⟩,⟨(R u72 Z2071 72),Z6648,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u64 Z2851 64),(R Z7646 u88 88),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u65 Z232 65),Z5005,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u91 Z1406 91),Z6084,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2251,Z6844,Z2251,Z2251⟩,⟨(R (R u124 Z3103 124) u128 128),Z7833,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z505,Z5297,Z505,Z505⟩,⟨(R u93 Z1583 93),Z6276,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2472,Z7204,Z2472,Z2472⟩,Z3637⟩,⟨⟨(R Z718 u80 80),(R (R Z5609 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1832,(R Z6454 u88 88),Z1832,Z1832⟩,⟨(R u113 Z2616 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3958⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4576,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1192,Z5974,Z1192,Z1192⟩,⟨Z2152,Z6754,Z2152,Z2152⟩,⟨(R Z2889 u88 88),(R Z7674 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u72 Z289 72),Z5069,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u124 (R u91 Z1446 91) 124),Z6130,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨Z2279,Z6864,Z2279,Z2279⟩,(R u64 Z3273 64)⟩,⟨⟨(R u91 Z544 91),Z5459,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6320 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3712⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5717 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1853,(R Z6486 u88 88),Z1853,Z1853⟩,⟨(R u113 Z2714 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4120⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4636 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1287 93),Z6008,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2183,(R (R Z6786 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u124 Z2976 124),Z7737,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5143,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u93 Z1493 93),Z6184,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z7017,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3372⟩,⟨⟨Z574,Z5490,Z574,Z574⟩,⟨Z1755,Z6366,Z1755,Z1755⟩,⟨(R u49 Z2527 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3794⟩,⟨⟨(R u20 Z991 20),Z5749,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1870,Z6538,Z1870,Z1870⟩,⟨Z2783,(R Z7501 u88 88),Z2783,Z2783⟩,Z4251⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4706,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1352,Z6050,Z1352,Z1352⟩,⟨Z2223,(R Z6819 u88 88),Z2223,Z2223⟩,⟨(R u124 (R u91 Z3035 91) 124),Z7773,(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z478,Z5230,Z478,Z478⟩,⟨(R u93 Z1528 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2381 u126 126),Z7092,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3456⟩,⟨⟨(R Z613 u80 80),Z5552,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1815,Z6418,Z1815,Z1815⟩,⟨(R u49 Z2576 49),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3848⟩,⟨⟨(R u20 Z1007 20),(R (R Z5792 u39 39) u103 103),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1972,Z6578,Z1972,Z1972⟩,⟨(R Z2834 u103 103),(R Z7572 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4532,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1143 u88 88),Z5859,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u72 Z2075 72),Z6660,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u64 Z2855 64),(R Z7653 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z267,Z5014,Z267,Z267⟩,⟨(R u91 Z1410 91),Z6092,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R Z2263 u60 60),Z6849,(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z509,Z5426,Z509,Z509⟩,⟨(R u93 Z1593 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7239,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3644⟩,⟨⟨(R Z746 u16 16),Z5620,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1836,(R Z6462 u88 88),Z1836,Z1836⟩,⟨(R u20 Z2644 20),(R (R Z7453 u16 16) u80 80),(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z4079⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4594,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1197 u88 88),(R Z5984 u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2159 u46 46),Z6761,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2893,Z7690,Z2893,Z2893⟩⟩,⟨⟨Z300,Z5093,Z300,Z300⟩,⟨(R u124 Z1458 124),Z6140,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2284 124),(R (R Z6932 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3317⟩,⟨⟨(R u91 Z548 91),Z5467,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6328 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z7345,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3726⟩,⟨⟨Z927,(R (R Z5726 u39 39) u103 103),Z927,Z927⟩,⟨Z1857,Z6498,Z1857,Z1857⟩,⟨(R u62 Z2742 62),(R (R Z7475 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4652,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1322,Z6016,Z1322,Z1322⟩,⟨Z2187,(R (R Z6790 u16 16) u80 80),Z2187,Z2187⟩,⟨Z2992,Z7742,Z2992,Z2992⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z5164,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u93 Z1497 93),Z6194,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3384⟩,⟨⟨Z581,Z5505,Z581,Z581⟩,⟨Z1762,Z6382,Z1762,Z1762⟩,⟨(R u49 Z2532 49),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3811⟩,⟨⟨(R u20 Z995 20),Z5760,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1936,Z6546,Z1936,Z1936⟩,⟨Z2787,Z7516,Z2787,Z2787⟩,Z4318⟩⟩,⟨⟨⟨Z141,Z4910,Z141,Z141⟩,⟨Z1356,Z6058,Z1356,Z1356⟩,⟨Z2236,(R Z6823 u88 88),Z2236,Z2236⟩,⟨(R u124 Z3082 124),Z7778,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z489,(R (R Z5260 u39 39) u103 103),Z489,Z489⟩,⟨(R u93 Z1534 93),Z6244,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2395 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3463⟩,⟨⟨(R Z617 u80 80),(R (R Z5559 u39 39) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1820,Z6426,Z1820,Z1820⟩,⟨(R u49 Z2586 49),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3855⟩,⟨⟨(R u93 Z1076 93),Z5806,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1976,Z6592,Z1976,Z1976⟩,⟨(R Z2839 u103 103),Z7605,(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4392 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4454,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1095,(R (R Z5824 u39 39) u103 103),Z1095,Z1095⟩,⟨(R (R Z2053 u8 8) u39 39),Z6610,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2844,(R Z7634 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z178 72),Z4961,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u91 Z1391 91),Z6068,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2241,Z6832,Z2241,Z2241⟩,⟨(R u124 Z3093 124),Z7798,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z497,Z5276,Z497,Z497⟩,⟨(R u29 Z1557 29),Z6254,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3613⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5566,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1825,Z6436,Z1825,Z1825⟩,⟨(R u113 Z2603 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4556,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z5960,Z1148,Z1148⟩,⟨(R u109 Z2116 109),Z6676,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2860 64),(R Z7661 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z281,(R (R Z5035 u39 39) u103 103),Z281,Z281⟩,⟨Z1425,(R (R Z6112 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u124 Z2271 124),Z6854,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R Z3259 u128 128)⟩,⟨⟨Z519,Z5438,Z519,Z519⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6306 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2492 49),Z7268,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3656⟩,⟨⟨(R Z774 u80 80),(R (R Z5631 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1846,(R Z6472 u88 88),Z1846,Z1846⟩,⟨(R u124 Z2662 124),(R (R Z7459 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4624 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1206 20),Z5994,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2171,(R (R Z6779 u16 16) u80 80),Z2171,Z2171⟩,⟨Z2942,Z7706,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z332 72),Z5104,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1486 93),Z6156,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2290,(R (R Z6940 u16 16) u80 80),Z2290,Z2290⟩,Z3326⟩,⟨⟨(R u91 Z558 91),Z5475,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1725,(R (R Z6338 u16 16) u80 80),Z1725,Z1725⟩,⟨(R u113 Z2519 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3756⟩,⟨⟨(R Z932 u84 84),Z5733,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1862,Z6512,Z1862,Z1862⟩,⟨Z2763,(R (R Z7484 u16 16) u80 80),Z2763,Z2763⟩,Z4187⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1341,Z6030,Z1341,Z1341⟩,⟨Z2199,Z6800,Z2199,Z2199⟩,⟨(R (R Z3023 u27 27) u60 60),Z7749,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z5174,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6208,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2328 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3422⟩,⟨⟨Z595,Z5537,Z595,Z595⟩,⟨(R Z1788 u39 39),(R Z6404 u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2553 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3821⟩,⟨⟨(R u20 Z1000 20),Z5768,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1954,Z6558,Z1954,Z1954⟩,⟨Z2815,Z7533,Z2815,Z2815⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4520,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R (R Z5834 u39 39) u103 103),Z1114,Z1114⟩,⟨Z2068,Z6636,Z2068,Z2068⟩,⟨(R u64 Z2848 64),(R Z7643 u88 88),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4983 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u91 Z1400 91),Z6078,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2246,Z6841,Z2246,Z2246⟩,⟨(R (R u124 Z3100 124) u128 128),Z7818,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z501,(R (R Z5285 u39 39) u103 103),Z501,Z501⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6268,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u64 Z2452 64),(R (R Z7197 u16 16) u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3632⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5602,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1829,Z6444,Z1829,Z1829⟩,⟨(R u113 Z2613 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4562,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,Z5968,Z1167,Z1167⟩,⟨Z2136,Z6704,Z2136,Z2136⟩,⟨Z2878,(R Z7668 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u72 Z286 72),Z5053,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u91 Z1442 91),(R Z6122 u88 88),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2275,Z6860,Z2275,Z2275⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u91 Z541 91),(R (R Z5456 u39 39) u103 103),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z6314 u16 16) u80 80),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2506 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3707⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5649,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1850,(R Z6480 u88 88),Z1850,Z1850⟩,⟨Z2681,(R (R Z7464 u16 16) u80 80),Z2681,Z2681⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4633 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1219 20),Z6002,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2179,(R (R Z6783 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u62 Z2965 62),Z7734,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z5140 u39 39) u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1490 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z6964,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3351⟩,⟨⟨Z568,(R (R Z5483 u39 39) u103 103),Z568,Z568⟩,⟨Z1737,(R Z6354 u88 88),Z1737,Z1737⟩,⟨(R u49 Z2523 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3767⟩,⟨⟨(R u91 Z980 91),Z5742,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1867,Z6528,Z1867,Z1867⟩,⟨Z2776,Z7495,Z2776,Z2776⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4692,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1348,(R (R Z6042 u16 16) u80 80),Z1348,Z1348⟩,⟨Z2217,Z6808,Z2217,Z2217⟩,⟨(R u124 Z3030 124),Z7769,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z471,Z5216,Z471,Z471⟩,⟨(R u29 Z1508 29),Z6222,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z7085,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3452⟩,⟨⟨Z605,(R (R Z5543 u39 39) u103 103),Z605,Z605⟩,⟨(R Z1812 u103 103),Z6412,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2557 113),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3830⟩,⟨⟨(R u20 Z1004 20),Z5775,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1967,Z6572,Z1967,Z1967⟩,⟨Z2822,(R Z7568 u88 88),Z2822,Z2822⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4528,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,Z5849,Z1139,Z1139⟩,⟨(R u72 Z2072 72),Z6654,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2852,(R Z7647 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z233 65),Z5007,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u91 Z1407 91),Z6086,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2253,Z6845,Z2253,Z2253⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z506,Z5309,Z506,Z506⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6280,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R Z2482 u128 128),Z7212,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3639⟩,⟨⟨(R Z719 u80 80),Z5610,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1833,(R Z6456 u88 88),Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4588,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,Z5978,Z1193,Z1193⟩,⟨Z2156,Z6755,Z2156,Z2156⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7678 u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z290,Z5072,Z290,Z290⟩,⟨(R u124 (R u91 Z1449 91) 124),Z6132,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u124 Z2280 124),Z6865,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z545,Z5460,Z545,Z545⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6322 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3715⟩,⟨⟨Z883,Z5719,Z883,Z883⟩,⟨Z1854,(R Z6488 u88 88),Z1854,Z1854⟩,⟨(R u113 Z2720 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4646 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z6010,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2184,(R (R Z6787 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u124 Z2986 124),Z7738,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5156,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u93 Z1494 93),(R Z6186 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z7039,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3373⟩,⟨⟨Z575,Z5493,Z575,Z575⟩,⟨Z1759,Z6368,Z1759,Z1759⟩,⟨(R u49 Z2528 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3795⟩,⟨⟨(R u20 Z992 20),(R (R Z5753 u39 39) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u109 Z1906 109),Z6540,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2784 u126 126),(R Z7505 u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4719,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1353,Z6052,Z1353,Z1353⟩,⟨Z2224,(R Z6820 u88 88),Z2224,Z2224⟩,⟨(R u91 Z3044 91),Z7774,(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨Z483,Z5242,Z483,Z483⟩,⟨(R u93 Z1529 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2382,Z7100,Z2382,Z2382⟩,Z3458⟩,⟨⟨(R Z614 u80 80),Z5553,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1817 u103 103),Z6420,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3850⟩,⟨⟨(R u20 Z1008 20),Z5798,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1973,Z6580,Z1973,Z1973⟩,⟨(R Z2836 u103 103),Z7578,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4534,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1144 u88 88),Z5865,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u72 Z2076 72),Z6662,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2856,(R Z7654 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R Z270 u8 8),Z5028,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u91 Z1411 91),Z6094,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R Z2266 u60 60),Z6850,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u64 (R u62 Z3169 62) 64)⟩,⟨⟨Z510,Z5427,Z510,Z510⟩,⟨(R u93 Z1594 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2486 u80 80) u128 128),Z7240,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3645⟩,⟨⟨(R Z747 u16 16),Z5621,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1837,(R Z6464 u88 88),Z1837,Z1837⟩,⟨(R u20 Z2647 20),(R (R Z7454 u16 16) u80 80),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1198 u88 88),Z5986,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2162 u46 46),(R (R Z6764 u16 16) u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u49 Z2895 49),Z7691,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5094 u39 39) u103 103),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1473 29),Z6146,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2285 124),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3318⟩,⟨⟨(R u91 Z550 91),Z5469,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6330 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z7353,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3729⟩,⟨⟨Z928,(R (R Z5727 u39 39) u103 103),Z928,Z928⟩,⟨Z1858,Z6500,Z1858,Z1858⟩,⟨(R u62 Z2748 62),(R (R Z7477 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩,(R (R Z4159 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4656,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1323,Z6018,Z1323,Z1323⟩,⟨Z2188,(R (R Z6791 u16 16) u80 80),Z2188,Z2188⟩,⟨(R Z2997 u126 126),Z7743,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R (R Z5167 u39 39) u103 103),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u93 Z1498 93),Z6198,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3385⟩,⟨⟨Z585,(R (R Z5513 u39 39) u103 103),Z585,Z585⟩,⟨Z1763,Z6386,Z1763,Z1763⟩,⟨(R u113 Z2549 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3813⟩,⟨⟨(R u20 Z996 20),(R (R Z5762 u39 39) u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1937,Z6548,Z1937,Z1937⟩,⟨Z2789,Z7522,Z2789,Z2789⟩,Z4328⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4936,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1357,Z6060,Z1357,Z1357⟩,⟨Z2237,(R Z6825 u88 88),Z2237,Z2237⟩,⟨(R u124 Z3086 124),Z7782,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z491,Z5263,Z491,Z491⟩,⟨(R Z1552 u126 126),(R Z6246 u88 88),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2398 45),Z7180,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3495⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5560 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1821,Z6428,Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3856⟩,⟨⟨(R u93 Z1077 93),(R (R Z5818 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2030,Z6596,Z2030,Z2030⟩,⟨Z2840,Z7613,Z2840,Z2840⟩,Z4430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4466,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1107,(R (R Z5827 u39 39) u103 103),Z1107,Z1107⟩,⟨(R (R Z2055 u8 8) u39 39),Z6620,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u64 Z2845 64),(R Z7635 u88 88),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u72 Z180 72),Z4970,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u91 Z1394 91),Z6070,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2242,Z6833,Z2242,Z2242⟩,⟨(R u124 Z3094 124),Z7803,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z498,(R (R Z5277 u39 39) u103 103),Z498,Z498⟩,⟨(R u29 Z1567 29),Z6256,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3614⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5580,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1826,Z6438,Z1826,Z1826⟩,⟨(R u113 Z2604 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4557 u39 39) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1154,Z5962,Z1154,Z1154⟩,⟨(R u109 Z2121 109),Z6680,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,(R Z7662 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z282,Z5036,Z282,Z282⟩,⟨(R u20 Z1427 20),Z6114,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2272,Z6856,Z2272,Z2272⟩,(R Z3260 u128 128)⟩,⟨⟨Z525,Z5439,Z525,Z525⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z6308 u16 16) u80 80),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2496 49),Z7275,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3689⟩,⟨⟨Z776,Z5632,Z776,Z776⟩,⟨Z1847,(R Z6474 u88 88),Z1847,Z1847⟩,⟨(R u124 Z2665 124),(R (R Z7461 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4628 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1208 20),Z5996,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2175,(R (R Z6780 u16 16) u80 80),Z2175,Z2175⟩,⟨Z2946,Z7712,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z334 72),Z5116,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1487 93),Z6160,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z6941 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3327⟩,⟨⟨Z560,Z5477,Z560,Z560⟩,⟨Z1733,(R (R Z6342 u16 16) u80 80),Z1733,Z1733⟩,⟨(R u113 Z2520 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3758⟩,⟨⟨(R Z933 u84 84),Z5734,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1863,Z6516,Z1863,Z1863⟩,⟨Z2764,(R (R Z7486 u16 16) u80 80),Z2764,Z2764⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4676,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1342,Z6032,Z1342,Z1342⟩,⟨Z2209,Z6803,Z2209,Z2209⟩,⟨(R u124 Z3026 124),Z7750,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u65 Z447 65),Z5186,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1505 29),Z6210,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3433⟩,⟨⟨Z599,Z5538,Z599,Z599⟩,⟨Z1789,Z6406,Z1789,Z1789⟩,⟨(R u113 Z2554 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3823⟩,⟨⟨(R u20 Z1001 20),Z5770,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1960,Z6560,Z1960,Z1960⟩,⟨Z2817,Z7546,Z2817,Z2817⟩,(R (R Z4338 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4522 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1120,Z5838,Z1120,Z1120⟩,⟨(R u72 Z2069 72),Z6640,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u64 Z2849 64),(R Z7644 u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u65 Z221 65),Z4986,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u91 Z1402 91),Z6080,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨Z2247,Z6842,Z2247,Z2247⟩,⟨(R (R u124 Z3101 124) u128 128),Z7819,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z502,(R (R Z5288 u39 39) u103 103),Z502,Z502⟩,⟨(R u93 Z1581 93),Z6270,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7199 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3633⟩,⟨⟨Z714,Z5603,Z714,Z714⟩,⟨Z1830,(R Z6450 u88 88),Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4564,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1187,(R (R Z5970 u16 16) u80 80),Z1187,Z1187⟩,⟨Z2150,Z6720,Z2150,Z2150⟩,⟨(R Z2887 u128 128),(R Z7669 u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u72 Z287 72),Z5062,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u124 (R u91 Z1443 91) 124),(R Z6124 u88 88),(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u124 Z2276 124),Z6861,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z542,Z5457,Z542,Z542⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z6316 u16 16) u80 80),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2507 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3708⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5709 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1851,(R Z6482 u88 88),Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4118⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4634 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z6004,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2180,(R (R Z6784 u16 16) u80 80),Z2180,Z2180⟩,⟨(R Z2970 u60 60),Z7735,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z386 72),Z5141,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1491 93),Z6178,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),(R Z6975 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3352⟩,⟨⟨Z569,(R (R Z5484 u39 39) u103 103),Z569,Z569⟩,⟨Z1749,Z6358,Z1749,Z1749⟩,⟨(R u49 Z2524 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3774⟩,⟨⟨(R Z985 u84 84),Z5743,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1868,Z6534,Z1868,Z1868⟩,⟨(R Z2781 u126 126),Z7496,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4694,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1349,(R (R Z6044 u16 16) u80 80),Z1349,Z1349⟩,⟨Z2219,Z6812,Z2219,Z2219⟩,⟨(R u124 (R u91 Z3032 91) 124),Z7770,(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩,⟨⟨Z472,Z5218,Z472,Z472⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6224,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2362 109),Z7086,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3454⟩,⟨⟨Z606,Z5547,Z606,Z606⟩,⟨(R Z1813 u103 103),Z6414,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2558 113),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3843⟩,⟨⟨(R u20 Z1005 20),Z5785,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1969,Z6574,Z1969,Z1969⟩,⟨Z2828,(R Z7569 u88 88),Z2828,Z2828⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4530,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,Z5853,Z1140,Z1140⟩,⟨Z2073,Z6656,Z2073,Z2073⟩,⟨Z2853,(R Z7648 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z244,Z5008,Z244,Z244⟩,⟨(R u91 Z1408 91),Z6088,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2257,Z6846,Z2257,Z2257⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z507,Z5422,Z507,Z507⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6282,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R Z2483 u80 80),Z7224,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3641⟩,⟨⟨(R Z720 u80 80),Z5611,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1834,(R Z6458 u88 88),Z1834,Z1834⟩,⟨Z2626,(R (R Z7450 u16 16) u80 80),Z2626,Z2626⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4590 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1195 u88 88),Z5980,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2157 u46 46),Z6756,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z2891 u88 88) u128 128),Z7688,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z291,Z5089,Z291,Z291⟩,⟨(R u124 Z1452 124),Z6134,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2281,Z6869,Z2281,Z2281⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u91 Z546 91),Z5464,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6324 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3718⟩,⟨⟨(R u20 Z894 20),Z5724,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1855,Z6494,Z1855,Z1855⟩,⟨Z2731,(R (R Z7472 u16 16) u80 80),Z2731,Z2731⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4647 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z6012,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2185,(R (R Z6788 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u124 Z2987 124),Z7739,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5159,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1495 93),(R Z6188 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z7054,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3375⟩,⟨⟨Z579,Z5495,Z579,Z579⟩,⟨Z1760,Z6374,Z1760,Z1760⟩,⟨(R u49 Z2530 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3799⟩,⟨⟨(R u20 Z993 20),Z5754,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1920 u103 103),Z6542,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2785 u126 126),(R Z7506 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4720,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1354,(R Z6054 u88 88),Z1354,Z1354⟩,⟨Z2231,(R Z6821 u88 88),Z2231,Z2231⟩,⟨(R u124 Z3080 124),Z7776,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z486,Z5246,Z486,Z486⟩,⟨(R u93 Z1531 93),Z6238,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R Z7111 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3460⟩,⟨⟨Z615,Z5554,Z615,Z615⟩,⟨Z1818,Z6422,Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3852⟩,⟨⟨(R u20 Z1009 20),Z5801,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1974,Z6584,Z1974,Z1974⟩,⟨(R Z2837 u103 103),Z7582,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4538,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1145 u88 88),Z5954,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),Z6664,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2857 64),(R Z7655 u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z5030 u39 39) u103 103),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u91 Z1412 91),Z6096,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R Z2267 u60 60),Z6851,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨Z511,Z5432,Z511,Z511⟩,⟨(R u93 Z1595 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2487 u80 80) u128 128),Z7253,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3647⟩,⟨⟨(R Z771 u80 80),Z5624,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1838,(R Z6466 u88 88),Z1838,Z1838⟩,⟨(R Z2649 u60 60),(R (R Z7455 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1199 u88 88),Z5988,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2164,Z6769,Z2164,Z2164⟩,⟨(R u113 Z2928 113),Z7697,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z328 72),Z5095,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1474 29),Z6148,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2286,(R (R Z6936 u16 16) u80 80),Z2286,Z2286⟩,Z3321⟩,⟨⟨(R u91 Z554 91),Z5472,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6332 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z7354,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3730⟩,⟨⟨Z929,(R (R Z5728 u39 39) u103 103),Z929,Z929⟩,⟨Z1859,Z6504,Z1859,Z1859⟩,⟨(R u62 Z2749 62),(R (R Z7479 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩,(R (R Z4160 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4660,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1327,Z6020,Z1327,Z1327⟩,⟨Z2189,Z6793,Z2189,Z2189⟩,⟨Z2999,Z7745,Z2999,Z2999⟩⟩,⟨⟨Z406,(R (R Z5168 u39 39) u103 103),Z406,Z406⟩,⟨(R u93 Z1499 93),Z6200,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3390⟩,⟨⟨(R Z588 u16 16),Z5516,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1765,Z6390,Z1765,Z1765⟩,⟨(R u113 Z2550 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3814⟩,⟨⟨(R u20 Z997 20),(R (R Z5763 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1940,Z6550,Z1940,Z1940⟩,⟨Z2796,Z7524,Z2796,Z2796⟩,Z4332⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4955,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1358,Z6062,Z1358,Z1358⟩,⟨Z2238,Z6829,Z2238,Z2238⟩,⟨(R u124 Z3087 124),Z7783,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z492,Z5264,Z492,Z492⟩,⟨Z1553,(R Z6248 u88 88),Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3506⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5561 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1822,Z6430,Z1822,Z1822⟩,⟨(R u49 Z2589 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3861⟩,⟨⟨(R u93 Z1082 93),(R (R Z5819 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2041,Z6602,Z2041,Z2041⟩,⟨Z2841,Z7614,Z2841,Z2841⟩,Z4434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23173 ok23173)
