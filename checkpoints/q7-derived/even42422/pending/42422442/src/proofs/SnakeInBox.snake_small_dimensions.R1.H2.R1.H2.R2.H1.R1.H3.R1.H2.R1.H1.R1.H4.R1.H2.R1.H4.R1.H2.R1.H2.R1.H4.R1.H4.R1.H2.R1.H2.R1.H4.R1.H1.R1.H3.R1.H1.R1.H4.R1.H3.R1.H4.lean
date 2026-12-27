import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s11322 : Store4 := (node (node (node (node (node (lf 1106053) (lf 1026930679425286276) (lf 3178857) (lf 1106053)) (node (lf 44531361898505) (lf 1089988771729391762) (lf 94565516541968) (lf 44531361898505)) (node (lf 15637815433) (lf 7986798631) (lf 98963563479092) (lf 15637815433)) (node (lf 9002857885867424759972) (lf 2023639) (lf 7305586270103599759372) (lf 9002857885867424759972))) (node (node (lf 11074084997) (lf 4899512329) (lf 3391869) (lf 11074084997)) (node (lf 14429642899) (lf 135254360244374) (lf 117653516222480) (lf 14429642899)) (node (lf 8633859947400709554314) (lf 1908937) (lf 8322285632) (lf 8633859947400709554314)) (node (lf 3825655861) (lf 14020088513050675216444) (lf 8560226080294565445652) (lf 3825655861))) (node (node (lf 11208351879) (lf 1925323) (lf 98966986031156) (lf 11208351879)) (node (lf 1228942) (lf 8389369933) (lf 900814489111822380) (lf 1228942)) (node (lf 1433647) (lf 130307833233612) (lf 117654187327572) (lf 1433647)) (node (lf 1548349) (lf 3162407) (lf 7674674287159932289060) (lf 1548349))) (node (node (lf 909820592747806859) (lf 130855844003982) (lf 112163273048140) (lf 909820592747806859)) (node (lf 8412526040113556504708) (lf 7852630117) (lf 900815589428756526) (lf 8412526040113556504708)) (node (lf 12148170899) (lf 16309182643) (lf 792711608869699592) (lf 12148170899)) (node (lf 175926223028284) (lf 3473729) (lf 1062977067220303976) (lf 175926223028284)))) (node (node (node (lf 1138823) (lf 98531217821732469624815622) (lf 3359083) (lf 1138823)) (node (lf 1225023080250851336) (lf 64327135043605) (lf 95663954444304) (lf 1225023080250851336)) (node (lf 1044931881714614408) (lf 15638257831) (lf 918834385984782390) (lf 1044931881714614408)) (node (lf 1499191) (lf 16577650871) (lf 936845488912203788) (lf 1499191))) (node (node (lf 13221798021) (lf 110514274869385) (lf 3506557) (lf 13221798021)) (node (lf 188425) (lf 712777) (lf 7516979216) (lf 188425)) (node (lf 11068316684945203691532) (lf 16040943819) (lf 109957605916744) (lf 11068316684945203691532)) (node (lf 12416639157) (lf 3187075) (lf 891809493309505558) (lf 12416639157))) (node (node (lf 1122313) (lf 130306960629957) (lf 98966986260532) (lf 1122313)) (node (lf 417827) (lf 106994141370981130044981282) (lf 963864884029325356) (lf 417827)) (node (lf 131403519221903) (lf 1957999) (lf 8322285652) (lf 131403519221903)) (node (lf 4094074925) (lf 3457325) (lf 8707800041680603316260) (lf 4094074925))) (node (node (lf 11610988683) (lf 53331750395977) (lf 6443139139) (lf 11610988683)) (node (lf 12282355879) (lf 15638241477) (lf 95665028595758) (lf 12282355879)) (node (lf 8929043885775664726162) (lf 13724904574675183108148) (lf 936845488643768328) (lf 8929043885775664726162)) (node (lf 581699) (lf 3195205) (lf 9003056057440805912656) (lf 581699)))) (node (node (node (lf 7158066364012550996100) (lf 8486466154191170060422) (lf 3482023) (lf 7158066364012550996100)) (node (lf 14161207443) (lf 5839052823) (lf 6442975248) (lf 14161207443)) (node (lf 1400875) (lf 16577781927) (lf 100063880413238) (lf 1400875)) (node (lf 65424633159703) (lf 2023609) (lf 7674584203072756809742) (lf 65424633159703))) (node (node (lf 4764803079) (lf 128107132035209) (lf 6442999824) (lf 4764803079)) (node (lf 466953) (lf 761883) (lf 783720899605282860) (lf 466953)) (node (lf 11068532865973856010252) (lf 62129722712141) (lf 109959485063240) (lf 11068532865973856010252)) (node (lf 499755) (lf 3326217) (lf 828759099465728036) (lf 499755))) (node (node (lf 9740205138888510980100) (lf 14027415751) (lf 10939433024) (lf 9740205138888510980100)) (node (lf 1466531) (lf 1925315) (lf 94566322274348) (lf 1466531)) (node (lf 1071953480082866342) (lf 1958063) (lf 8322416736) (lf 1071953480082866342)) (node (lf 1548469) (lf 3359031) (lf 9076734924254977064998) (lf 1548469))) (node (node (lf 13758734477) (lf 62128917192777) (lf 8322285603) (lf 13758734477)) (node (lf 8486322024707295297670) (lf 16443547813) (lf 98962489475124) (lf 8486322024707295297670)) (node (lf 64324987297813) (lf 2023543) (lf 7674728314962298044424) (lf 64324987297813)) (node (lf 1630403) (lf 3490125) (lf 1630403) (lf 1630403)))) (node (node (node (lf 4630683653) (lf 7047028807) (lf 3211639) (lf 4630683653)) (node (lf 12147925125) (lf 135804116066455) (lf 109958679560208) (lf 12147925125)) (node (lf 11745468587) (lf 15638257865) (lf 117653516222528) (lf 11745468587)) (node (lf 1107986675685277862) (lf 135256306679992) (lf 792723704303091732) (lf 1107986675685277862))) (node (node (lf 10134560903) (lf 7181279307) (lf 94563637682220) (lf 10134560903)) (node (lf 1548429) (lf 14765670602) (lf 810742499248603180) (lf 1548429)) (node (lf 8707709976289488486564) (lf 62129722466349) (lf 963882476886474828) (lf 8707709976289488486564)) (node (lf 1548467) (lf 3424537) (lf 1044931881579905060) (lf 1548467))) (node (node (lf 9597722763) (lf 16040681671) (lf 963880284506996808) (lf 9597722763)) (node (lf 12148121765) (lf 7315726437) (lf 7896026214343152943150) (lf 12148121765)) (node (lf 11879694508) (lf 1657386792527921232) (lf 96768030105636) (lf 11879694508)) (node (lf 4228309039) (lf 3350935) (lf 936856486444400708) (lf 4228309039))) (node (node (lf 1171591) (lf 14027432137) (lf 783720896249823248) (lf 1171591)) (node (lf 12416508041) (lf 7986815079) (lf 918833286473154612) (lf 12416508041)) (node (lf 134702322573461) (lf 2023667) (lf 9002947931467330224136) (lf 134702322573461)) (node (lf 112713432342661) (lf 3490145) (lf 112713432342661) (lf 112713432342661))))) (node (node (node (node (lf 1138821) (lf 1026932878448541828) (lf 3211625) (lf 1138821)) (node (lf 44531361882121) (lf 7852433477) (lf 94566321848336) (lf 44531361882121)) (node (lf 15637880969) (lf 6912794663) (lf 98964368785460) (lf 15637880969)) (node (lf 9002857885867424759956) (lf 2023607) (lf 792723703766220812) (lf 9002857885867424759956))) (node (node (lf 13221568645) (lf 7047094345) (lf 3416479) (lf 13221568645)) (node (lf 14429642887) (lf 6510272597) (lf 6443139088) (lf 14429642887)) (node (lf 1417261) (lf 109412288176133265261412394) (lf 918844281589432392) (lf 1417261)) (node (lf 4362543159) (lf 14020088513050138345532) (lf 792723704437309462) (lf 4362543159))) (node (node (lf 11208417415) (lf 1663115) (lf 98962489499700) (lf 11208417415)) (node (lf 303139) (lf 1810637) (lf 900814489917128748) (lf 303139)) (node (lf 61026049777679) (lf 130307833233580) (lf 117655261069396) (lf 61026049777679)) (node (lf 4362575925) (lf 3309863) (lf 7674728330355460833316) (lf 4362575925))) (node (node (lf 1155085) (lf 130855843971214) (lf 117653516222531) (lf 1155085)) (node (lf 1368103) (lf 7852564549) (lf 918829987938271278) (lf 1368103)) (node (lf 16308936883) (lf 1108019665060905138) (lf 7674584199774221926408) (lf 16308936883)) (node (lf 175926223028280) (lf 3506497) (lf 1099008063262589036) (lf 175926223028280)))) (node (node (node (lf 1335431) (lf 12027736550504384708614) (lf 3285391) (lf 1335431)) (node (lf 1225023080250834952) (lf 102762974726246480931749908) (lf 98960341893136) (lf 1225023080250834952)) (node (lf 1044936279761125512) (lf 16040911047) (lf 100062001266742) (lf 1044936279761125512)) (node (lf 65424767508519) (lf 2023669) (lf 1098975075497836556) (lf 65424767508519))) (node (node (lf 7231862348606289805445) (lf 114912455614601) (lf 3539325) (lf 7231862348606289805445)) (node (lf 466967) (lf 794709) (lf 8322285584) (lf 466967)) (node (lf 11068532865973856059428) (lf 16040943787) (lf 109958679658568) (lf 11068532865973856059428)) (node (lf 1515703) (lf 3482023) (lf 1107982275423682582) (lf 1515703))) (node (node (lf 1140924423) (lf 8117504253868195217548) (lf 100066497560630) (lf 1140924423)) (node (lf 1351843) (lf 1925349) (lf 94564443127852) (lf 1351843)) (node (lf 131403384971407) (lf 62129856929839) (lf 8322416724) (lf 131403384971407)) (node (lf 8389107765) (lf 3359023) (lf 9002947946860493013028) (lf 8389107765))) (node (node (lf 13758472331) (lf 62128917192781) (lf 7516880963) (lf 13758472331)) (node (lf 11745419399) (lf 15906676933) (lf 95665833902126) (lf 11745419399)) (node (lf 1482805) (lf 16443662517) (lf 7674674271766769500168) (lf 1482805)) (node (lf 614467) (lf 3162439) (lf 9076843033735778336848) (lf 614467)))) (node (node (node (lf 1089541) (lf 1646665) (lf 3539313) (lf 1089541)) (node (lf 1220629) (lf 7986667543) (lf 918844280247222288) (lf 1220629)) (node (lf 3154485291) (lf 15503777959) (lf 109956800512064) (lf 3154485291)) (node (lf 93696104730989123407855638) (lf 2007273) (lf 828759097989333006) (lf 93696104730989123407855638))) (node (node (lf 2617368583) (lf 1044949476249747652) (lf 13087014928) (lf 2617368583)) (node (lf 1261038683465875464) (lf 1810643) (lf 810742495222071340) (lf 1261038683465875464)) (node (lf 97318390292621) (lf 62129722662989) (lf 109959485194312) (lf 97318390292621)) (node (lf 516147) (lf 3211535) (lf 882802294994272292) (lf 516147))) (node (node (lf 13490004103) (lf 16040730823) (lf 5637693504) (lf 13490004103)) (node (lf 1351717) (lf 1925283) (lf 810743596881182766) (lf 1351717)) (node (lf 1071953480082866318) (lf 62129856946281) (lf 96766955577364) (lf 1071953480082866318)) (node (lf 1548461) (lf 3424567) (lf 936849889374634040) (lf 1548461))) (node (node (lf 1171471) (lf 53331750363153) (lf 10939760736) (lf 1171471)) (node (lf 11208532105) (lf 15369543845) (lf 98963563216948) (lf 11208532105)) (node (lf 93089501971846011145191444) (lf 65428660084791) (lf 8560172030501967134728) (lf 93089501971846011145191444)) (node (lf 1663171) (lf 3424597) (lf 1663171) (lf 1663171)))) (node (node (node (lf 4630814725) (lf 4899528713) (lf 3449251) (lf 4630814725)) (node (lf 98966046916740) (lf 135254360342726) (lf 112156629106704) (lf 98966046916740)) (node (lf 11611234443) (lf 1908967) (lf 6443139136) (lf 11611234443)) (node (lf 1107986675685277846) (lf 1024123) (lf 7674584206371291693076) (lf 1107986675685277846))) (node (node (lf 11208302727) (lf 1679563) (lf 94568939749420) (lf 11208302727)) (node (lf 1810573) (lf 1810525) (lf 7896026213243641315372) (lf 1810573)) (node (lf 8707655931444491223180) (lf 68726792233005) (lf 963882477960216652) (lf 8707655931444491223180)) (node (lf 1548459) (lf 3178789) (lf 1062946280089419812) (lf 1548459))) (node (node (lf 11476770955) (lf 13624729743) (lf 109962102308936) (lf 11476770955)) (node (lf 11611185285) (lf 7852597349) (lf 819750796135940142) (lf 11611185285)) (node (lf 1466419) (lf 1990771) (lf 101166881374235) (lf 1466419)) (node (lf 1441187619047702584) (lf 3375425) (lf 1062958375522631750) (lf 1441187619047702584))) (node (node (lf 1433743) (lf 14027423944) (lf 918828887084204048) (lf 1433743)) (node (lf 15637733513) (lf 7047274567) (lf 98962489638964) (lf 15637733513)) (node (lf 134702591025301) (lf 16577880279) (lf 9076734907762302648328) (lf 134702591025301)) (node (lf 125907571875973) (lf 3514795) (lf 125907571875973) (lf 125907571875973))))) (node (node (node (node (lf 1204357) (lf 12027736550504451858498) (lf 3309929) (lf 1204357)) (node (lf 1224988445433233416) (lf 5704818709) (lf 810743593928343568) (lf 1224988445433233416)) (node (lf 828759099600830600) (lf 16040927463) (lf 100062001102902) (lf 828759099600830600)) (node (lf 9002839869819446395028) (lf 16577781943) (lf 7674584201973245181964) (lf 9002839869819446395028))) (node (node (lf 11074183301) (lf 5436416009) (lf 3441021) (lf 11074183301)) (node (lf 14429905047) (lf 712789) (lf 7516880912) (lf 14429905047)) (node (lf 59926403964941) (lf 16040960235) (lf 918844282663174216) (lf 59926403964941)) (node (lf 4362543157) (lf 2023663) (lf 7674584207470803320854) (lf 4362543157))) (node (node (lf 13355901063) (lf 100344827939109294114947140) (lf 107214464090164) (lf 13355901063)) (node (lf 319523) (lf 6510338135) (lf 7896125292435443646508) (lf 319523)) (node (lf 11142328850567594852390) (lf 130307833036972) (lf 117656066375764) (lf 11142328850567594852390)) (node (lf 4362575917) (lf 3326247) (lf 7674737337554715590692) (lf 4362575917))) (node (node (lf 24740152582149) (lf 130855441318030) (lf 117660831105108) (lf 24740152582149)) (node (lf 56628540203047) (lf 7852564517) (lf 963865983540953134) (lf 56628540203047)) (node (lf 12282388627) (lf 2007157) (lf 6789149491433807593480) (lf 12282388627)) (node (lf 175926223011896) (lf 3522881) (lf 8560181070686570725444) (lf 175926223011896)))) (node (node (node (lf 1204363) (lf 14430052551) (lf 3408241) (lf 1204363)) (node (lf 10134659219) (lf 1761367) (lf 98962489376784) (lf 10134659219)) (node (lf 1044936280432230536) (lf 16040911015) (lf 100063075008566) (lf 1044936280432230536)) (node (lf 30239992635415) (lf 16577896633) (lf 8707691942095406694412) (lf 30239992635415))) (node (node (lf 1105927) (lf 128106595147913) (lf 3383707) (lf 1105927)) (node (lf 172041) (lf 696393) (lf 8322416656) (lf 172041)) (node (lf 11068532857727317475340) (lf 1071986469458493610) (lf 109959484964936) (lf 11068532857727317475340)) (node (lf 1515701) (lf 3547567) (lf 792724804888477732) (lf 1515701))) (node (node (lf 1140924421) (lf 8707854109071898132620) (lf 100066497658934) (lf 1140924421)) (node (lf 1368227) (lf 1876131) (lf 963864885774172204) (lf 1368227)) (node (lf 131403384938639) (lf 1958123) (lf 117655261151318) (lf 131403384938639)) (node (lf 8389107757) (lf 3391797) (lf 9076734923155465437220) (lf 8389107757))) (node (node (lf 11610988677) (lf 53331750395921) (lf 8322187331) (lf 11610988677)) (node (lf 12282290311) (lf 15906676901) (lf 819754094670823476) (lf 12282290311)) (node (lf 64324987412517) (lf 16443547829) (lf 9076626821371245559816) (lf 64324987412517)) (node (lf 680003) (lf 3293511) (lf 680003) (lf 680003)))) (node (node (node (lf 872488965) (lf 4899528773) (lf 3277173) (lf 872488965)) (node (lf 5704687637) (lf 65426780905495) (lf 109956800512016) (lf 5704687637)) (node (lf 3020251147) (lf 1908841) (lf 109957605818432) (lf 3020251147)) (node (lf 135802102669463) (lf 2007225) (lf 936845489046421518) (lf 135802102669463))) (node (node (lf 4765048839) (lf 1044945627757707400) (lf 810742501865848876) (lf 4765048839)) (node (lf 1220749) (lf 1810635) (lf 810742497369554988) (lf 1220749)) (node (lf 130304007577771) (lf 68727060930637) (lf 963882476215369804) (lf 130304007577771)) (node (lf 516139) (lf 3457297) (lf 891809494249029668) (lf 516139))) (node (node (lf 13490004101) (lf 14027382927) (lf 10939531328) (lf 13490004101)) (node (lf 10773348923200854310916) (lf 8929278100447367282850) (lf 810743597954924590) (lf 10773348923200854310916)) (node (lf 1071952929991475342) (lf 1657386792662171728) (lf 96766956363796) (lf 1071952929991475342)) (node (lf 4362592311) (lf 3359035) (lf 1062950678941237304) (lf 4362592311))) (node (node (lf 1215997189164187654) (lf 62127843385361) (lf 8322285635) (lf 1215997189164187654)) (node (lf 12416589991) (lf 9003074085041038983332) (lf 98964368523316) (lf 12416589991)) (node (lf 93091568025198314593337364) (lf 65427854778423) (lf 8560181037701221892104) (lf 93091568025198314593337364)) (node (lf 1728707) (lf 3318163) (lf 1728707) (lf 1728707)))) (node (node (node (lf 9463472261) (lf 5436416069) (lf 3187075) (lf 9463472261)) (node (lf 1237015) (lf 118211594469526) (lf 112157702848528) (lf 1237015)) (node (lf 15772000427) (lf 15638241481) (lf 117654187327552) (lf 15772000427)) (node (lf 1515577) (lf 1007723) (lf 1062946279015677972) (lf 1515577))) (node (node (lf 13355786375) (lf 15772262603) (lf 107214061436974) (lf 13355786375)) (node (lf 120958896734348) (lf 8389402717) (lf 819749696624312364) (lf 120958896734348)) (node (lf 8707709974640019669132) (lf 130307900154029) (lf 112157703012428) (lf 8707709974640019669132)) (node (lf 1466539) (lf 3195173) (lf 1098975077108449316) (lf 1466539))) (node (node (lf 11476787339) (lf 16040648847) (lf 109964249792584) (lf 11476787339)) (node (lf 15369412773) (lf 7047258181) (lf 95663954591790) (lf 15369412773)) (node (lf 3691421747) (lf 7986913395) (lf 101166881923128) (lf 3691421747)) (node (lf 1441187619047702584) (lf 3408193) (lf 1107994371796418630) (lf 1441187619047702584))) (node (node (lf 9346855575561) (lf 16309215443) (lf 94563637493776) (lf 9346855575561)) (node (lf 12416491657) (lf 7047274535) (lf 98963563380788) (lf 12416491657)) (node (lf 134702859460757) (lf 16577880247) (lf 792711609138135052) (lf 134702859460757)) (node (lf 125907840311429) (lf 3162467) (lf 125907840311429) (lf 125907840311429))))) (node (node (node (node (lf 1335429) (lf 12027736542807803314182) (lf 3342697) (lf 1335429)) (node (lf 1225023080250851340) (lf 7852433429) (lf 819750793317302288) (lf 1225023080250851340)) (node (lf 1044936280432230564) (lf 15638257863) (lf 900819987475267638) (lf 1044936280432230564)) (node (lf 9002857885867424645268) (lf 16577650871) (lf 828759097855115276) (lf 9002857885867424645268))) (node (node (lf 13221666949) (lf 7047028745) (lf 3473789) (lf 13221666949)) (node (lf 963870385950048390) (lf 794711) (lf 117654187327504) (lf 963870385950048390)) (node (lf 59926403915789) (lf 15906726059) (lf 963880277192114248) (lf 59926403915789)) (node (lf 12416639157) (lf 2015470) (lf 828759098526203926) (lf 12416639157))) (node (node (lf 13356032135) (lf 130305886871749) (lf 98966986162228) (lf 13356032135)) (node (lf 352291) (lf 1585320401457348688) (lf 918828888426643500) (lf 352291)) (node (lf 11142328850567594852366) (lf 130307430383788) (lf 7516979284) (lf 11142328850567594852366)) (node (lf 8389140541) (lf 3391789) (lf 8560226089090658467876) (lf 8389140541))) (node (node (lf 42334217707533) (lf 1712209) (lf 10939531348) (lf 42334217707533)) (node (lf 10847144912192639614982) (lf 15906709733) (lf 95663954755630) (lf 10847144912192639614982)) (node (lf 16308953267) (lf 68727329169461) (lf 828759097586679816) (lf 16308953267)) (node (lf 565315) (lf 3547567) (lf 8560226106682844512324) (lf 565315)))) (node (node (node (lf 1335443) (lf 15503909063) (lf 3457393) (lf 1335443)) (node (lf 12013707411) (lf 7986667591) (lf 100062001020944) (lf 12013707411)) (node (lf 1044936280432214152) (lf 16577781959) (lf 100063075106870) (lf 1044936280432214152)) (node (lf 65424633258023) (lf 2023657) (lf 9076734909961325903884) (lf 65424633258023))) (node (node (lf 2617319431) (lf 114912455598217) (lf 5637693456) (lf 2617319431)) (node (lf 466965) (lf 794697) (lf 783720898799976492) (lf 466965)) (node (lf 11068532865973856059404) (lf 1941613) (lf 109958679756872) (lf 11068532865973856059404)) (node (lf 516157) (lf 3293449) (lf 7674593222366639472676) (lf 516157))) (node (node (lf 4899086345) (lf 8707854107422429315212) (lf 100066497888310) (lf 4899086345)) (node (lf 1400995) (lf 1990891) (lf 94565516967980) (lf 1400995)) (node (lf 792729753094504590) (lf 1958119) (lf 117656066457686) (lf 792729753094504590)) (node (lf 12685058221) (lf 3424565) (lf 828759099599945766) (lf 12685058221))) (node (node (lf 13758472325) (lf 62127843418129) (lf 13087146080) (lf 13758472325)) (node (lf 15503646887) (lf 16443547845) (lf 963869282075672628) (lf 15503646887)) (node (lf 64325255864357) (lf 134706416615604) (lf 7305793433487435923464) (lf 64325255864357)) (node (lf 1614019) (lf 3342663) (lf 1614019) (lf 1614019)))) (node (node (node (lf 2483101701) (lf 57729259987013) (lf 3162487) (lf 2483101701)) (node (lf 12147925139) (lf 118211661586583) (lf 109957605818384) (lf 12147925139)) (node (lf 7181033515) (lf 1621353597059760200) (lf 112156629106752) (lf 7181033515)) (node (lf 135801968320663) (lf 1908921) (lf 9076734911060837531662) (lf 135801968320663))) (node (node (lf 9597689991) (lf 1044949476249747592) (lf 94568939421740) (lf 9597689991)) (node (lf 1810581) (lf 1728715) (lf 810742498443296812) (lf 1810581)) (node (lf 6936768500368374268044) (lf 68727060930605) (lf 112156629172300) (lf 6936768500368374268044)) (node (lf 94905178124558540946620442) (lf 3522833) (lf 936845490522816548) (lf 94905178124558540946620442))) (node (node (lf 109960357789828) (lf 16040730767) (lf 13087014976) (lf 109960357789828)) (node (lf 10773348927598900822020) (lf 1876069) (lf 7379517380278345973806) (lf 10773348927598900822020)) (node (lf 11879702701) (lf 1657386792662138960) (lf 96768029392923) (lf 11879702701)) (node (lf 4362592303) (lf 3391803) (lf 1107986675215024184) (lf 4362592303))) (node (node (lf 1171595) (lf 62128917192721) (lf 13087244384) (lf 1171595)) (node (lf 11879637129) (lf 7449944167) (lf 900818887963639860) (lf 11879637129)) (node (lf 99517816152213) (lf 1684411689229664342) (lf 8560226073697495678984) (lf 99517816152213)) (node (lf 97926681115941660810297348) (lf 3408225) (lf 97926681115941660810297348) (lf 97926681115941660810297348)))) (node (node (node (lf 10000343173) (lf 7047028805) (lf 3219847) (lf 10000343173)) (node (lf 5838921751) (lf 135254360342678) (lf 112158508154896) (lf 5838921751)) (node (lf 15772016811) (lf 1908965) (lf 7516979264) (lf 15772016811)) (node (lf 35737953558581) (lf 14020088513050675347516) (lf 1098975076034707476) (lf 35737953558581))) (node (node (lf 10134610055) (lf 13758980235) (lf 819754099167117364) (lf 10134610055)) (node (lf 1237135) (lf 8389369941) (lf 94564442964012) (lf 1237135)) (node (lf 8707709976289488437388) (lf 130307497500845) (lf 112158508318796) (lf 8707709976289488437388)) (node (lf 12617924778) (lf 3260709) (lf 1107982276363206692) (lf 12617924778))) (node (node (lf 13624270987) (lf 114362766901390) (lf 112155823800387) (lf 13624270987)) (node (lf 125906229502117) (lf 7047258149) (lf 900815588623450158) (lf 125906229502117)) (node (lf 12282405043) (lf 16443662547) (lf 792710509358055432) (lf 12282405043)) (node (lf 1441187619047702584) (lf 3440961) (lf 1062963873080770640) (lf 1441187619047702584))) (node (node (lf 44531361898509) (lf 14430134419) (lf 94564442800144) (lf 44531361898509)) (node (lf 12416589961) (lf 7986798663) (lf 963869282746941492) (lf 12416589961)) (node (lf 6936804533563976614036) (lf 2023655) (lf 792714907673067532) (lf 6936804533563976614036)) (node (lf 1026932878649893058) (lf 3195235) (lf 1026932878649893058) (lf 1026932878649893058))))))
set_option maxRecDepth 524288 in
private def p11322 : Prog := (q (q (ReplayFast.packedGroup 6 0xad60318128811f023c04d4299858205ea0cac2c103290a560e58367030d0a16175862c83bb0774122c5ed02f504fe09f824482eb072c0ba8186850303640c0425b80820042124c26f03ed05d61e78174827f04fc214414d80820532123c32b018908de17980290c59005e0138016845b096c15c414d829a0c343004229816e07fa02dc32b00b60312108c2ab0941081e17d820705ba0a12105c023007a015a104c2eb0059081615b825e84070c4c0584201856a097a0ffc5f306bd07de1cd861483d3073431141b7819a180a0cbc1cd0be100c602180308187030c309419587360f8a06bc0c301ad06260cf83fc830f0e6c1d0417d83d2082a0bdc39b074505a61f383b6827f0fec1f8413b87ea0fb2090c411076903d621180f481ff10b407f4103885a0f4207fc409064503d61eb81b681cf00d431240e181960382068c1ef05d103160678120816307c410840ad81a205a2054c1f5050101460f781fe808b0c3c14c4033808e17f2017c1bd0331005600a85c5008a00d4028401985f607a41428204802b00540178103002a006411485c30b5e0bf43088401083a0f0408182fd018a02a405680e7017e00cc2c840198152040c2d782fd002a00e402b8023003e170c2cd821f003102b600a82290b86084c106810305fa062400a80a90072029c04680190b3502ae09d81bb027d02a600a80a901fe16da054c5a501561702022c0150b6e01142cd80af01fe1702022c015015216942db8103003e023402282d705b60b642e585c9013605e40be81bf026a0c9c1a140458152169404680150072040c2e2821900a20bec022860d0c4102a608185c50432014405580a9030e170416d85cd071a172a054c0c505f607a43108401083a0f041f5841901cd01462d7802f002900c60468030808b03140f483c107d6039c31582088063065c053402f81ee16da016c23b0499006600c861107d2011200ac5630206089c2b180ad0b5e00bc08180ad0b5e0bf401881f1002a158c1f7859b0152169414b80b10b86014401640b182061844028c40507ea0ebc02840ad816203d42db404583ce0b740fb4031802a0a342b18103062a171411b81e905f600c410483ed07ea1014056859b0c42184416b85c303de18ba016c02702060c5c14a82d70b92080c1248246802b16dc2b18103016208b400a85cd05f200b40468195008a03d430585af0312031401780e7078a0f64203817a832b00b408180150b9a0be411680b10ac60c542e2823700620bfc14783ed08b20fd40d584050c16184418b80010b860b5c100402d883e158a00ac22d0162158c0ca83ef0b36182c0168045007e17142c883b100290fbe056856286bf0d7c15c80910501014605f8591002b02d42c2801500fa0142078c043019a065c07843b187620f641f7810305f6081a0bdc611062e170c16d85cb02f6183a2e3c351074d040e2e3839702050a660f8804505320842081c5c1020602c401e80af0c4e007c2cd462f804e0802081c5c50206171c10d8563020216da313c1030426015a205c02300ad0f5621683d5036d08b62d280a98152158a081c5c702060e5c116430183a206fa116c0b10b8200e405585a48163170405885628207171c20585630602040c11685c10c5e015a180c40b0ac6171c1cb85c501f616bc2e08627006a0c02317c01f015e166a316c1ef04010f9615b829a86030bfc1f280c50601061e0f48191030e18941f2c3e507d9091e12382b88c530de416a440b8816171a20bc41d082d102e058862886030c04205462b851a06240534629872e1702313c38f0b991896062830301cd0bfe0f482ff051e082220fc0ad0b35106604f820887cb0fd41e1429585b20c5a142c3170c3610020fbc28503ed005e0f783e4802b005c00a8584830f0bfc14a8208830b061c0dc818487ff083414d42c985920ddc1ff841f083112e61a384f5039a12ca1a3c1c70386071425c43458476097a165c34705960d12311c39b0582019c1f1833b025e109c1e4c4110791188617d8316828f044c0a340e185e60382212c197032a041a02fc05f00210c46046809a81e30c44078441b84fe0a6a1e9c41b07a51056067811b0021102e0c580e6840f07a410343bf877e102c20a43f3884a106c1f9440d8736103230fc1c7073d18760f482048c3710741f540d5818603521cfc39b073d1866083810f01d6015a30bc39b03960e7a1afc35f0571184616e821f062d0fe60eb861087c7073419d83a2858f071c15e82c5058e07841fc83fb07c51856160833508190ee620d83b885d30ba40ff461385be03520b3c167037d18460e381e08c1f009c04d460d883a1002305c08d014d0926175824904051826303831684a3094414b82b88c0f0ef42014605816e0ae21dec41f0779180e078830d06220e9a300c0cd01e117fe08c815702a50fde1fb82c68bfb033418980f0878f108c1e343f783c60fda1f4c3e9083e100a207c32506850f3e1e7841b08490eae1d5840e8bf7033c06881be87fb07541fe45f98bda07722fbc0d9039e04da2fac17507ba0f3621183cc8be707cc0fa82b883cb07941ac45f1866e04ba2f7c119039e06fa2f6c1e307b9135e0e780d9027910860eb81d509ad0ff60ae819287cb0bbc10043ad875a0f921d4c3a907fa0b221e5c42d079510361aa83a303cb10340f1c423084106be0f281af03c5) (q (ReplayFast.packedGroup 6 0x73c05a806907ae05fa042c5f700d20212098c213062d040e0af8281039e04c202cc1ad020611dc23981cf00b2068c288815f050204c606f836b04520b541af80ef0331016608180d908ee073c02c815f02fe026404b81310092013c2988321021603b420a81be80b3040c02c80d9026201240278531064203c40854131835e0f7c1dc810301b211dc2398131030a0e2c1d3834f069a0c9a098c47708e6024c04c8097037202ca02cc0d9020611dc23981cf0232055c09b806d02320d44098805882670dfc215410382660e8c081413382d600c40818119039e03640ab81390bee01c4036861905ce0d0416882d3064a054c2f7411f84ea15aa081c1cf02d600c4081815f034e0a040e3811f08560eb41fc83ec823f0d940c3839f05760b0415f832f0a6e01c400b410382d600c408181a307a5040e1e281c703b60f740f18103035a03640e780f1020e0e4c17983b6820706b41e281c703b60f7c1dc83dd03c60f6c08180d902d600c40e78133023e0124027852f08b6117414c852301e206fc038810b02c6135c18f831b067a0b5208fc0d90266047c1e94133839e04cc09a82f306ca0fdc0c3829905760afc00b8536823f073c07885fb037e036408f81010aca0e4c1c781850ada024c0c880b2823f056c08f817907320d941fb818705320e120bcc3710702064c04f83d8823f073c15a807102f2135c08f8398876f04dc09c8071076d0e1e1c380a503350fd62fb81bd02fd0fb627082ad09cd0f4e28382ad0a150f4603882c300590cb60ea821686530efc1b44129838e061a047c08f02510c9e11e8329030908de0318067017a0b0c29f414d8476093c1c6823681e303c40a683a682a706f40a942ef85660adc12740df839e037c1b6818083e707441cd83c701ea0bbc0ad81f30a790c0619b811302550ad603883d2847b037c1b6818483e705fc16180d3056a02f20dcc09d036f03040bbc079036d04c60b085ee81ef0264098408f81a605fa042c06d0021014e04b8099002100c601883d1011e03dc1808159074e0e041c5838f070607cc0e383c503c20f8409083dd03c60de407883ed020e043406e804900a602140bb82c30be60c9c11e82b903a2060c04b80a882ef071c14c82cb065a131c19b85d4810b06e40b08177014e0304039808500c602f416183a0873b02a415c4301874e0e2c0e7828101b205840c285fb07060e3c1c080f1021601540298315018202dc2f981b780ee0042078c0f1036e0104060411f865e0cfc19e811e83e71534152854681ef0f4404783a501ee07be18e836d073103de04783d100620e9407b81ef03e60c840e383c503c20f740f183f5073105360a681b70087010c06041f3838e0f141fd81e083df0d240af819901c60334186832103de07cc1cc42dd838e0e8421583ad07f212c40ca84e283e7071c1b583f508560eb41fc843d05aa0cac18041ef899e13a40eb811307f20b740a240f7874a03dc19081c707fa0f140f083dd03c60e6414c8365073e061c19782bb057e0e7429b40f7839e057c0cd819900860364140832102fe0dac20281ef01ee07ca202c30d019a0b54114c11d037d07ce0468321021e01540df841503ea07cc0f8829b04510ff60e384e907f20fee1ee81e307ee0c841cc43f786ca061c15f8546865b068c284403186a2023c1e880310b8d047e0bd8327057617ca018c38b07c6047c03d825b01ba0614179803102a90bce0de81bb0301047e1f383ed00f60bcc193811f04820cb4130827905950bce0f982f287eb0d941fa436382c60d8a1fac39f030e0cdc15f84ca87e30afc20643ef8346143a1f6c1d10bf50fae19b84c687d314f40ca84ce87cf0d4403d85fe87c70e041d343d98a9a0a6429c43d782c200421e9c2c301790f460d6808e879f08f411f80c4878b075c0ea84da8787003405343c1806e03021dbc32f02f60afc1608536876b0afc19b817a87430a64263833702f60e1615f8536811f140c278808f0742134c19784f1038e0e141fc43a1865e140c0e385c7070613b40ea81e1070b0f740f1838485df0cec177408f89e2023c26983f907ba078c1db84f10a02023c26981c707420fe2047c4f10a02071c04783b5076f140425a833709e2071c1c2408f876e13e408c82c303a601c40df813d017a009404743b7838e0a641dac42b075a07840ea84ed07630e0c2e343af83aa17e21d1c3910b8d0e861ee81e3053213e4161839d80e20e3613c802c870b05ec15f84fa832b071c0ca81e9085606d41bfc3ad03c1079619a826f03ca0a6619a829886fb0d240a2435f86fa0e1416a42ef80ce04ba16ec3cb07b50a5610682a0842f068c0ed41dd838e0772103c217040d06c617781b0841308ec1044281839e0a0207fc39d01fd080e15f829481c317e430b4047808e080a014c02901c1005e05e801705b90d160e281da8363014416181b084b701ec06042098412092a0a9c16100b1054605280c080b305440a9805904b5021e1378086850b009c142432986d60b52193c37f0c510c8e0bf809708290c5601c860a862709e41a2430f87ee05ea17fc381053507be0f781f1046905f617c831682770f0c09d817c85e707c413241dd857a07720efc1df07a60f7a175c32905710ba605080a3002106c617780170c5a04c603780bc825b04c40d8812c85bb08ec12742db8702171a16cc11303d1) (ReplayFast.packedGroup 6 0x4608e801080bf04d402f411d82920472055c3410155058609385de829305840a44143838e0a620a0c14304d605020a7c3670b3d047622b811d0386053a08ec14f08ae06942378457035e0f740f184770532047206cc15f01b105ae0e585f9040505a60e3832c82cb086c11382210bc9058e10a82190ae5032610f8574803705bc00d40c7818e032407a416183e207d417f414f8866005c2224149854e0aac232401b85ca006c0a4814e82af073419b82bd02f505560aa84ad067612720aac339066e127a0a9c305061a04220a7c28305c60da20a5c2fd062d04e60e68337027105261df80d6828b0aac296414382861264134849c828709cc1368524828309c413b849281c3070c19b80e080c7071c19b824500c504e615e830e826f0abc1558512824b0abc092404780660544023413585560a9c28c413385560a9c2a2412f82c2058c1ce412d82be06fa095c5ed035d04a60e381330251031616780c4824b0aac24a400980120f0a02ec1d500b9048627d82a509fd046e0e982b480b301642684119821a0dba08ac1c303c1043e0e3817a821b0dec13e829a801b044c0e480f48007000c006809a820f0f1c07a816d025500c6018853f09a20ce42a8403180620cd41f540318062133a082c1ab033101760cf805c82070e0c1d340f786c209fc05640eb826e0412074c367057e02540ba40e383960a6206fc0cb019a041a06ec2570181034e0b2819a811704941ea40878aa6155407a40818292056203ac1d50689015e0a5805680cf038c0a2405d83be062202cc2030995012e0e2812a8093161c02c8592803b07140974017803a06a400b80e9009100c619d853c803b00c400b8521003a13440e28511034607540ed83e107560f741e381ad008a1544268853f05960ce413780670b1a04b41aa80b501a60d2402e8184806305ac040804b0a0a013c01885068097020400b804b038e07540f083dd03c601140e3801d07420fa2025c017028200740b584bf0a3e01340258075008a145a03ac1cd053207940f48427022a04841e48087021e01d416f80d7077a0eca040c017003a020428284bd032a01142844081802e0204022c07b04b608ec1a885c704c2037c13c80448103007404081c707d207540f083dd03c60e82040c4bf0a3e145c0e68067053209bc045842680bb0e2c1d3405780ba091a021c103008601f40408588807300e402b408f8586074407b4017835a005a044c27f0571018e0e281e0802f00740758159002e1344290811303ae07140f083db07ba0f2c031838300920e9c071837c80c70f1c0e281d101e214440d1855b0b9e157407a815b031e063404785d70b4e161c1c78381046e0c540864017803a056407581d10232044c0f4811b00c6057c1c18387033606fc1d38135079e016c19582c303fe037400b406381e203ac08c801d02b2046c19b811303d207340b581350586018c0bd82bf0a36142c01883f9034614a41f085cf04ea013c09083ab0112050c1aa4063839a044c0e884270792065c180806301a602f404c8105020e00e409bc32100ad04d616e85168237046400e811303d207340e8816b0a3e14f401883f903ae0b0c1ee83c703c60fdc09a83ef02be023c08d8180826b14bc02781cd0ab6159c0f980390132015a08cc01d02d612fc01884c3055a132a06ec18101ba0d0a00bc2c303a205341c68017030103ae00e84b109d613a419b81cd02d6137401884e104ea04640758383074e139c1a483f08233007425881cd02320f72043c067010d017e02f851a823b17cc16184608237071408980d302560cbc180814d07d1023e0e88063016a023a08cc1e302f60afc273410f80ce0cec096403b820e043c01d860081db0bb420740eb878a085c26d40d98706066a045c1210115016603e8566808301a4030403784fa0dec1b58362803b016400e803701b2115422b85ef01d6010206cc157003901561a88154806f00741d1801d006e0152042c25d0541015608c8136803b06b400e4041837a0584042401d80aa01640e7845708aa047406c801d02be03b40bf80990235007602a811d01b20074020411d80aa0364082801d803a016422a84570072046e06c81cf026a17dc0de83228083043c18480410c01010e2b0857d01061652020c0410085040e2b0855f00fe15a206fc23b04c900e601c83c0803b03640e7801f003a0fd202fc2a50a3901560d6803700b2115422b810301e101260af8383033100de02c845508ae040c02c80d9006e0124027810b0642145201bc05908ae115402f83a70692036402a803702160c7c18d8393050206140b18161016e0b5405482ea806f115422b80d9039e00dc0de811b02fe026404b83150782004201bc1cf037e058409c8037018101561d3805908aa115c06c81cf01be06fc0b1805502160c7c18d839305aa061419280b509ad0156080805481bf073c0de811b023a0bcc0bf80df06d6026416a82e906160a8202ac3a70692016422a845701b2073c0df8161006e0304051813509ae0c9402a8057013208f415a834080ab0154174839900c208fc1b68340806f147c22a845701b201cc01b814f011205a42098355065e135c09ac06d0269053e22a845704ea145402a817680bf03641c08379071e0e2c0858281030a058404c80b7062a02a406082b9006e017a09cc039014d04de03d814e826b))) (q (q (ReplayFast.packedGroup 6 0x31c072818f06ba03d408b80b8811b0e3c1d34047813202340234099843a088c112857280cf06942fa8114805f0444033802e80a308e41a58331022e03fa023c5e7044215da021c165032101061538004807f05b41d3403b8622034c04d4039854e006a01bc2a7000a004e16d801280670aac27e4029855611f2010c2af0556137a00ec2770039006e00880048027004c00ac0a5008d004e0098015006e0e041f18007035a07ba009c0130156004400a810d0702006c20d8040803704341c083e3010a001c16580cf069e028c18e801b013200ea00dc31d072a006c11780fd05e9006e056802904690056009827b0702033c05f80848027004c12e83e280270f8c106814104b2094c107803301560044165838101820a5c15c81790176034402180390042082c0098015007e0e5c065835b00a2174c00d85d8807f00fc01d40d1859605542ef403f808603f400a8107007d02ae0088158814302ac15c406d8182028406e824300d9033e131825f074a0f92056c10902a6180202ac055027902ae07b81be81330e64178811907310236113821f0ae101f60ea81d7090d011e1c4808480830e9c0678257069a001c0fd8157046500ae056811a80470b0c074401182c202640088381011a008c15983ff0249008e0e98069017900460b080690702058404c808d023609ec008814105b6048c14680bf01420104052811d008e004c0158023004200fc080831f015500fe00a803f06ca014609b82af084204a40a2403f829e0b7c06183bd08060abc0be814b0ba100ae009811b03a6048c03e80db005600540d8805101a20b5c06a83bb077a105c201803f05f205f41bb822706ba15e201fc5e90b4205c4143835d029100460e9829b02ee09fc102803f002102361c0808d052e05e61d382590c0902361c0810d0536023403880bf04f60812046c08d017e0e9c0208205069e009c13d805505dd05de05e80bf040102661068381013105861c08084815b0b0c038823b02ed01f62c7857b00fa165a04cc0a500d206240e9829b07ca0acc05e80bf00da02640868161015a05e20a7c5eb0bd216842f3828905c60d740a74041808204e20afc1a902bd015619f833d00a905e6114815682ef092c142824c82db0e2c1c8818280db028c066816d00c101a6034806c8267033c13f813282c3183c00f823482af0c6418e805480db01b40664133845a0a72008c0690021043e106823481c3009409e40d78342067a020c0cf014603340b6804080df01bc200401180da0042065c38f063e001c1d3406f80de0ea205cc06f0591003e0e683b4800b001400780948097078c1cd810f0096187a007c54f0a3a005c27f81a5001e1502032c1c703ae076c1ee839b00c60cdc08980e100970ac40654005812a05e40998135000a025400e81950a76011405c401d857a018c095816102ae0cdc0da81a5084e0f241d5801d00960d6403282df01ae0bdc1578608817302540bb82bd00c605ec0b04005826a0254099800501720f9c02284c481730af40e383e70762133425d81e503aa02e40fb400582fe001415584e4800b075c002832f05560abc264853500e20b0c1c6852682ff05dc0e382bd066a10340c2817b8692075c0ea83a707061362020c243008105e615582770a8505de1558542812b0844253406f80de11d42348095088601bc0bb4095857e02540bd40e984f208ec0c682b901d209fc067413f834a003a06ec0cd0181021604280c080df037409f406b80d601bc008413f855611b2095c33702550376155842f0556114c15582a708c60aac0bc846b027e071c15e8381074e0d242068161065e10e406e845e82f30aac0bc846a82f7079c0f6836704060fcc145417984ee10ba06ec0710236074c161823b07a2053415c824f01ba04f413f8027014605b20bbc017086104fe0f381eb038e0b0409f4175813e01720afc15f070d04fe19a813f053105be1c083fe82c7064c27b407b866a01ea0a7c17102930ca406b4007800e05fa029c00700a504e60038176819f001c0ba40cd800e05ba02ac00702910046008800780aa04e4003407b8582061202ac14f00f60334067805482c3071c15e8277066e10320a7c1590273074c2fd40a784ee04e2002c2bd030900060028001014d04ae0e6812b02f5041e0b0858881d30b0c0bc40df8436058a06cc1a901b1032e0e4810680bb070c02e40b986a60612045c2b704b20a6a042c085074d021e19b81d5030901d60e383af030d003e0cc81b301d1002e04a8086800f001c22a82ab08a1001e0058395000e002c0d681ab033a17ec05c800f068e01d421f8435089207540cb81dc80eb01d4225844f012a053a03ac2d3059a032c0ea815d01be01d41ed83430115037e21b81990875022e06f81a702e215642ab8583011616ea007c441089a11cc0ea816b08cd001e00581ad000e003c04d4129857a04a206fc0df0bc5069e2cc857f024e1672075c0b9037d037e2c581270b79002e06680070016032c07580de833f05740744199840610ac1d68114832f112419b844682ab055423d8481066a120a0c9c017092d06460b1856e831b0834189418984fe028414f4185838e09140f041818a1e0aac286417f869e0d340a4417983f201bc125411d84820d341304053823a014a0bbc11d036d05d608e817682df0474174416d823a10520a4c11d05a9) (ReplayFast.packedGroup 6 0x35200bc0410132035c01c401580120392006c0ed00130ec400481d3004600a40188003000a040c0d583830692047400681a500ea016400d83f9057e071c12481d707b6061404b83cb005e046c038832f01c200ea006c0230062000c002811d035e040c1a48383001200541ee81e307b60f2c0d581d302860a9406480bb023601c40eb803b005e009400f802702ce0152004c0230062056400b81ab003206940d7855d0ab60f740f1801d0012056c0068101006a02ea006c1d7001900260118031002e00a400c81a5035e0f740f1801d02b206ac1f083ab02060d241c1819b020a027401e8587005602fc133804906aa03cc0938008803301d402c801900360afc090403d80b603aa00bc017007d009e0d580ef004d00de0238036806b0afc095403380de04c2003c00701b206840394009801208c411585b5006a16c40578599007a0a3c14880330b7e10942d1403d801208c42dc822f0b6608ac2da82fb0c22002411885b9045616d417d805f080100ce1468291006500d600482310b7208bc2d9822b0b6a03e42d68035040d00ce18a85a2801300242da804f0b7200cc1cb85b0806700242da804f0b720e3c2df80fb0b5a062c07380090b6a013c2dc838f0b7e0a3c07d85ad060600ca004c03d0012000c0584009807a0c1c2dc8009081616ca02fc61b04261872004c21f0011014e1548008809f0864004404b8386019a023c291051e16aa01bc5a905261772019c035027500ae2e9858700fe00aa018c0130053000c01880948013029c0148009027e034a018c2a501a100ae2c980bf0b4d009e18d80db0215008e0018005054a00ca010c0c5054a000c05640198132016419b8062802b0a9405c400783460694074400380320b6c01583e30702014c00a80850116045402b8003052e0ae4161800707f20f740f1801100ea0ab40044011834a05ac01980e30191001e01482ad0171000e1c080850146014c16d801500ae00ac08a83e3011606241a48003021a0a6c00382b3002207040dd81d3004201ac10480bf04ce078403083dd07c203340f183ab03fa0074177800f02260cbc025835501f900861c08085003209ec05f80ce80330f8c1a682db0702000c029828d04260834011829502de04341f282b3000e055c16b801103a60b2c01881590bc200642ed4011814a028405e806900b5000e001801f004e0044106810f021a0c74003808c802300440298021014e034c09f80288023000c013801f006e011c0368010806f005401b8003003e01dc036839700be013c10982ad01be00cc0d1811e80ef0434065406d84aa030405b82508007014c00180dd016e014c188813280af046405d403781ea00dc0298091027e0342029c05302be00ac009810901fe00dc02b8087057e0342029c06d00f201dc1f3815f0056004c029807d01fe00dc08d807b01e101b600980ff07ce004c083815f02120764060802b00d201b404780f100f600da015c0f50136004c0398017007e02241c083e30156049406c8349039602941248295005602a2092c08907c6036412b8150811303d405580c50026035c0394017802e017e07a8013005b01cc06c80ab01ae031200bc12301ea0ec400b82c30476017c0a8808900f2048c0558103039a0d2412480a904ae0b0c0358209081e00b2090c1d70309047615280c4801f018c02c800f00e9046608080ed01ae006a06fc0df055a031a004c00902c5045e004812080630024018411580120f12088c00908e10426004848e820f00242444101801213aa07fc009095103f6004855081ef002429f40f580121242078c009093503b600484da81d3002427640e58012142206fc0090a0d0366004850481ab002428840d3801214a2068c009094503260048536818f002428540c58012146a05dc00909cd02e60048548815b002428e40ab80121482054c0090a2d029e00485148137002428f4099801212d204bc00909f10246004848c80eb002427d4073801213c2031c0090a010166004850280af002423f4043801212f2020c00909a100fe00484be807300242654037801212aa019c0090a8d00a600485308043002427b401d8012016425a4017801212fc290851705b21372009c0170013004c0048045006d004e01c8013008200841558037055e0a9c0028073003a008c2954021808200e400981a505560af4014812b0949004e00981348037002426940118086059406f80c8801300e4004801b091612cc25c84f5057a13cc13b80a7066e0b1420684ef06920f8a004c01b0012004402f4009806e004c00482c30476074406c81a9025a040c0ff82f300b603b40a6400984760b0c15c808f03a204bc0df8009018204e402b8097007d00260488009018a02a2009c013004604da00dc021008201d400d8485006600e423c4033857a018c019807c80370af40eb8063054e006c0144075807201d40108041003a0aac25740758042010413b801d006e075c163801b055e0aac002807380461302020c037055e0a9c00282ab004614b2010c021006e0abc29980410546152a020c02300090086010804100661352020c1d707f20f6c1e582a7000a006c0af8151096e01cc0818349028d00ce0af80408043060401b8033054e001400d815901e20e0403a8023004101d60b481d50346077415e807505c20a9c1ee81c7073606b42ad85cf0bae)) (q (ReplayFast.packedGroup 3 0x3da00dc0090046004c00381af07ba078c0a1800f0202008c0d783dd03c6050c1378003000a014c1f083ab07b6014406a811102ea0dc41b98375074e0d241aa8357066600ca007c0230026001c0d783dd03c60004007811b012e050c02c400f802606bc1ee81e3001e0262003c009000d00060098003022e002400080d9018e04fc06a4001800202d40098009000e024c00180050046006c004802c8037057404f80c1035e075402e83dd07c20f7c1b88375079a0eac1dc83a700a602cc147834904ba01342c08037010602041ab812300350006009800900060004188401b8386012c0b982e50186181c09840198012) (ReplayFast.packedGroup 2 0x290042004c0018005000e06bc1ee81e3001e000415280230172038c02280c88003004c0038023035e004400783dd00020024006805702ba002408a81c30046046c0ac801700ca044c00580b8801b003400c80650236010a008c013000e06bc1ee800f03c6006c00a81d50022))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11322 : (runProg 5 (evenMask 217) (s11322,get4 s11322 0) p11322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h12 h24 h44 h64 h72 h76 h80 h84 h96 h103 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u79 := (R (R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96) u112 112)
  have u78 := (R (R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96) u112 112)
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u15 := (R u79 Z724 79)
  have good : Claims4 f s11322 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z1762 u106 106),Z3793,(R u65 Z19 65)⟩,⟨Z360,(R Z2133 u106 106),(R (R Z4809 u72 72) u120 120),Z360⟩,⟨(R u84 Z1034 84),(R u49 Z2590 49),(R (R Z5643 u112 112) u120 120),(R u84 Z1034 84)⟩,⟨Z1355,(R u127 (R u124 Z3031 124) 127),Z6923,Z1355⟩⟩,⟨⟨(R u65 Z64 65),(R u44 Z1833 44),Z3874,(R u65 Z64 65)⟩,⟨(R u79 Z551 79),(R (R Z2240 u108 108) u111 111),(R (R Z4883 u72 72) u106 106),(R u79 Z551 79)⟩,⟨Z1091,(R u124 (R u84 Z2674 84) 124),(R (R (R Z5745 u96 96) u112 112) u126 126),Z1091⟩,⟨(R u12 Z1416 12),(R Z3181 u64 64),Z7266,(R u12 Z1416 12)⟩⟩,⟨⟨(R u65 Z126 65),(R u109 (R u103 Z1911 103) 109),(R Z4450 u112 112),(R u65 Z126 65)⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R u45 Z2337 45),(R Z5466 u106 106),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨Z1148,(R (R Z2781 u120 120) u126 126),(R (R Z5838 u106 106) u112 112),Z1148⟩,⟨Z1500,Z3498,Z7514,Z1500⟩⟩,⟨⟨(R Z244 u77 77),(R (R u103 Z2027 103) u111 111),(R Z4604 u112 112),(R Z244 u77 77)⟩,⟨Z934,(R u49 Z2527 49),(R Z5546 u112 112),Z934⟩,⟨(R u93 Z1286 93),(R u113 Z2939 113),(R Z6736 u24 24),(R u93 Z1286 93)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z3617,(R Z7673 u24 24),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1789,Z3801,(R u65 Z24 65)⟩,⟨(R (R Z378 u16 16) u24 24),Z2156,(R (R Z4821 u72 72) u112 112),(R (R Z378 u16 16) u24 24)⟩,⟨(R u84 Z1038 84),(R u113 Z2605 113),(R Z5675 u112 112),(R u84 Z1038 84)⟩,⟨Z1360,(R u127 Z3044 127),(R Z6974 u24 24),Z1360⟩⟩,⟨⟨(R u65 Z71 65),Z1848,Z3878,(R u65 Z71 65)⟩,⟨(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z2251 12) 44),(R (R (R Z4894 u72 72) u112 112) u120 120),(R u44 (R u12 Z574 12) 44)⟩,⟨(R Z1116 u24 24),(R u113 Z2719 113),(R (R Z5769 u106 106) u112 112),(R Z1116 u24 24)⟩,⟨(R u124 Z1443 124),Z3318,(R Z7334 u24 24),(R u124 Z1443 124)⟩⟩,⟨⟨Z141,Z1967,(R Z4462 u126 126),Z141⟩,⟨(R u49 (R u1 Z850 1) 49),(R u49 Z2505 49),(R Z5488 u106 106),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1184,Z2787,(R (R (R Z5845 u106 106) u112 112) u126 126),Z1184⟩,⟨(R u29 Z1505 29),Z3531,Z7541,(R u29 Z1505 29)⟩⟩,⟨⟨(R u78 Z281 78),Z2041,(R (R Z4655 u106 106) u112 112),(R u78 Z281 78)⟩,⟨(R u84 Z967 84),(R u113 Z2551 113),(R (R Z5577 u112 112) u120 120),(R u84 Z967 84)⟩,⟨Z1304,(R Z2970 u60 60),(R Z6821 u24 24),Z1304⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3633,Z7805,(R u49 (R u1 Z1675 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1815,Z3830,(R u65 Z34 65)⟩,⟨(R u65 Z447 65),(R u44 Z2198 44),(R (R (R Z4854 u72 72) u96 96) u112 112),(R u65 Z447 65)⟩,⟨Z1042,(R u113 Z2616 113),(R (R Z5700 u112 112) u126 126),Z1042⟩,⟨Z1380,(R u128 (R u124 Z3085 124) 128),Z7087,Z1380⟩⟩,⟨⟨(R u1 Z92 1),Z1863,(R (R Z4031 u72 72) u112 112),(R u1 Z92 1)⟩,⟨(R u44 (R u12 Z585 12) 44),(R u45 Z2301 45),(R Z5426 u112 112),(R u44 (R u12 Z585 12) 44)⟩,⟨(R Z1121 u24 24),Z2737,(R (R Z5781 u112 112) u126 126),(R Z1121 u24 24)⟩,⟨(R u29 Z1470 29),Z3359,(R Z7501 u24 24),(R u29 Z1470 29)⟩⟩,⟨⟨(R Z164 u20 20),(R u103 Z2004 103),(R (R Z4526 u96 96) u106 106),(R Z164 u20 20)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u113 Z2516 113),(R (R Z5501 u112 112) u126 126),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1196 u95 95),(R u127 (R u103 Z2833 103) 127),(R (R (R Z5864 u112 112) u120 120) u126 126),(R Z1196 u95 95)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z3572,Z7610,(R u93 (R u78 Z1532 78) 93)⟩⟩,⟨⟨(R u78 Z293 78),Z2047,(R (R Z4701 u112 112) u126 126),(R u78 Z293 78)⟩,⟨Z988,(R u113 Z2557 113),(R (R Z5603 u96 96) u112 112),Z988⟩,⟨Z1327,Z2999,Z6840,Z1327⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3677,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u44 Z1826 44),Z3852,(R u1 Z44 1)⟩,⟨(R u78 Z502 78),Z2235,(R (R Z4864 u72 72) u120 120),(R u78 Z502 78)⟩,⟨(R u93 Z1070 93),(R u124 Z2662 124),(R (R Z5732 u96 96) u106 106),(R u93 Z1070 93)⟩,⟨(R Z1408 u95 95),(R u124 (R Z3102 u108 108) 124),(R Z7203 u24 24),(R Z1408 u95 95)⟩⟩,⟨⟨(R u65 Z116 65),(R u45 Z1879 45),(R Z4343 u106 106),(R u65 Z116 65)⟩,⟨(R u80 (R u78 Z711 78) 80),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R Z5441 u126 126),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1143,Z2750,(R Z5802 u112 112),Z1143⟩,⟨(R u93 Z1485 93),Z3434,(R Z7506 u24 24),(R u93 Z1485 93)⟩⟩,⟨⟨(R u65 Z221 65),(R u103 Z2015 103),Z4568,(R u65 Z221 65)⟩,⟨(R u84 Z920 84),(R u49 Z2523 49),Z5526,(R u84 Z920 84)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R Z2866 u24 24) u64 64),(R Z6355 u24 24),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R u29 Z1564 29),Z3613,(R Z7644 u24 24),(R u29 Z1564 29)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R u103 Z2057 103),(R Z4799 u72 72),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u84 Z1023 84),(R u49 Z2577 49),(R Z5620 u112 112),(R u84 Z1023 84)⟩,⟨Z1343,(R u127 (R u124 Z3026 124) 127),Z6860,Z1343⟩,⟨Z1751,Z3762,Z1751,Z1751⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z1763 u106 106),Z3794,(R u65 Z20 65)⟩,⟨Z366,(R u44 Z2150 44),(R (R Z4811 u72 72) u126 126),Z366⟩,⟨(R u84 Z1035 84),(R u49 Z2591 49),(R (R Z5645 u112 112) u126 126),(R u84 Z1035 84)⟩,⟨Z1356,(R u127 (R u124 Z3032 124) 127),(R Z6947 u24 24),Z1356⟩⟩,⟨⟨(R u65 Z65 65),(R u44 Z1835 44),Z3875,(R u65 Z65 65)⟩,⟨(R u79 Z556 79),(R u44 Z2243 44),(R (R (R Z4884 u72 72) u106 106) u112 112),(R u79 Z556 79)⟩,⟨Z1095,Z2705,(R Z5756 u112 112),Z1095⟩,⟨(R u12 Z1419 12),(R Z3182 u64 64),(R Z7308 u24 24),(R u12 Z1419 12)⟩⟩,⟨⟨(R u65 Z128 65),(R u109 (R u103 Z1912 103) 109),(R Z4451 u112 112),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 (R u78 Z2364 78) 109),(R Z5468 u112 112),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1167,(R (R Z2782 u120 120) u126 126),(R (R Z5839 u106 106) u120 120),Z1167⟩,⟨(R u29 Z1501 29),Z3505,Z7523,(R u29 Z1501 29)⟩⟩,⟨⟨Z247,(R (R u103 Z2028 103) u111 111),(R Z4651 u106 106),Z247⟩,⟨Z936,(R u49 Z2530 49),(R Z5554 u112 112),Z936⟩,⟨(R u93 Z1287 93),(R Z2942 u125 125),Z6798,(R u93 Z1287 93)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z3618,(R Z7679 u24 24),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1791 u39 39),Z3823,(R u65 Z26 65)⟩,⟨(R (R Z379 u16 16) u24 24),Z2161,(R (R Z4827 u72 72) u96 96),(R (R Z379 u16 16) u24 24)⟩,⟨(R u84 Z1039 84),(R u113 Z2613 113),(R (R Z5688 u106 106) u112 112),(R u84 Z1039 84)⟩,⟨Z1369,(R u128 (R u124 Z3079 124) 128),(R Z6979 u24 24),Z1369⟩⟩,⟨⟨Z87,Z1851,Z3879,Z87⟩,⟨(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z2255 12) 44),(R (R (R Z4896 u72 72) u112 112) u126 126),(R u44 (R u12 Z575 12) 44)⟩,⟨(R Z1117 u24 24),(R u113 Z2720 113),(R (R Z5770 u106 106) u120 120),(R Z1117 u24 24)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z3335,(R Z7341 u24 24),(R u124 (R u84 Z1448 84) 124)⟩⟩,⟨⟨(R u12 Z146 12),Z1972,(R Z4486 u106 106),(R u12 Z146 12)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2507 113),(R (R Z5489 u106 106) u112 112),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1190,Z2791,(R (R (R Z5848 u106 106) u120 120) u126 126),Z1190⟩,⟨(R u29 Z1507 29),Z3536,Z7543,(R u29 Z1507 29)⟩⟩,⟨⟨(R u78 Z282 78),Z2044,(R (R Z4659 u106 106) u120 120),(R u78 Z282 78)⟩,⟨(R u84 Z968 84),(R u113 Z2554 113),(R (R Z5579 u112 112) u126 126),(R u84 Z968 84)⟩,⟨Z1307,(R u124 Z2976 124),Z6831,Z1307⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3642,Z7806,(R u49 (R u1 Z1678 1) 49)⟩⟩⟩,⟨⟨⟨Z35,Z1818,Z3832,Z35⟩,⟨Z459,(R u44 Z2199 44),(R Z4859 u72 72),Z459⟩,⟨(R u29 Z1044 29),(R u113 Z2617 113),(R (R Z5710 u96 96) u106 106),(R u29 Z1044 29)⟩,⟨Z1383,(R u128 (R u124 Z3089 124) 128),(R Z7107 u24 24),Z1383⟩⟩,⟨⟨(R u1 Z100 1),(R Z1865 u108 108),(R (R Z4032 u72 72) u112 112),(R u1 Z100 1)⟩,⟨(R (R u12 Z586 12) u16 16),(R u109 Z2314 109),(R Z5432 u96 96),(R (R u12 Z586 12) u16 16)⟩,⟨Z1124,Z2746,(R (R Z5784 u120 120) u126 126),Z1124⟩,⟨(R u29 Z1473 29),Z3384,(R Z7502 u24 24),(R u29 Z1473 29)⟩⟩,⟨⟨(R u84 Z177 84),(R u103 Z2009 103),(R (R Z4527 u96 96) u106 106),(R u84 Z177 84)⟩,⟨Z883,(R u113 Z2517 113),(R Z5516 u112 112),Z883⟩,⟨(R Z1198 u95 95),Z2841,(R Z6185 u24 24),(R Z1198 u95 95)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z3575,(R Z7635 u24 24),(R u93 (R u78 Z1534 78) 93)⟩⟩,⟨⟨Z300,Z2048,(R (R Z4702 u112 112) u126 126),Z300⟩,⟨(R u84 Z1018 84),(R u113 Z2558 113),(R (R Z5604 u96 96) u120 120),(R u84 Z1018 84)⟩,⟨Z1328,Z3015,Z6842,Z1328⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3710,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u44 Z1827 44),Z3861,(R u1 Z45 1)⟩,⟨(R (R Z509 u76 76) u106 106),(R (R Z2236 u108 108) u111 111),(R (R Z4871 u72 72) u112 112),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1076 93),(R u124 (R u84 Z2663 84) 124),(R (R (R Z5733 u96 96) u106 106) u112 112),(R u93 Z1076 93)⟩,⟨(R Z1409 u95 95),(R u45 (R u29 Z3115 29) 45),Z7207,(R Z1409 u95 95)⟩⟩,⟨⟨(R u65 Z117 65),(R u109 (R u103 Z1899 103) 109),(R Z4362 u126 126),(R u65 Z117 65)⟩,⟨(R u80 (R u78 Z712 78) 80),Z2329,Z5448,(R u80 (R u78 Z712 78) 80)⟩,⟨Z1144,Z2754,(R Z5803 u120 120),Z1144⟩,⟨(R u93 Z1486 93),Z3488,(R Z7507 u24 24),(R u93 Z1486 93)⟩⟩,⟨⟨(R u65 Z226 65),(R u103 Z2016 103),(R Z4570 u112 112),(R u65 Z226 65)⟩,⟨(R u84 Z921 84),(R u49 Z2524 49),(R Z5527 u112 112),(R u84 Z921 84)⟩,⟨Z1254,Z2893,(R Z6449 u24 24),Z1254⟩,⟨(R (R Z1627 u16 16) u24 24),Z3614,(R Z7655 u24 24),(R (R Z1627 u16 16) u24 24)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R (R Z2082 u72 72) u112 112) u120 120),(R Z4804 u72 72),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u84 Z1025 84),(R u49 Z2578 49),(R (R Z5633 u106 106) u112 112),(R u84 Z1025 84)⟩,⟨Z1349,(R u124 Z3028 124),Z6861,Z1349⟩,⟨Z1754,Z3763,Z1754,Z1754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1786 u39 39),Z3799,(R u65 Z21 65)⟩,⟨(R (R Z374 u16 16) u24 24),(R u44 Z2151 44),(R Z4813 u72 72),(R (R Z374 u16 16) u24 24)⟩,⟨(R u84 Z1036 84),(R u113 Z2602 113),(R (R Z5658 u96 96) u112 112),(R u84 Z1036 84)⟩,⟨Z1357,(R u124 Z3034 124),Z6951,Z1357⟩⟩,⟨⟨(R u65 Z69 65),(R u44 Z1836 44),Z3876,(R u65 Z69 65)⟩,⟨(R u79 Z557 79),(R u44 (R u12 Z2246 12) 44),(R (R (R Z4885 u72 72) u106 106) u120 120),(R u79 Z557 79)⟩,⟨Z1105,(R u113 Z2708 113),(R Z5757 u120 120),Z1105⟩,⟨(R u12 Z1425 12),(R u128 (R u127 Z3242 127) 128),Z7312,(R u12 Z1425 12)⟩⟩,⟨⟨(R u65 Z129 65),Z1945,(R Z4452 u112 112),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2383 45),Z5475,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1170 u24 24),(R (R Z2784 u120 120) u126 126),(R (R Z5841 u106 106) u126 126),(R Z1170 u24 24)⟩,⟨(R u29 Z1502 29),Z3506,Z7531,(R u29 Z1502 29)⟩⟩,⟨⟨Z259,(R (R u103 Z2029 103) u111 111),(R Z4652 u106 106),Z259⟩,⟨Z954,(R u49 Z2531 49),(R Z5566 u106 106),Z954⟩,⟨(R u93 Z1292 93),Z2946,Z6807,(R u93 Z1292 93)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z3619,Z7735,(R (R (R Z1632 u16 16) u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u103 Z1796 103),Z3827,(R u65 Z28 65)⟩,⟨(R u65 Z434 65),Z2189,(R (R Z4833 u72 72) u112 112),(R u65 Z434 65)⟩,⟨(R u84 Z1040 84),(R u113 Z2614 113),(R (R Z5689 u106 106) u120 120),(R u84 Z1040 84)⟩,⟨Z1374,(R u124 Z3082 124),Z6987,Z1374⟩⟩,⟨⟨Z88,Z1854,Z3881,Z88⟩,⟨(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z2257 12) 44),(R (R (R Z4899 u72 72) u120 120) u126 126),(R u44 (R u12 Z580 12) 44)⟩,⟨(R Z1118 u24 24),(R Z2731 u125 125),(R (R Z5772 u106 106) u126 126),(R Z1118 u24 24)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z3339,(R Z7489 u24 24),(R u124 (R u84 Z1454 84) 124)⟩⟩,⟨⟨(R u12 Z152 12),Z1974,(R Z4494 u112 112),(R u12 Z152 12)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2510 113),(R Z5495 u120 120),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1193,(R u127 (R u103 Z2827 103) 127),(R (R Z5853 u112 112) u120 120),Z1193⟩,⟨(R u29 Z1509 29),Z3564,Z7544,(R u29 Z1509 29)⟩⟩,⟨⟨(R u78 Z290 78),Z2045,(R (R Z4667 u106 106) u126 126),(R u78 Z290 78)⟩,⟨(R u84 Z970 84),(R u113 Z2555 113),(R Z5593 u112 112),(R u84 Z970 84)⟩,⟨Z1316,(R u124 Z2987 124),Z6837,Z1316⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3649,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u44 Z1820 44),Z3847,(R u1 Z36 1)⟩,⟨(R u12 Z475 12),Z2209,(R (R Z4861 u72 72) u106 106),(R u12 Z475 12)⟩,⟨(R u29 Z1050 29),Z2628,(R (R Z5712 u96 96) u112 112),(R u29 Z1050 29)⟩,⟨Z1396,(R u128 (R u124 Z3091 124) 128),(R Z7110 u24 24),Z1396⟩⟩,⟨⟨(R u1 Z104 1),(R Z1868 u108 108),Z4318,(R u1 Z104 1)⟩,⟨(R u80 (R u78 Z708 78) 80),(R u109 Z2315 109),(R Z5438 u112 112),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1125,Z2748,(R Z5796 u106 106),Z1125⟩,⟨(R u29 Z1474 29),Z3395,(R Z7503 u24 24),(R u29 Z1474 29)⟩⟩,⟨⟨(R u84 Z183 84),(R u103 Z2010 103),(R (R Z4534 u96 96) u112 112),(R u84 Z183 84)⟩,⟨(R Z906 u20 20),(R u113 Z2521 113),(R Z5517 u120 120),(R Z906 u20 20)⟩,⟨(R Z1200 u95 95),(R (R Z2864 u24 24) u64 64),(R Z6187 u24 24),(R Z1200 u95 95)⟩,⟨(R u29 Z1554 29),Z3589,(R Z7638 u24 24),(R u29 Z1554 29)⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z2049,(R (R Z4703 u112 112) u126 126),(R (R Z326 u15 15) u39 39)⟩,⟨(R u84 Z1020 84),Z2574,(R (R Z5606 u96 96) u126 126),(R u84 Z1020 84)⟩,⟨Z1330,Z3019,Z6850,Z1330⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3756,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u44 Z1829 44),Z3866,(R u65 Z62 65)⟩,⟨Z512,(R (R Z2237 u108 108) u111 111),(R (R Z4872 u72 72) u120 120),Z512⟩,⟨(R u93 Z1077 93),(R u124 Z2668 124),(R (R Z5738 u96 96) u112 112),(R u93 Z1077 93)⟩,⟨Z1413,(R u45 (R u29 Z3125 29) 45),(R Z7233 u24 24),Z1413⟩⟩,⟨⟨(R u65 Z118 65),(R u109 Z1905 109),(R Z4404 u112 112),(R u65 Z118 65)⟩,⟨(R u78 (R Z722 u77 77) 78),(R u45 Z2332 45),(R Z5449 u112 112),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1146,Z2770,(R (R Z5807 u112 112) u120 120),Z1146⟩,⟨(R u93 Z1493 93),Z3489,(R Z7509 u24 24),(R u93 Z1493 93)⟩⟩,⟨⟨(R u65 Z232 65),(R u103 Z2022 103),(R Z4572 u112 112),(R u65 Z232 65)⟩,⟨(R u84 Z924 84),(R u49 Z2525 49),(R (R Z5537 u96 96) u112 112),(R u84 Z924 84)⟩,⟨(R u29 Z1255 29),(R u49 Z2895 49),(R Z6451 u24 24),(R u29 Z1255 29)⟩,⟨(R (R Z1628 u24 24) u64 64),Z3615,(R Z7658 u24 24),(R (R Z1628 u24 24) u64 64)⟩⟩,⟨⟨Z354,(R u109 Z2121 109),(R (R Z4806 u72 72) u106 106),Z354⟩,⟨(R u84 Z1029 84),(R u49 Z2579 49),(R (R Z5634 u106 106) u120 120),(R u84 Z1029 84)⟩,⟨Z1352,(R u124 Z3029 124),(R Z6889 u24 24),Z1352⟩,⟨Z1757,Z3765,Z1757,Z1757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1788 u39 39),Z3800,(R u65 Z22 65)⟩,⟨(R (R Z377 u16 16) u24 24),(R u44 Z2152 44),(R Z4814 u72 72),(R (R Z377 u16 16) u24 24)⟩,⟨(R u84 Z1037 84),(R u113 Z2604 113),(R Z5667 u112 112),(R u84 Z1037 84)⟩,⟨Z1359,(R u124 Z3035 124),(R Z6971 u24 24),Z1359⟩⟩,⟨⟨(R u65 Z70 65),(R u44 Z1838 44),Z3877,(R u65 Z70 65)⟩,⟨(R Z562 u76 76),(R u44 (R u12 Z2249 12) 44),(R (R Z4889 u72 72) u112 112),(R Z562 u76 76)⟩,⟨Z1114,(R u113 Z2714 113),(R Z5768 u106 106),Z1114⟩,⟨(R u84 Z1441 84),(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R Z7332 u24 24),(R u84 Z1441 84)⟩⟩,⟨⟨(R u65 Z130 65),Z1956,(R Z4454 u120 120),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z2459 u16 16) u64 64),(R Z5476 u112 112),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1172 u24 24),(R (R Z2786 u120 120) u126 126),(R (R (R Z5843 u106 106) u112 112) u120 120),(R Z1172 u24 24)⟩,⟨(R u29 Z1504 29),Z3528,Z7540,(R u29 Z1504 29)⟩⟩,⟨⟨Z263,Z2030,(R (R Z4654 u106 106) u112 112),Z263⟩,⟨(R Z960 u20 20),(R u113 Z2549 113),(R (R Z5567 u106 106) u112 112),(R Z960 u20 20)⟩,⟨(R u93 Z1293 93),Z2965,(R Z6818 u24 24),(R u93 Z1293 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3620,Z7742,(R u49 (R u1 Z1669 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u103 Z1808 103),Z3829,(R u65 Z31 65)⟩,⟨(R u65 Z440 65),(R u44 Z2197 44),(R (R Z4844 u72 72) u112 112),(R u65 Z440 65)⟩,⟨(R u84 Z1041 84),(R u113 Z2615 113),(R (R Z5698 u112 112) u120 120),(R u84 Z1041 84)⟩,⟨Z1375,(R u128 (R u124 Z3083 124) 128),Z7014,Z1375⟩⟩,⟨⟨(R u1 Z91 1),Z1857,(R (R Z4023 u72 72) u106 106),(R u1 Z91 1)⟩,⟨(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z2260 12) 44),(R Z5424 u106 106),(R u44 (R u12 Z581 12) 44)⟩,⟨(R Z1119 u24 24),Z2734,(R (R Z5779 u112 112) u120 120),(R Z1119 u24 24)⟩,⟨(R u29 Z1468 29),Z3357,Z7493,(R u29 Z1468 29)⟩⟩,⟨⟨(R u12 Z159 12),Z1975,(R Z4506 u126 126),(R u12 Z159 12)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u113 Z2515 113),(R (R Z5499 u112 112) u120 120),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1195 u95 95),(R u127 (R u103 Z2830 103) 127),(R (R Z5855 u112 112) u126 126),(R Z1195 u95 95)⟩,⟨(R u93 Z1531 93),Z3566,(R Z7567 u24 24),(R u93 Z1531 93)⟩⟩,⟨⟨(R u78 Z291 78),Z2046,(R (R Z4696 u112 112) u120 120),(R u78 Z291 78)⟩,⟨(R u84 Z971 84),(R u113 Z2556 113),(R Z5602 u96 96),(R u84 Z971 84)⟩,⟨Z1322,(R (R Z2997 u106 106) u126 126),Z6839,Z1322⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3651,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1821,Z3850,(R u1 Z38 1)⟩,⟨(R u78 Z491 78),Z2230,(R (R Z4863 u72 72) u112 112),(R u78 Z491 78)⟩,⟨(R u29 Z1057 29),(R (R Z2652 u20 20) u60 60),(R (R Z5720 u96 96) u112 112),(R u29 Z1057 29)⟩,⟨Z1406,(R u128 (R u124 Z3096 124) 128),Z7150,Z1406⟩⟩,⟨⟨(R u65 Z115 65),(R Z1869 u108 108),(R Z4342 u106 106),(R u65 Z115 65)⟩,⟨(R u80 (R u78 Z710 78) 80),(R u109 Z2322 109),(R Z5439 u120 120),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1142,Z2749,(R (R Z5797 u106 106) u112 112),Z1142⟩,⟨(R u29 Z1483 29),Z3399,(R Z7504 u24 24),(R u29 Z1483 29)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R u103 Z2013 103),(R (R Z4536 u96 96) u112 112),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z907 u20 20),Z2522,Z5522,(R Z907 u20 20)⟩,⟨(R u84 Z1228 84),(R (R Z2865 u24 24) u64 64),(R Z6353 u24 24),(R u84 Z1228 84)⟩,⟨(R u29 Z1555 29),Z3591,(R Z7641 u24 24),(R u29 Z1555 29)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z2050,(R (R Z4704 u112 112) u126 126),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u84 Z1021 84),(R u49 Z2576 49),(R Z5612 u112 112),(R u84 Z1021 84)⟩,⟨Z1341,(R (R Z3020 u60 60) u63 63),Z6857,Z1341⟩,⟨Z1736,Z3759,Z1736,Z1736⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u44 Z1832 44),Z3868,(R u65 Z63 65)⟩,⟨(R u12 Z522 12),(R (R Z2238 u108 108) u111 111),(R (R Z4874 u72 72) u126 126),(R u12 Z522 12)⟩,⟨(R u93 Z1083 93),(R u124 (R u84 Z2669 84) 124),(R (R (R Z5743 u96 96) u112 112) u120 120),(R u93 Z1083 93)⟩,⟨Z1414,(R Z3180 u64 64),(R Z7235 u24 24),Z1414⟩⟩,⟨⟨(R u65 Z125 65),(R u109 Z1906 109),Z4422,(R u65 Z125 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u45 Z2335 45),(R (R Z5459 u96 96) u112 112),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1147,Z2779,(R (R Z5809 u112 112) u126 126),Z1147⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z3493,(R Z7510 u24 24),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z233 65),(R (R u103 Z2025 103) u111 111),(R Z4595 u106 106),(R u65 Z233 65)⟩,⟨Z927,(R u49 Z2526 49),(R Z5544 u106 106),Z927⟩,⟨(R u93 Z1281 93),(R u113 Z2927 113),(R Z6719 u24 24),(R u93 Z1281 93)⟩,⟨(R (R Z1629 u16 16) u64 64),Z3616,(R Z7662 u24 24),(R (R Z1629 u16 16) u64 64)⟩⟩,⟨⟨Z357,(R u109 Z2122 109),(R (R Z4808 u72 72) u112 112),Z357⟩,⟨(R u84 Z1032 84),(R u49 Z2589 49),(R Z5638 u112 112),(R u84 Z1032 84)⟩,⟨Z1354,(R u127 (R u124 Z3030 124) 127),(R Z6905 u24 24),Z1354⟩,⟨(R Z1759 u106 106),Z3767,(R Z1759 u106 106),(R Z1759 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11322 ok11322)
