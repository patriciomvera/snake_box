import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s38765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389566573) (lf 8781541966586139164680) (lf 57349)) (node (lf 86441664369572064459407374) (lf 109964250382408) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9076653869361651925142) (lf 9371954882630858309662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311374647496) (lf 666609718919331852) (lf 119311374647496) (lf 119311374647496))) (node (node (lf 4899020807) (lf 3522845) (lf 1108004265119367182) (lf 4899020807)) (node (lf 127004935774343) (lf 954868679756505152) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953575607) (lf 9371756731943835041836) (lf 12953575607) (lf 12953575607)) (node (lf 17114587295) (lf 138003206012948) (lf 17114587295) (lf 17114587295))) (node (node (lf 9961448981879765196806) (lf 3375445) (lf 7231952435987167510576) (lf 9961448981879765196806)) (node (lf 130304007577765) (lf 756691608480759824) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512009) (lf 7527172400960118521908) (lf 13490512009) (lf 13490512009)) (node (lf 16577847527) (lf 1130512369932877872) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136283269) (lf 810737552788455440) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 6715398554930970476572) (lf 12282405043) (lf 12282405043)) (node (lf 123158994157712) (lf 138551887888456) (lf 123158994157712) (lf 123158994157712)) (node (lf 16309182643) (lf 1099005862830047336) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1335443) (lf 9408965512754617893054) (lf 972858892767887372) (lf 1335443)) (node (lf 105563720745104) (lf 864785697394393132) (lf 105563720745104) (lf 105563720745104)) (node (lf 101717107974313) (lf 1008901985317683246) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056413) (lf 138003205947404) (lf 2056413) (lf 2056413))) (node (node (lf 1006739467) (lf 3260711) (lf 1108004265522020372) (lf 1006739467)) (node (lf 128105521160359) (lf 13422362691) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115624272048) (lf 112161729380396) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990885) (lf 1130511268676403222) (lf 1990885) (lf 1990885))) (node (node (lf 26939175854093) (lf 3408225) (lf 9076861030542101807152) (lf 26939175854093)) (node (lf 61026049777679) (lf 7379481334988652527632) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679563) (lf 139650057355316) (lf 1679563) (lf 1679563)) (node (lf 128108407095464) (lf 118759605100600) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 47830836371475) (lf 734173611149213724) (lf 47830836371475) (lf 47830836371475)) (node (lf 93091568025198314593337380) (lf 7822338307344378200092) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530437) (lf 9371954912317672259668) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664330421) (lf 1130538762775740532) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 9076861010750892507148) (lf 13221568645)) (node (lf 55528894341157) (lf 918841538044854318) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564851) (lf 1135012670488936512) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 792711607997562894) (lf 6510321693) (lf 6510321693))) (node (node (lf 81000834017446539126980612) (lf 3506485) (lf 972885281718435862) (lf 81000834017446539126980612)) (node (lf 8560118009301034123400) (lf 14228676692) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 125907571875973) (lf 100067235512366) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258181) (lf 882795697320525860) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731940489) (lf 3162479) (lf 1071975471724216388) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 7527172381168909221904) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906480325) (lf 139650191573046) (lf 15906480325) (lf 15906480325)) (node (lf 139104127639725) (lf 1062957274601717828) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3825393673) (lf 1008895937198424092) (lf 3825393673) (lf 3825393673)) (node (lf 1098979476296319124) (lf 783718704742776862) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834406036) (lf 698136016694919176) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310421687) (lf 8707529810309797806088) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2617434119) (lf 3244303) (lf 8560081961807954444302) (lf 2617434119)) (node (lf 8412490009117514285188) (lf 1135006073083625524) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094074909) (lf 14362673238) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 1130538755930636302) (lf 16980353181) (lf 16980353181))) (node (node (lf 7527046280383705464964) (lf 3227973) (lf 1044953871812460580) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 1135030262339436640) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512007) (lf 117659421818926) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 1130512369261789222) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161207443) (lf 3375485) (lf 1108015265201700972) (lf 14161207443)) (node (lf 106114751783085) (lf 6641539521041959993372) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040681671) (lf 9371954901322555981888) (lf 16040681671) (lf 16040681671)) (node (lf 17114718443) (lf 1130537660177088582) (lf 17114718443) (lf 17114718443))) (node (node (lf 1286173) (lf 954870333990141982) (lf 1286173) (lf 1286173)) (node (lf 93696104730989123407757334) (lf 9371765731446508404766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 891797947497889800) (lf 118211661586583) (lf 118211661586583)) (node (lf 974905) (lf 8560036922513145774088) (lf 974905) (lf 974905))))) (node (node (node (node (lf 1106053) (lf 139105000128748) (lf 1071975467697684488) (lf 1106053)) (node (lf 12819095695) (lf 123156577386563) (lf 12819095695) (lf 12819095695)) (node (lf 1515577) (lf 783720904437121068) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 1130493675819008012) (lf 761939) (lf 761939))) (node (node (lf 92918464454791) (lf 3473695) (lf 9076897040647423164430) (lf 92918464454791)) (node (lf 8486322024707362447522) (lf 1008911876090257472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819292335) (lf 9371765739143089799212) (lf 12819292335) (lf 12819292335)) (node (lf 15101305049) (lf 1071941933398343700) (lf 15101305049) (lf 15101305049))) (node (node (lf 10671497359) (lf 3539285) (lf 9076626843361478115376) (lf 10671497359)) (node (lf 1062946280693907620) (lf 8264852992934283558928) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15638012101) (lf 9298059832039456702516) (lf 15638012101) (lf 15638012101)) (node (lf 16577781927) (lf 1130531061630828592) (lf 16577781927) (lf 16577781927))) (node (node (lf 954862087049461892) (lf 900799095143424016) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16308953267) (lf 7379508363183486566428) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 116561923440716) (lf 14430150867) (lf 14430150867)) (node (lf 7852679221) (lf 1071986464089030764) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 872488965) (lf 1040481) (lf 9002749775282748817420) (lf 872488965)) (node (lf 123158188507280) (lf 918841537910636588) (lf 123158188507280) (lf 123158188507280)) (node (lf 101717040857256) (lf 954862088324022324) (lf 101717040857256) (lf 101717040857256)) (node (lf 2056415) (lf 1130533258238197772) (lf 2056415) (lf 2056415))) (node (node (lf 11476787339) (lf 3391789) (lf 972867689532129302) (lf 11476787339)) (node (lf 128104984289445) (lf 954875276826345507) (lf 128104984289445) (lf 128104984289445)) (node (lf 680003) (lf 117659287601196) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 138003206029334) (lf 1990887) (lf 1990887))) (node (node (lf 1224988445433233416) (lf 3195235) (lf 8707755016679445807160) (lf 1224988445433233416)) (node (lf 91277957943850287122169870) (lf 95667175669776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663115) (lf 109963377180726) (lf 1663115) (lf 1663115)) (node (lf 15906726091) (lf 1062950677531951160) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782145171) (lf 878296495806578716) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973740197) (lf 9371864809538799108124) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 9298167937122211463254) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513849524) (lf 5460875831733246869512) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 8559955861018387841038) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 11678277678) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1466539) (lf 963880282695057480) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 1130511268139532302) (lf 8389369933) (lf 8389369933))) (node (node (lf 112710479093899) (lf 3359035) (lf 1108004265656238102) (lf 112710479093899)) (node (lf 3154468875) (lf 1144030864524427348) (lf 3154468875) (lf 3154468875)) (node (lf 8412634141899923931268) (lf 8265006131814288850990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 1044925283906158628) (lf 7852564549) (lf 7852564549))) (node (node (lf 11879456909) (lf 3342703) (lf 9076861041537218084932) (lf 11879456909)) (node (lf 8781505959233624260750) (lf 109960827043856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906480269) (lf 9298059838636526469184) (lf 15906480269) (lf 15906480269)) (node (lf 130307497500845) (lf 1098986071620747332) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 153935386165268) (lf 10469531676) (lf 153935386165268) (lf 153935386165268)) (node (lf 31339772796967) (lf 7379472335485979164702) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 698140414741495816) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 7305586267904576503816) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10134560903) (lf 3522833) (lf 972878684111699982) (lf 10134560903)) (node (lf 30239724199943) (lf 900827140072210486) (lf 30239724199943) (lf 30239724199943)) (node (lf 8389107741) (lf 17047027838) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 747682760227078164) (lf 6510338079) (lf 6510338079))) (node (node (lf 1171471) (lf 3211591) (lf 6789194543922755797030) (lf 1171471)) (node (lf 90671650296583557193433100) (lf 1144037459110920259) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15503777927) (lf 138550143057966) (lf 15503777927) (lf 15503777927)) (node (lf 7047274567) (lf 1130531060959739942) (lf 7047274567) (lf 7047274567))) (node (node (lf 29139004465171) (lf 3539325) (lf 9076870070726705397868) (lf 29139004465171)) (node (lf 106114751783057) (lf 86871887822876) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040648847) (lf 7822338331533634011208) (lf 16040648847) (lf 16040648847)) (node (lf 140203773452463) (lf 138004280311912) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10478164998020038606868) (lf 13087522846) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 135802505339063) (lf 7527172388865490616350) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571270) (lf 1044920334828765192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852597305) (lf 7305703361494888349704) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 9076861008551869251592) (lf 1597573)) (node (lf 15100797085) (lf 139649252352126) (lf 15100797085) (lf 15100797085)) (node (lf 4362543159) (lf 954857690277511212) (lf 4362543159) (lf 4362543159)) (node (lf 1007711) (lf 792710508485935116) (lf 1007711) (lf 1007711))) (node (node (lf 110512261177481) (lf 3195173) (lf 6789194534027151147028) (lf 110512261177481)) (node (lf 97318121824421) (lf 13087801408) (lf 97318121824421) (lf 97318121824421)) (node (lf 17114325167) (lf 7822320301741961707564) (lf 17114325167) (lf 17114325167)) (node (lf 876645) (lf 738675561106538518) (lf 876645) (lf 876645))) (node (node (lf 11745222795) (lf 3473751) (lf 972886382974910512) (lf 11745222795)) (node (lf 1433647) (lf 900812294115098640) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 8265096207105371308084) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621353597059760200) (lf 1098975076504469552) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 2080563219) (lf 1008895936393117712) (lf 2080563219) (lf 2080563219)) (node (lf 31339638579237) (lf 7896026204447548293148) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929188018558074372242) (lf 123158993305676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852433461) (lf 1108015258624950299) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483134469) (lf 1024065) (lf 972878683977482252) (lf 2483134469)) (node (lf 352291) (lf 11544059948) (lf 352291) (lf 352291)) (node (lf 499763) (lf 900819992307105846) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 1107970729880502284) (lf 1728667) (lf 1728667))) (node (node (lf 42333143932939) (lf 3457327) (lf 972868789043773462) (lf 42333143932939)) (node (lf 101716705222793) (lf 13691805772) (lf 101716705222793) (lf 101716705222793)) (node (lf 1728707) (lf 139649520484396) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1071941933532561430) (lf 1925315) (lf 1925315))) (node (node (lf 9731956877) (lf 3211625) (lf 1108004267937939512) (lf 9731956877)) (node (lf 97318524510351) (lf 7822230214356251344912) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249052438445024641036) (lf 116560447045686) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9224444023324234301610) (lf 1130537659237564472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 819742003734659206) (lf 819740898585133084) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 134702322573477) (lf 117658213859356) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771141) (lf 139653010145376) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 8781289765007005958152) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 3227913) (lf 6493992582353198022670) (lf 1105927)) (node (lf 99517145063557) (lf 819754099167117364) (lf 99517145063557) (lf 99517145063557)) (node (lf 2056363) (lf 1144024267790205000) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 138003205963790) (lf 15101305037) (lf 15101305037))) (node (node (lf 112710479126669) (lf 3350935) (lf 9002803831672416895012) (lf 112710479126669)) (node (lf 15772000427) (lf 14362001475) (lf 15772000427) (lf 15772000427)) (node (lf 56630687899719) (lf 7527172397661583638574) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443580645) (lf 1098968479434702884) (lf 16443580645) (lf 16443580645))) (node (node (lf 1450129) (lf 3277175) (lf 1098997069622706246) (lf 1450129)) (node (lf 35737416622097) (lf 9371864802941729341456) (lf 35737416622097) (lf 35737416622097)) (node (lf 1958091) (lf 112163071557696) (lf 1958091) (lf 1958091)) (node (lf 1067481769849749676) (lf 138003206422598) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269787) (lf 1144003926019784732) (lf 1269787) (lf 1269787)) (node (lf 30239992635415) (lf 95668115193886) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672278) (lf 747682759421771784) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1144050111280234678) (lf 6789140484234552836104) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 11208351879) (lf 3408153) (lf 972885281181564942) (lf 11208351879)) (node (lf 10847144907794593103878) (lf 1008906378532118582) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592287) (lf 8264925065921484406828) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 1130500273425743892) (lf 15101321431) (lf 15101321431))) (node (node (lf 25839664226311) (lf 3375433) (lf 972878685722312742) (lf 25839664226311)) (node (lf 90673421238059478307602444) (lf 17046986878) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 40136939708425) (lf 7896026217641687826484) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 1130537658029604902) (lf 7449927719) (lf 7449927719))) (node (node (lf 5704687637) (lf 107214463729699) (lf 5704687637) (lf 5704687637)) (node (lf 106114751733905) (lf 1008898685977493532) (lf 106114751733905) (lf 106114751733905)) (node (lf 1679505) (lf 9371864833728054919240) (lf 1679505) (lf 1679505)) (node (lf 1990771) (lf 138004682965102) (lf 1990771) (lf 1990771))) (node (node (lf 14832345237) (lf 94569275613228) (lf 14832345237) (lf 14832345237)) (node (lf 100617327796375) (lf 112160789856286) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 1071941932593037320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 7231952413996934955016) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1597575) (lf 1148555360443678942) (lf 6124985642184786214924) (lf 1597575)) (node (lf 12953297041) (lf 878297596391964716) (lf 12953297041) (lf 12953297041)) (node (lf 4362543157) (lf 819750800967778350) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 882790748511567884) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 900812293645844612) (lf 3326245) (lf 9002893894868871446548) (lf 900812293645844612)) (node (lf 101716705222823) (lf 918844288233209928) (lf 101716705222823) (lf 101716705222823)) (node (lf 11806208975238779568176) (lf 9298059827641410191404) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843811) (lf 1130500273559961622) (lf 843811) (lf 843811))) (node (node (lf 11745353871) (lf 3440987) (lf 1062968271127281712) (lf 11745353871)) (node (lf 61026184060967) (lf 6420241635954756255760) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906121) (lf 123157382692916) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108541542568) (lf 882806692436803640) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3691241495) (lf 13087408144) (lf 3691241495) (lf 3691241495)) (node (lf 64325255864357) (lf 105563585773596) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544200348022960848916) (lf 9372081008709192351820) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664576181) (lf 1099009161364930670) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630814725) (lf 3162371) (lf 1044953870201847820) (lf 4630814725)) (node (lf 1400995) (lf 810743601377476654) (lf 1400995) (lf 1400995)) (node (lf 516139) (lf 900825489865244736) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 738675560569667598) (lf 1810525) (lf 1810525))) (node (node (lf 42334217707533) (lf 3244337) (lf 9002803823975835500566) (lf 42334217707533)) (node (lf 6789194545579406164104) (lf 1008922871206674499) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681079912863791333380) (lf 7379517380278345973806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 747687708499165220) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731956873) (lf 3178861) (lf 8560181070686570725444) (lf 9731956873)) (node (lf 131403519221903) (lf 8264961079325340647440) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758980293) (lf 123157516910646) (lf 13758980293) (lf 13758980293)) (node (lf 13429720636300764741676) (lf 118760410406980) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 963870386419851398) (lf 918841536836894748) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 134702591025301) (lf 138548935098396) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 107762542403652) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975260759) (lf 6493920521460625080328) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4764803079) (lf 3195149) (lf 6789194530728616263694) (lf 4764803079)) (node (lf 125906229502117) (lf 1008905279020490804) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575917) (lf 1144026466813460556) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 1071941932995690510) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552835717) (lf 3473729) (lf 8707691955289546227748) (lf 112711552835717)) (node (lf 1417261) (lf 15033172003) (lf 1417261) (lf 1417261)) (node (lf 12027736542807803314182) (lf 112161863598126) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676933) (lf 1130504672680280102) (lf 15906676933) (lf 15906676933))) (node (node (lf 10134659219) (lf 3424633) (lf 1071984269159415912) (lf 10134659219)) (node (lf 1369121227842879504) (lf 9371954874934276915216) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1630351) (lf 117660629778496) (lf 1630351) (lf 1630351)) (node (lf 1957999) (lf 1130533262130511942) (lf 1957999) (lf 1957999))) (node (node (lf 1286299) (lf 774708756708950046) (lf 1286299) (lf 1286299)) (node (lf 93694038668630720082395158) (lf 7379517371482252951582) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 828747552714588168) (lf 135804250415303) (lf 135804250415303)) (node (lf 974965) (lf 9002749773083725561864) (lf 974965) (lf 974965)))) (node (node (node (lf 13356032135) (lf 3391773) (lf 1044953870336065550) (lf 13356032135)) (node (lf 96218610196615) (lf 1144021519950659638) (lf 96218610196615) (lf 96218610196615)) (node (lf 8523341879) (lf 7822230229749414133804) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 1130511268542185492) (lf 17114587351) (lf 17114587351))) (node (node (lf 81604190059559036492267526) (lf 3375437) (lf 1044953871946678310) (lf 81604190059559036492267526)) (node (lf 95119232770189) (lf 1144052852273938499) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 7822284277342989189172) (lf 13490512069) (lf 13490512069)) (node (lf 16040927463) (lf 1130504673351368752) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108525670547) (lf 92369916657680) (lf 117108525670547) (lf 117108525670547)) (node (lf 864788446778294416) (lf 7379472334386467536924) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 15101173961) (lf 8265105225299742343240) (lf 15101173961) (lf 15101173961)) (node (lf 16443662547) (lf 1062977065811017832) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551816850382935736334) (lf 95668787241006) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 135802505322663) (lf 117658348077086) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509769) (lf 1107970729612066824) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089211) (lf 9002839845076273135624) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 90117) (lf 8389501021) (lf 9002902895471056437256) (lf 90117)) (node (lf 10671546511) (lf 112161461657676) (lf 10671546511) (lf 10671546511)) (node (lf 9076626847213796245654) (lf 138549069316126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687688) (lf 1130484879725854732) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 1140924421) (lf 3359007) (lf 9003056021156922195982) (lf 1140924421)) (node (lf 100617059360903) (lf 963875884313002048) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575599) (lf 7527091331768779194412) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 1044920335634071572) (lf 1843297) (lf 1843297))) (node (node (lf 96216999387275) (lf 3391829) (lf 972878686393401392) (lf 96216999387275)) (node (lf 130304007577741) (lf 6420178585559972954128) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906183) (lf 7822320306140008218676) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911047) (lf 118759068229680) (lf 16040911047) (lf 16040911047))) (node (node (lf 810733704834072708) (lf 819744752043212816) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170899) (lf 7822203199355556839452) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 139651399532616) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1130537662458789992) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597587) (lf 1040509) (lf 9002677717688710758412) (lf 1597587)) (node (lf 123155906789520) (lf 900827139401121836) (lf 123155906789520) (lf 123155906789520)) (node (lf 106115288719529) (lf 11678318638) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810587) (lf 1044920335097200652) (lf 1810587) (lf 1810587))) (node (node (lf 9597722763) (lf 3309863) (lf 9003074038853966594068) (lf 9597722763)) (node (lf 128104447402121) (lf 13423370312) (lf 128104447402121) (lf 128104447402121)) (node (lf 565315) (lf 9298077842039919706156) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 891797948437413910) (lf 1876163) (lf 1876163))) (node (node (lf 26939175854089) (lf 3473761) (lf 972885284000137272) (lf 26939175854089)) (node (lf 91276186993368266130636814) (lf 7527055287578597376016) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772262603) (lf 9372080995515052818484) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 138003206307896) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832447049751) (lf 711654507528044572) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337364) (lf 8265060165114212745244) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771155) (lf 138552693194836) (lf 134704738771155) (lf 134704738771155)) (node (lf 134705544077493) (lf 6789032397843495747592) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10000375941) (lf 3326211) (lf 9003083041655174840332) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 954858789453594670) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564843) (lf 1144019869743693888) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 828747553117241358) (lf 6241820749) (lf 6241820749))) (node (node (lf 95117487743115) (lf 3359031) (lf 972886381230080022) (lf 95117487743115)) (node (lf 8560118009301034107016) (lf 1135023665269669972) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 125908377247941) (lf 9297978763947629002798) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 891802896575283236) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731940489) (lf 3244399) (lf 1098997069488488516) (lf 9731940489)) (node (lf 8781442908838841073806) (lf 7822320286348798918672) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758931085) (lf 9372080996614564446262) (lf 13758931085) (lf 13758931085)) (node (lf 130307900154029) (lf 1130533261996294212) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825377289) (lf 1008892084880957468) (lf 3825377289) (lf 3825377289)) (node (lf 1098977826827436180) (lf 918826693564137502) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9002984002601856041108) (lf 1130481580922486792) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805995245751) (lf 8781316786604770230280) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4764917767) (lf 3375377) (lf 8707655914397899292686) (lf 4764917767)) (node (lf 8412526037914533249156) (lf 1144013272338382900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8389107765) (lf 15033761888) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 698140415546802196) (lf 1826911) (lf 1826911))) (node (node (lf 7527046286980976582794) (lf 3293509) (lf 1071975469576732708) (lf 7527046286980976582794)) (node (lf 59926672416805) (lf 1135030259721961539) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023060679) (lf 123156980039726) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 118758397141030) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 1108016364713328750) (lf 7748434236364146507923)) (node (lf 97318524526737) (lf 6715326497336932417564) (lf 97318524526737) (lf 97318524526737)) (node (lf 13624729743) (lf 138551351017536) (lf 13624729743) (lf 13624729743)) (node (lf 140203773485231) (lf 1107994370387132486) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 51129237020685) (lf 1008893184392585246) (lf 51129237020685) (lf 51129237020685)) (node (lf 101717107957927) (lf 8265006123018195828766) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164759) (lf 1130512367248523272) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986815033) (lf 9002758780282980319240) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1138821) (lf 139105000128732) (lf 1098997065461956616) (lf 1138821)) (node (lf 8191210140077751713934) (lf 1376419) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35737953558581) (lf 810742502201393196) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 747682759690207244) (lf 761931) (lf 761931))) (node (node (lf 110512261111943) (lf 3490079) (lf 972859992816402452) (lf 110512261111943)) (node (lf 8486285992611741450374) (lf 1008913531800387648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819292319) (lf 8265006130714777223212) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 1098963531162615828) (lf 1843421) (lf 1843421))) (node (node (lf 11745239183) (lf 3359063) (lf 7305793455477668479024) (lf 11745239183)) (node (lf 1062946280693907596) (lf 86871082516496) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13490495625) (lf 9371846808334429126708) (lf 13490495625) (lf 13490495625)) (node (lf 15503777959) (lf 1062946279485440048) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822230220957683957892) (lf 918813493921603600) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16308920467) (lf 7822230220953321111580) (lf 16308920467) (lf 16308920467)) (node (lf 16309199059) (lf 9298113888429124780108) (lf 16309199059) (lf 16309199059)) (node (lf 8389566549) (lf 1130534364192292972) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1409359877) (lf 1040449) (lf 6789194529629104635916) (lf 1409359877)) (node (lf 123158188490896) (lf 954857689941966892) (lf 123158188490896) (lf 123158188490896)) (node (lf 105565532897448) (lf 1008905283852566580) (lf 105565532897448) (lf 105565532897448)) (node (lf 1826971) (lf 1071941932861472780) (lf 1826971) (lf 1826971))) (node (node (lf 7453250302387237781643) (lf 3457325) (lf 6494001593950499291158) (lf 7453250302387237781643)) (node (lf 101716168319113) (lf 954875276826345539) (lf 101716168319113) (lf 101716168319113)) (node (lf 1614019) (lf 123156845821996) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1044920335768289302) (lf 1892547) (lf 1892547))) (node (node (lf 1225005488064806924) (lf 3309923) (lf 1044953873154637880) (lf 1225005488064806924)) (node (lf 91277957943850287122137102) (lf 9297942718657935556624) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 7822338321638029361206) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 1130533261190987832) (lf 15906726059) (lf 15906726059))) (node (node (lf 118208171532423) (lf 878297595318222876) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973740181) (lf 8265096193911231774748) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510599237829) (lf 138552827412566) (lf 121510599237829) (lf 121510599237829)) (node (lf 1103514964915290292) (lf 6051171642093026263048) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 6493929531958414721038) (lf 13221666949)) (node (lf 99517413531813) (lf 11677491246) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466523) (lf 1008916278968844360) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 891797947900542990) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552835723) (lf 3391803) (lf 9076861016248450646038) (lf 112711552835723)) (node (lf 7181033515) (lf 1144030862041055299) (lf 7181033515) (lf 7181033515)) (node (lf 8412670170696942895236) (lf 105564793733166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 1062939682415673380) (lf 7852564517) (lf 7852564517))) (node (node (lf 11879456905) (lf 3482023) (lf 1044953874094161990) (lf 11879456905)) (node (lf 1450033) (lf 9298059812248247402512) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 9371846814931498893376) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 1130537660042870852) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1261038683465875464) (lf 13087506460) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 31339772698647) (lf 7527046288075924013086) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 1130485978969063432) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805189939383) (lf 972859992011096072) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11208302727) (lf 3358995) (lf 8560117990604973473806) (lf 11208302727)) (node (lf 56628540203047) (lf 954863187500105782) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564735) (lf 6641611587432091074604) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 1130494775867523092) (lf 8523604055) (lf 8523604055))) (node (node (lf 17043571204107) (lf 3227975) (lf 972874287675736102) (lf 17043571204107)) (node (lf 90673421238059478307651620) (lf 16912769148) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466154191170060422) (lf 139649654702126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 1062940781927301158) (lf 7047274535) (lf 7047274535))) (node (node (lf 46731190509587) (lf 3383707) (lf 9076897092324469669996) (lf 46731190509587)) (node (lf 106114751766697) (lf 774711505353801756) (lf 106114751766697) (lf 106114751766697)) (node (lf 1071978770662473870) (lf 7896125307828606435400) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040911023) (lf 129756868862060) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478164998020038606860) (lf 1134996726899245086) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101717107859607) (lf 7822320294045380313118) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1130531058946473992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 860217) (lf 972874285662470152) (lf 860217) (lf 860217))))) (node (node (node (node (lf 1138823) (lf 8523800687) (lf 9003083039456151584776) (lf 1138823)) (node (lf 12953313425) (lf 783720896249823267) (lf 12953313425) (lf 12953313425)) (node (lf 4362543159) (lf 1008900885806055468) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 1130500272888872972) (lf 680011) (lf 680011))) (node (node (lf 756683911430455428) (lf 3227941) (lf 9002803822876323872788) (lf 756683911430455428)) (node (lf 101716168335525) (lf 1135012670153392192) (lf 101716168335525) (lf 101716168335525)) (node (lf 17114325151) (lf 7896107278036934131756) (lf 17114325151) (lf 17114325151)) (node (lf 876647) (lf 747682760361295894) (lf 876647) (lf 876647))) (node (node (lf 96217938911367) (lf 3539287) (lf 8560181059691454447664) (lf 96217938911367)) (node (lf 26941189349415) (lf 963862688898400272) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638143177) (lf 116560312827956) (lf 15638143177) (lf 15638143177)) (node (lf 128108608430249) (lf 1130537658700693552) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3691175955) (lf 1008885487811190800) (lf 3691175955) (lf 3691175955)) (node (lf 29140480991253) (lf 100066027552796) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 9371954907919625748556) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 1108015261108060268) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630618117) (lf 8389402689) (lf 8707691942095406694412) (lf 4630618117)) (node (lf 417827) (lf 13087637548) (lf 417827) (lf 417827)) (node (lf 499755) (lf 918834390816620598) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 698139315632504846) (lf 2056395) (lf 2056395))) (node (node (lf 42334217674763) (lf 3506479) (lf 9076545764274534137878) (lf 42334217674763)) (node (lf 128105521225897) (lf 1135019264605519939) (lf 128105521225897) (lf 128105521225897)) (node (lf 1613893) (lf 7527082325669036064814) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1130534358420930582) (lf 1925283) (lf 1925283))) (node (node (lf 97316511015053) (lf 3228009) (lf 9003074058645175894072) (lf 97316511015053)) (node (lf 105015240155303) (lf 8264952072126085890064) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124496039062568972) (lf 9371900852629469298742) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941613) (lf 1130538758749208632) (lf 1941613) (lf 1941613))) (node (node (lf 963857191810515078) (lf 864780749122306076) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 134702322573461) (lf 9371909845535072895004) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307415701) (lf 9372081019704308629600) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800663) (lf 9002650693891923230728) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1006706695) (lf 3293449) (lf 8560027918612425900046) (lf 1006706695)) (node (lf 125906229469349) (lf 864790095440904244) (lf 125906229469349) (lf 125906229469349)) (node (lf 2056347) (lf 954875282463555660) (lf 2056347) (lf 2056347)) (node (lf 16980386013) (lf 1044920335231418382) (lf 16980386013) (lf 16980386013))) (node (node (lf 112711552868493) (lf 3375425) (lf 7231952429390097743908) (lf 112711552868493)) (node (lf 11745452171) (lf 1135024762163740739) (lf 11745452171) (lf 11745452171)) (node (lf 47833655336967) (lf 8265042160611307880494) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638241477) (lf 1107975678689460260) (lf 15638241477) (lf 15638241477))) (node (node (lf 1543675923) (lf 3309943) (lf 1108004268877463622) (lf 1543675923)) (node (lf 35737416605713) (lf 116557896908816) (lf 35737416605713) (lf 35737416605713)) (node (lf 1663119) (lf 116561118134336) (lf 1663119) (lf 1663119)) (node (lf 1135037413930401964) (lf 1044943975603830854) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 237595) (lf 1144000075715338268) (lf 237595) (lf 237595)) (node (lf 65424633258023) (lf 7379508364282998194206) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748167) (lf 1130494775062216712) (lf 119311441748167) (lf 119311441748167)) (node (lf 1112522164304265398) (lf 7305649318299359805448) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355835527) (lf 3424537) (lf 9002893891570336563214) (lf 13355835527)) (node (lf 10847144912192639614982) (lf 12215148598) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8523358271) (lf 95669054717996) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 828747553519894548) (lf 1843423) (lf 1843423))) (node (node (lf 25840603766799) (lf 3457353) (lf 8707691956389057855526) (lf 25840603766799)) (node (lf 97318390292645) (lf 17046683715) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259986953) (lf 8264961099116549947444) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 1107976778201088038) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004465157) (lf 734172510832263184) (lf 29139004465157) (lf 29139004465157)) (node (lf 797232803100295312) (lf 11275567132) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1843401) (lf 116561655005256) (lf 1843401) (lf 1843401)) (node (lf 7986913395) (lf 134154915373172) (lf 7986913395) (lf 7986913395))) (node (node (lf 14832345229) (lf 94569274826796) (lf 14832345229) (lf 14832345229)) (node (lf 135801968418983) (lf 9371864810638310735902) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 1130534357481406472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007731) (lf 7305739390291907379208) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1204363) (lf 1148555360443678910) (lf 6493920523659648335884) (lf 1204363)) (node (lf 15100780689) (lf 810742501865848876) (lf 15100780689) (lf 15100780689)) (node (lf 466997) (lf 900815594260594734) (lf 466997) (lf 466997)) (node (lf 1827037) (lf 891797947766325260) (lf 1827037) (lf 1827037))) (node (node (lf 900812294115631238) (lf 3162407) (lf 972886381095862292) (lf 900812294115631238)) (node (lf 97318121824393) (lf 963880284506996808) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953575609) (lf 9371846803936382615596) (lf 12953575609) (lf 12953575609)) (node (lf 106994141370981130044981282) (lf 828744803063103510) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6420178585566483398790) (lf 3473755) (lf 1071975470382039088) (lf 6420178585566483398790)) (node (lf 61026184060943) (lf 6715389541134645952528) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262138234951729288) (lf 9298167918430513791028) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1049465172316979368) (lf 1130511270958104632) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5838725143) (lf 1134996725959720976) (lf 5838725143) (lf 5838725143)) (node (lf 64325255864341) (lf 7527172387765978988572) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509879316) (lf 117661971955796) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 134706483601589) (lf 1130537662861443182) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 1062968268711362572) (lf 9463472261)) (node (lf 1466531) (lf 819750800632234030) (lf 1466531) (lf 1466531)) (node (lf 1007679) (lf 954868685393788992) (lf 1007679) (lf 1007679)) (node (lf 6510321749) (lf 747682759824424974) (lf 6510321749) (lf 6510321749))) (node (node (lf 42334217805837) (lf 3375413) (lf 9076590800270807924758) (lf 42334217805837)) (node (lf 8560118009301034123428) (lf 1008922877850550356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681115941660810297348) (lf 7527091332868290822190) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 792723704772952100) (lf 1876069) (lf 1876069))) (node (node (lf 11879456911) (lf 3195245) (lf 9002902928456405270596) (lf 11879456911)) (node (lf 131403384971407) (lf 100065222246416) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906480331) (lf 9298167919530025418806) (lf 15906480331) (lf 15906480331)) (node (lf 13429788191944845393964) (lf 138003206406212) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7896026205551422750854) (lf 954852741669879836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702322458773) (lf 139648446742556) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 130852286586990) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975031351) (lf 6789068426640514777096) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1543626759) (lf 3244301) (lf 7231916388498450808846) (lf 1543626759)) (node (lf 125906229436549) (lf 1008913530995081268) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362575901) (lf 1008922876038611028) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 1130534357884059662) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552966797) (lf 3547567) (lf 972885282657959972) (lf 112711552966797)) (node (lf 26941055131685) (lf 15033720928) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821732469624815622) (lf 8265096203806836424750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 882796796832153638) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013707411) (lf 3449251) (lf 1099005866923688040) (lf 12013707411)) (node (lf 1369129474381430800) (lf 138548129792016) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1958111) (lf 9298122889031309770816) (lf 1958111) (lf 1958111)) (node (lf 69826438291503) (lf 1071965573368102982) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302683) (lf 819744752982736926) (lf 1302683) (lf 1302683)) (node (lf 93696104730989123407855654) (lf 7527091324072197799966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 1130504670667014152) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913385) (lf 6789149491433807593480) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 7305658333200028598407) (lf 3440925) (lf 1062968268845580302) (lf 7305658333200028598407)) (node (lf 127005338443943) (lf 918839888039215168) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228243487) (lf 8264952087519248678956) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 891797948303196180) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961376916589078724614) (lf 3391821) (lf 1071975469710950438) (lf 9961376916589078724614)) (node (lf 130303739125925) (lf 6420169578360718196752) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125765) (lf 8265006135112823734324) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 882802294390292528) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626117) (lf 774708755769425936) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 7527046286976412385308) (lf 1466419) (lf 1466419)) (node (lf 13758963857) (lf 117661166649416) (lf 13758963857) (lf 13758963857)) (node (lf 16443662515) (lf 1130533264412213352) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960965571011592206) (lf 107214062026798) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 135801968320663) (lf 9371909846634584522782) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493385) (lf 1130538755527983112) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056435) (lf 972885280778911752) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 90119) (lf 114852565098911132447113276) (lf 1044953869933412360) (lf 90119)) (node (lf 12819095703) (lf 116559507521571) (lf 12819095703) (lf 12819095703)) (node (lf 9076653869361651826838) (lf 139648580960286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866671304) (lf 698140415009931276) (lf 123159866671304) (lf 123159866671304))) (node (node (lf 4899086345) (lf 3408159) (lf 9076861011850404134926) (lf 4899086345)) (node (lf 127005875364007) (lf 963875879145463872) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575583) (lf 8264961094718503436332) (lf 12953575583) (lf 12953575583)) (node (lf 193520556818524) (lf 1130531059751780372) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 9731956875) (lf 3424597) (lf 8707691961886615994416) (lf 9731956875)) (node (lf 130303739076749) (lf 6715326490739862650896) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125705) (lf 8265042163909842763828) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911015) (lf 138003206242352) (lf 16040911015) (lf 16040911015))) (node (node (lf 954848892909928580) (lf 819734301515366416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16308936883) (lf 8264925057125391384604) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 9372081006510169096264) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 1108013062084804712) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 8523849825) (lf 972859992279531532) (lf 7158066364012550996100)) (node (lf 123158188507292) (lf 918828887084204067) (lf 123158188507292) (lf 123158188507292)) (node (lf 106115288703145) (lf 1144009974139043886) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827027) (lf 1130531059214909452) (lf 1827027) (lf 1827027))) (node (node (lf 11476770955) (lf 3326247) (lf 9076861015148939018260) (lf 11476770955)) (node (lf 101716705222821) (lf 1135017065582231619) (lf 101716705222821) (lf 101716705222821)) (node (lf 581699) (lf 9371864818334892130348) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1130512368188047382) (lf 1876131) (lf 1876131))) (node (node (lf 26939175837705) (lf 3514795) (lf 8707746009480191049784) (lf 26939175837705)) (node (lf 91277957943850287122169894) (lf 7895990169053459496976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 8265006136212335362102) (lf 13758980235) (lf 13758980235)) (node (lf 7315742795) (lf 1044936279022436408) (lf 7315742795) (lf 7315742795))) (node (node (lf 84023517546408279781031942) (lf 92369916755996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93091568025196665124454420) (lf 112160655638556) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311307530389) (lf 139652204838996) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513980628) (lf 972854494452875272) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 9076897039547911536652) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 1008901984982138926) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564827) (lf 918844286421270600) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 1130504671069667342) (lf 8389369941) (lf 8389369941))) (node (node (lf 112709673787531) (lf 3408183) (lf 1044953870872936470) (lf 112709673787531)) (node (lf 1400875) (lf 1135023662652096579) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 9371765740242601426990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 1130512369127571492) (lf 7315693637) (lf 7315693637))) (node (node (lf 11879456909) (lf 3285391) (lf 1108004268743245892) (lf 11879456909)) (node (lf 8781505959783715651726) (lf 7896107262643771342864) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906611405) (lf 8265042170506912530496) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590605) (lf 1071964473856475204) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1261038683465875464) (lf 1008913529384468508) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1098979476296204436) (lf 11275583518) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9003002017000365523092) (lf 698139315229851656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310323415) (lf 9002677715489687502856) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4765048839) (lf 3408145) (lf 9002803819577788989454) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 864791194952532022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094009373) (lf 1144037461929738336) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 1130485979774369812) (lf 6510338135) (lf 6510338135))) (node (node (lf 7527046286980775231620) (lf 3342661) (lf 1108004266595762212) (lf 7527046286980775231620)) (node (lf 59926672416781) (lf 1135030264486920288) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503909063) (lf 9298167915131978907694) (lf 15503909063) (lf 15503909063)) (node (lf 7449944167) (lf 138003206160422) (lf 7449944167) (lf 7449944167))) (node (node (lf 1220629) (lf 3473789) (lf 1108019663248212084) (lf 1220629)) (node (lf 106114751783081) (lf 7526983236581629083676) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040681615) (lf 139650862661696) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 1130538759688732742) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478020865789331144716) (lf 10940039198) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105015777091751) (lf 105563719991326) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 118757658787848) (lf 135804653068487) (lf 135804653068487)) (node (lf 958569) (lf 6789194527430081380360) (lf 958569) (lf 958569))))) (node (node (node (node (lf 1204357) (lf 139105000063196) (lf 1108004264716713992) (lf 1204357)) (node (lf 10671595665) (lf 1597608) (lf 10671595665) (lf 10671595665)) (node (lf 3825655861) (lf 900814494748966956) (lf 3825655861) (lf 3825655861)) (node (lf 778323) (lf 1130494775330652172) (lf 778323) (lf 778323))) (node (node (lf 92918464454789) (lf 3522847) (lf 6493992585651732906004) (lf 92918464454789)) (node (lf 8486322021408760414342) (lf 12886237248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114325175) (lf 105564659515436) (lf 17114325175) (lf 17114325175)) (node (lf 1843417) (lf 1130537656821645332) (lf 1843417) (lf 1843417))) (node (node (lf 96217938911371) (lf 3408215) (lf 972885283463266352) (lf 96217938911371)) (node (lf 1062944631225090188) (lf 774711504548495376) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906181) (lf 7822338320538517733428) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 1130533260654116912) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 954862087519248516) (lf 918841536031588368) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8929043885775664726162) (lf 98966515908636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 9371900864724097204300) (lf 16309215443) (lf 16309215443)) (node (lf 8389566517) (lf 1099008061853302892) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2483101701) (lf 8523620417) (lf 972874285930905612) (lf 2483101701)) (node (lf 303139) (lf 963864889196724268) (lf 303139) (lf 303139)) (node (lf 105565532881064) (lf 12080971828) (lf 105565532881064) (lf 105565532881064)) (node (lf 1728715) (lf 1130534357749841932) (lf 1728715) (lf 1728715))) (node (node (lf 1155085) (lf 3506477) (lf 6789149499130388987926) (lf 1155085)) (node (lf 128105521160357) (lf 1008918473160097859) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630403) (lf 9371954890327439704108) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1130531059885998102) (lf 1892515) (lf 1892515))) (node (node (lf 1225005488064806920) (lf 3342691) (lf 1062968271664152632) (lf 1225005488064806920)) (node (lf 91277957943849737030778894) (lf 9371729694952907980816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 42336231399437) (lf 8265060179407863906358) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1071957876786708536) (lf 16040943819) (lf 16040943819))) (node (node (lf 118209782210711) (lf 810737553593761820) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702591025331) (lf 116558702215196) (lf 134702591025331) (lf 134702591025331)) (node (lf 134705007239381) (lf 139652339056726) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298262528114529304756) (lf 7305550239107557474312) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13221798021) (lf 3178761) (lf 6789077437138304417806) (lf 13221798021)) (node (lf 95119098552453) (lf 13087653934) (lf 95119098552453) (lf 95119098552453)) (node (lf 2056371) (lf 13423149128) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 1130512367651176462) (lf 8389369885) (lf 8389369885))) (node (node (lf 95117487743109) (lf 3440955) (lf 972868789983297572) (lf 95117487743109)) (node (lf 11745468587) (lf 1008923970718318659) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172895966150788) (lf 9298023799943902789678) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1130533259848810532) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187977) (lf 3277173) (lf 1062968272603676742) (lf 1187977)) (node (lf 35737416622125) (lf 9371846788543219826704) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 7822338327135587500096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598604) (lf 1130538759554515012) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 153935386165256) (lf 1134996726765027356) (lf 153935386165256) (lf 153935386165256)) (node (lf 65424767508519) (lf 94568603549726) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672326) (lf 738675560167014408) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1144050111280365782) (lf 9076473698983914684424) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13355786375) (lf 3162391) (lf 8707691943194918322190) (lf 13355786375)) (node (lf 10846928735012479320070) (lf 963877534855512118) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362592311) (lf 6715398563727063498796) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 792718756500865044) (lf 6376054815) (lf 6376054815))) (node (node (lf 25839664226315) (lf 3293511) (lf 9002803832771928522790) (lf 25839664226315)) (node (lf 90673421184014633310388236) (lf 16912449603) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 9372080992216517935150) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 1071947981182058534) (lf 7986864231) (lf 7986864231))) (node (node (lf 3557007381) (lf 3506559) (lf 3557007381) (lf 3557007381)) (node (lf 97318390276241) (lf 783718704608559132) (lf 97318390276241) (lf 97318390276241)) (node (lf 1679561) (lf 112163608428616) (lf 1679561) (lf 1679561)) (node (lf 17114718383) (lf 138004548747372) (lf 17114718383) (lf 17114718383))) (node (node (lf 85837127663780156267462668) (lf 1134993975838007326) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 135802102669479) (lf 109961766567966) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 1062934733338279944) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338862825528) (lf 8560081958509419560968) (lf 1693418338862825528) (lf 1693418338862825528))))) (node (node (node (node (lf 1204359) (lf 115457101795695841518534718) (lf 972855594232954892) (lf 1204359)) (node (lf 15100797073) (lf 783720904101576748) (lf 15100797073) (lf 15100797073)) (node (lf 466999) (lf 11544100908) (lf 466999) (lf 466999)) (node (lf 1007699) (lf 828747552983023628) (lf 1007699) (lf 1007699))) (node (node (lf 900799099506311300) (lf 3260709) (lf 972878684514353172) (lf 900799099506311300)) (node (lf 92919941079177) (lf 1135012667535679552) (lf 92919941079177) (lf 92919941079177)) (node (lf 1581121) (lf 8265042159511796252716) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 1130494776001740822) (lf 942183) (lf 942183))) (node (node (lf 10671480967) (lf 3359067) (lf 9002902917461288992816) (lf 10671480967)) (node (lf 26941189349391) (lf 1008898685172187152) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564270217) (lf 9298113875234985246772) (lf 14564270217) (lf 14564270217)) (node (lf 128108474212521) (lf 1107982275759226928) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5838659603) (lf 10939924496) (lf 5838659603) (lf 5838659603)) (node (lf 64324987412517) (lf 9371765730346996776988) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 138552156323916) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676543674628493180980) (lf 1108015258960576620) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 2483200005) (lf 794689) (lf 972885281047347212) (lf 2483200005)) (node (lf 1351843) (lf 1135001675037114412) (lf 1351843) (lf 1351843)) (node (lf 1007677) (lf 1008906383364194358) (lf 1007677) (lf 1007677)) (node (lf 1663131) (lf 698140415144149006) (lf 1663131) (lf 1663131))) (node (node (lf 24740957921293) (lf 3178801) (lf 6789194535126662774806) (lf 24740957921293)) (node (lf 128104984289417) (lf 1135019269370642508) (lf 128104984289417) (lf 128104984289417)) (node (lf 46734412161093) (lf 98967723868206) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 1130537656955863062) (lf 1990851) (lf 1990851))) (node (node (lf 9731956877) (lf 3309929) (lf 9076861034940148318264) (lf 9731956877)) (node (lf 97318524477583) (lf 98965710602256) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124504285601153036) (lf 8265105215404137693238) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792233005) (lf 891820488761327684) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870386419851410) (lf 864776894858919964) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101716973625493) (lf 123155772080156) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 139654889193596) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523800631) (lf 6051198663690790535176) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1543577607) (lf 3326217) (lf 6494001589552452780046) (lf 1543577607)) (node (lf 125905424130181) (lf 954862087988478004) (lf 125905424130181) (lf 125905424130181)) (node (lf 1126004372394033306) (lf 13691584588) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 15101304989) (lf 1130531059349127182) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293049477) (lf 3408193) (lf 7305739405685070168100) (lf 95118293049477)) (node (lf 15772016811) (lf 1144031964036055126) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504451858498) (lf 109962840309806) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241445) (lf 792724804284579878) (lf 15638241445) (lf 15638241445))) (node (node (lf 5570224147) (lf 3375481) (lf 9076861042636729712710) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 117657408552976) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1827015) (lf 9298113881832055013440) (lf 1827015) (lf 1827015)) (node (lf 9298226494919463764140) (lf 1130531063107223622) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 253979) (lf 1144021518205829148) (lf 253979) (lf 253979)) (node (lf 34638307581975) (lf 7896017198347805163550) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415315) (lf 792718755695558664) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050110474928310) (lf 972867688592605192) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 11208417415) (lf 3490073) (lf 972886380693209102) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 1135007172595253302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 7379508371979579588652) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 1130504671472320532) (lf 17114603743) (lf 17114603743))) (node (node (lf 25840603750411) (lf 3539273) (lf 972885282792177702) (lf 25840603750411)) (node (lf 97318390292621) (lf 17047249022) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 100067638165556) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 1130538757541249062) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801187861) (lf 702640711203520528) (lf 46732801187861) (lf 46732801187861)) (node (lf 864788446912544912) (lf 6420241642551826022428) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1646737) (lf 9298113886230101524552) (lf 1646737) (lf 1646737)) (node (lf 7986896947) (lf 138005085618292) (lf 7986896947) (lf 7986896947))) (node (node (lf 990878240020267148) (lf 107213927809068) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 135801968418967) (lf 116558836432926) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509781) (lf 1098963530357309448) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007723) (lf 972878683709046792) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1335435) (lf 1148555360443547838) (lf 6789068428839538032652) (lf 1335435)) (node (lf 15101075613) (lf 810742495423397932) (lf 15101075613) (lf 15101075613)) (node (lf 532537) (lf 918829992770109486) (lf 532537) (lf 532537)) (node (lf 1810643) (lf 1130512367516958732) (lf 1810643) (lf 1810643))) (node (node (lf 900812294115631236) (lf 3211559) (lf 1044953870738718740) (lf 900812294115631236)) (node (lf 128104984289447) (lf 1008916274136809539) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953575601) (lf 7822338316140471222316) (lf 12953575601) (lf 12953575601)) (node (lf 1892581) (lf 1130504671606538262) (lf 1892581) (lf 1892581))) (node (node (lf 1187857) (lf 3318163) (lf 1098997068146311216) (lf 1187857)) (node (lf 25841409253391) (lf 7379472327789397770256) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 9371954894725486215220) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 891813891691561016) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5838921751) (lf 1134986279256612880) (lf 5838921751) (lf 5838921751)) (node (lf 64324987297813) (lf 7822320292945868685340) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308434414017740820) (lf 123159530176596) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104664461525) (lf 1108016360619688046) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10000343173) (lf 3195139) (lf 1098997065730392076) (lf 10000343173)) (node (lf 1351717) (lf 864786796906020910) (lf 1351717) (lf 1351717)) (node (lf 417835) (lf 1008911880922333248) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 1130494775464869902) (lf 6510321741) (lf 6510321741))) (node (node (lf 80999653353768227677749252) (lf 3391797) (lf 972878684648570902) (lf 80999653353768227677749252)) (node (lf 8560081976655523119240) (lf 14228414548) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681115943859833552900) (lf 7896026214343152943150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 1130500274499485732) (lf 7315726437) (lf 7315726437))) (node (node (lf 1187983) (lf 3244397) (lf 1044953873959944260) (lf 1187983)) (node (lf 131403384938639) (lf 7379562399781945344016) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980237) (lf 9371954895824997842998) (lf 13758980237) (lf 13758980237)) (node (lf 13429788191944442740780) (lf 1044942876092203076) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1543675913) (lf 954848888547205148) (lf 1543675913) (lf 1543675913)) (node (lf 828761849185206420) (lf 9372080982320913285148) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9003002018649834406084) (lf 698134917183275016) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113039213249465437307715638) (lf 7305577260705321746440) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 2617368583) (lf 3162383) (lf 7305703364793423233038) (lf 2617368583)) (node (lf 6641602578041397330052) (lf 12080930868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8389140541) (lf 14228455508) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 1098963530759962638) (lf 16980353229) (lf 16980353229))) (node (node (lf 6346382602072256233604) (lf 3178821) (lf 972886382169604132) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 15033172035) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736550504384708614) (lf 116559910174766) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 1130511269750145062) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161191059) (lf 3187075) (lf 1108013066178445416) (lf 14161191059)) (node (lf 1369129474381414416) (lf 139647641436176) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1826959) (lf 123158187999296) (lf 1826959) (lf 1826959)) (node (lf 1648378493627318318) (lf 1130534361642156102) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1269907) (lf 864780749256523806) (lf 1269907) (lf 1269907)) (node (lf 93696104730989123407855638) (lf 8264961087021922041886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 882790748243132424) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913337) (lf 7305658325498614562824) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1122313) (lf 3473693) (lf 1071975468100337678) (lf 1122313)) (node (lf 100616656707719) (lf 918839882200670272) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523341871) (lf 98967589650476) (lf 8523341871) (lf 8523341871)) (node (lf 2089183) (lf 1130512368053829652) (lf 2089183) (lf 2089183))) (node (node (lf 9961448974183116652550) (lf 3457357) (lf 1108004266729979942) (lf 9961448974183116652550)) (node (lf 130303739125901) (lf 7379400270195359711248) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564270279) (lf 105565196386356) (lf 14564270279) (lf 14564270279)) (node (lf 15638257863) (lf 1130511270421233712) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525670533) (lf 878296495001272336) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421747) (lf 8264916049926136627228) (lf 3691421747) (lf 3691421747)) (node (lf 15101173905) (lf 9298122893429356281928) (lf 15101173905) (lf 15101173905)) (node (lf 16577880275) (lf 1071984265065775208) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960982613777399830) (lf 109962437656611) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7010591510958326464662) (lf 123155906297886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008925627905638600) (lf 698136016963354636) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2056427) (lf 972886380290555912) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139104664527069) (lf 1062968268442927112) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 123156577935456) (lf 14966579351) (lf 14966579351)) (node (lf 9076653868811560468630) (lf 9372080983420424912926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 738675560435449868) (lf 778333) (lf 778333))) (node (node (lf 9740205138888510980100) (lf 3440927) (lf 9003083042754686468110) (lf 9740205138888510980100)) (node (lf 6715398561535624495238) (lf 1008911880586788928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17114341567) (lf 100067101294636) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 1062934734143586324) (lf 1843423) (lf 1843423))) (node (node (lf 96217938927759) (lf 3490133) (lf 9002839867066505691184) (lf 96217938927759)) (node (lf 792728653582860428) (lf 7379409277394614468624) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564270277) (lf 109963242962996) (lf 14564270277) (lf 14564270277)) (node (lf 16577781959) (lf 1044931880975925296) (lf 16577781959) (lf 16577781959))) (node (node (lf 954862087519248530) (lf 864780748316999696) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12282388627) (lf 95667980976156) (lf 12282388627) (lf 12282388627)) (node (lf 5704933395) (lf 8265096220299510841420) (lf 5704933395) (lf 5704933395)) (node (lf 7852679253) (lf 1130538761970434152) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1089541) (lf 8523849793) (lf 972867688861040652) (lf 1089541)) (node (lf 1008911880251736208) (lf 918828892922937388) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 105565532897460) (lf 864790095776448564) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827019) (lf 1062934733606715404) (lf 1827019) (lf 1827019))) (node (node (lf 13624254603) (lf 3375405) (lf 6789140491931134230550) (lf 13624254603)) (node (lf 97318121808009) (lf 1144024269602144328) (lf 97318121808009) (lf 97318121808009)) (node (lf 614467) (lf 116559775957036) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 118757658902550) (lf 1925351) (lf 1925351))) (node (node (lf 10035244958226898321416) (lf 3162467) (lf 972886383511781432) (lf 10035244958226898321416)) (node (lf 91277957880799342247591950) (lf 8264925050528321617936) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1925323) (lf 105565330604086) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 1130531062167699512) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532435) (lf 774708756574732316) (lf 118208171532435) (lf 118208171532435)) (node (lf 93091568025198314593222676) (lf 9298077833243826683932) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319301) (lf 123159664394326) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513980596) (lf 8707493781512778776584) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 6789068429939049660430) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 1008901980485607470) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 2056383) (lf 954873083440300104) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 882790748645785614) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293049483) (lf 3424567) (lf 1062968269382451222) (lf 95118293049483)) (node (lf 3154485291) (lf 1135023667417153620) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 7527136368864564609070) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 118758262923300) (lf 7315693605) (lf 7315693605))) (node (node (lf 1187981) (lf 3309935) (lf 9076843027138708570180) (lf 1187981)) (node (lf 8781505959783715618958) (lf 8265042144118633463824) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832738445) (lf 109964048269376) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590573) (lf 1130534361507938372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 153933104447496) (lf 10940022812) (lf 153933104447496) (lf 153933104447496)) (node (lf 1499191) (lf 6715389548831227346974) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 1130484879457419272) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204310323383) (lf 6124994647185017716744) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 9597689991) (lf 3457297) (lf 9076590795872761413646) (lf 9597689991)) (node (lf 1368103) (lf 864791188510081078) (lf 1368103) (lf 1368103)) (node (lf 8389107757) (lf 16912810108) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 738675560972320788) (lf 8523620447) (lf 8523620447))) (node (node (lf 7527046286980976582788) (lf 3162439) (lf 9076861023945032040484) (lf 7527046286980976582788)) (node (lf 59926403915789) (lf 1144037461594194016) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036103) (lf 9371954891426951331886) (lf 14430036103) (lf 14430036103)) (node (lf 7986815079) (lf 1044926383417786406) (lf 7986815079) (lf 7986815079))) (node (node (lf 1946329107) (lf 3506557) (lf 9076861061328427384936) (lf 1946329107)) (node (lf 97318524493969) (lf 7895918118056491204636) (lf 97318524493969) (lf 97318524493969)) (node (lf 14966907023) (lf 9372081002112122585152) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 127557845606504) (lf 17114718439) (lf 17114718439))) (node (node (lf 10478164980977407000588) (lf 10603749406) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015777091735) (lf 9298023791147809767454) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 138003205914632) (lf 135804116066455) (lf 135804116066455)) (node (lf 958521) (lf 7231916385199915925512) (lf 958521) (lf 958521))))) (node (node (node (node (lf 1335429) (lf 1139548161054703836) (lf 9003074032256896827400) (lf 1335429)) (node (lf 12953313437) (lf 138549740724348) (lf 12953313437) (lf 12953313437)) (node (lf 3825655861) (lf 918828893258481708) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 792718755963994124) (lf 778315) (lf 778315))) (node (node (lf 110512261111941) (lf 3178789) (lf 9002749779680795328532) (lf 110512261111941)) (node (lf 8486322024707295297670) (lf 12885450816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819226783) (lf 7527172396562072010796) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 1130538756333289492) (lf 843877) (lf 843877))) (node (node (lf 10671480971) (lf 3424599) (lf 8560172052492199690288) (lf 10671480971)) (node (lf 1062946280693858444) (lf 783718703803252752) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119310502109321) (lf 112162266251316) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 1071953478740197424) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 963859940119330832) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 9297969746852769595420) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 117661435084876) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 1130537662727225452) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4630585349) (lf 1024097) (lf 9002803818478277361676) (lf 4630585349)) (node (lf 319523) (lf 1008900885470511148) (lf 319523) (lf 319523)) (node (lf 516157) (lf 864791195288076342) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 1098963530625744908) (lf 2056403) (lf 2056403))) (node (node (lf 15944059559947) (lf 3359023) (lf 7305658333195195957270) (lf 15944059559947)) (node (lf 128104447385737) (lf 13690830915) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663171) (lf 138550008840236) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1062934734277804054) (lf 1990891) (lf 1990891))) (node (node (lf 1225005488064790536) (lf 3178857) (lf 1098997068683182136) (lf 1225005488064790536)) (node (lf 97318524510375) (lf 7379508356586416799760) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551661581) (lf 112162400469046) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 1130534360702631992) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782145159) (lf 819744752848519196) (lf 118209782145159) (lf 118209782145159)) (node (lf 99517816152213) (lf 9298113862040845713436) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237781) (lf 138553498501216) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041811574325428) (lf 972855593964519432) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 7231862348606289805445) (lf 3211529) (lf 972859992413749262) (lf 7231862348606289805445)) (node (lf 125905692598437) (lf 1144009973803499566) (lf 125905692598437) (lf 125905692598437)) (node (lf 1400987) (lf 1135017068535447624) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 118757658837006) (lf 15101305045) (lf 15101305045))) (node (node (lf 95118293082253) (lf 3506491) (lf 972874287541518372) (lf 95118293082253)) (node (lf 11611234443) (lf 14362632278) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 9371810776238875213870) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1071946881670430756) (lf 15906709733) (lf 15906709733))) (node (node (lf 11879456905) (lf 3252619) (lf 1071975471858434118) (lf 11879456905)) (node (lf 26941189365777) (lf 112159850332176) (lf 26941189365777) (lf 26941189365777)) (node (lf 1663175) (lf 8265060184905422045248) (lf 1663175) (lf 1663175)) (node (lf 1135037413930598572) (lf 118760544624710) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 153935386148872) (lf 1134992876326379548) (lf 153935386148872) (lf 153935386148872)) (node (lf 65424767508503) (lf 7084333437505344225310) (lf 65424767508503) (lf 65424767508503)) (node (lf 12617996332616565440534) (lf 1130493675550572552) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1144050111280365750) (lf 6125057697579801018376) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 10134610055) (lf 3375385) (lf 9002839848374808018958) (lf 10134610055)) (node (lf 10847144912193109418018) (lf 1008906383028650038) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362592303) (lf 7527055302971760164908) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 792714906532446228) (lf 8523603999) (lf 8523603999))) (node (node (lf 17043571204103) (lf 3342663) (lf 9076590809066900946982) (lf 17043571204103)) (node (lf 90673421238059478307651596) (lf 16913031292) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 7084369478396991160372) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 1130534359494672422) (lf 7449927751) (lf 7449927751))) (node (node (lf 5704491029) (lf 3244417) (lf 5704491029) (lf 5704491029)) (node (lf 106114751766673) (lf 954855490448949276) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843405) (lf 9298077857433082495048) (lf 1843405) (lf 1843405)) (node (lf 1144045712696983726) (lf 130856380489838) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10537312397) (lf 1144003926154002462) (lf 10537312397) (lf 10537312397)) (node (lf 135802102669463) (lf 9298059819944828796958) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 1130533257969762312) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 9002803816279254106120) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1335431) (lf 140204310388959) (lf 6051198665889813790732) (lf 1335431)) (node (lf 15101075615) (lf 783720897659125804) (lf 15101075615) (lf 15101075615)) (node (lf 4362543157) (lf 1144008874627416108) (lf 4362543157) (lf 4362543157)) (node (lf 679963) (lf 1130504670935449612) (lf 679963) (lf 679963))) (node (node (lf 7379454313395251101828) (lf 3309861) (lf 972885281584218132) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 1144019869408149568) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362543153) (lf 109962706092076) (lf 4362543153) (lf 4362543153)) (node (lf 843843) (lf 792718756635082774) (lf 843843) (lf 843843))) (node (node (lf 11745222791) (lf 3391835) (lf 1044953872617766960) (lf 11745222791)) (node (lf 26941189316623) (lf 11275468816) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012041) (lf 117659824472116) (lf 15638012041) (lf 15638012041)) (node (lf 128108541542600) (lf 1130538758212337712) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2080563207) (lf 9664225296) (lf 2080563207) (lf 2080563207)) (node (lf 31339638464533) (lf 8265006121918684200988) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879364) (lf 139651667968076) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664576213) (lf 1130538762238869612) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630683653) (lf 1729451534465105984) (lf 972886380558991372) (lf 4630683653)) (node (lf 1368227) (lf 1144008874291871788) (lf 1368227) (lf 1368227)) (node (lf 516147) (lf 12215189558) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 1130485979371716622) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 42333143965709) (lf 3211569) (lf 972874286601994262) (lf 42333143965709)) (node (lf 128105521160329) (lf 1008922875703066708) (lf 128105521160329) (lf 128105521160329)) (node (lf 42336097181701) (lf 7084369475098456277038) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990819) (lf 1130538756467507222) (lf 1990819) (lf 1990819))) (node (node (lf 9731956873) (lf 3342697) (lf 972886384317087812) (lf 9731956873)) (node (lf 131403519221927) (lf 7379517363785671557136) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124504285601103884) (lf 117659958689846) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13429788191944845590572) (lf 1130512371275055172) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 963870385950048390) (lf 918820090991370268) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 134702591025317) (lf 9371954881531346681884) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 85221278965768) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986667575) (lf 6124985639985762959368) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617319431) (lf 3178765) (lf 972868788506902542) (lf 2617319431)) (node (lf 99517413499013) (lf 1008905283517022260) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575925) (lf 1135019267558703180) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1062934733740933134) (lf 14832804045) (lf 14832804045))) (node (node (lf 112710479093893) (lf 3440961) (lf 972878685588095012) (lf 112710479093893)) (node (lf 8633859947400709554314) (lf 1144031961552699459) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027664485213765386246) (lf 8265060175009817395246) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443613413) (lf 1130500274633703462) (lf 16443613413) (lf 16443613413))) (node (node (lf 82814444134824463330082835) (lf 3408249) (lf 1062977069904658536) (lf 82814444134824463330082835)) (node (lf 1369129474381430828) (lf 123154966773776) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1958087) (lf 8265105220901695832128) (lf 1958087) (lf 1958087)) (node (lf 1135037413527748780) (lf 1062958374113345606) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 221203) (lf 92369916772382) (lf 221203) (lf 221203)) (node (lf 65424633159703) (lf 98966650126366) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 1130500272620437512) (lf 122610110881991) (lf 122610110881991)) (node (lf 9372058511608756486326) (lf 8781388844198808289288) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13355901063) (lf 3375389) (lf 9002902898769591320590) (lf 13355901063)) (node (lf 100617059377319) (lf 1144014371850010678) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309023) (lf 7527082324569524437036) (lf 4228309023) (lf 4228309023)) (node (lf 1827031) (lf 882790749048438804) (lf 1827031) (lf 1827031))) (node (node (lf 25840603750407) (lf 3162443) (lf 972886382303821862) (lf 25840603750407)) (node (lf 130304007577771) (lf 1144052854756982908) (lf 130304007577771) (lf 130304007577771)) (node (lf 1477220814650114056) (lf 9371765743541136310324) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 6912794663) (lf 828759098861748272) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339626131) (lf 734173610343907344) (lf 99516339626131) (lf 99516339626131)) (node (lf 864788446912512144) (lf 6641602571436743295004) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1843345) (lf 9371900862525073948744) (lf 1843345) (lf 1843345)) (node (lf 16577896691) (lf 138005219836022) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302559) (lf 95668786282531) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 8265105202209998159902) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764553) (lf 1130537656016338952) (lf 119311441764553) (lf 119311441764553)) (node (lf 2072827) (lf 8707691939896383438856) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1597579) (lf 1148555359906676926) (lf 7305577262904345001996) (lf 1597579)) (node (lf 15101075601) (lf 819749701120606252) (lf 15101075601) (lf 15101075601)) (node (lf 106115288719541) (lf 963865989043896366) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 118757658820620) (lf 1810635) (lf 1810635))) (node (node (lf 1138699) (lf 3227943) (lf 1098997066267262996) (lf 1138699)) (node (lf 101716168335497) (lf 13423108168) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953526449) (lf 8265060173910305767468) (lf 12953526449) (lf 12953526449)) (node (lf 1925349) (lf 882790749182656534) (lf 1925349) (lf 1925349))) (node (node (lf 9346855575561) (lf 3375457) (lf 1108004267401068592) (lf 9346855575561)) (node (lf 34637770711055) (lf 94567664025616) (lf 34637770711055) (lf 34637770711055)) (node (lf 12175328511995280900106) (lf 138550545711156) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 128108541313192) (lf 1130512370469748792) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 30238650327059) (lf 1144003925214478352) (lf 30238650327059) (lf 30238650327059)) (node (lf 93089501971846011145191444) (lf 109961632350236) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308438262509764628) (lf 9298167936022699835476) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104664461493) (lf 1130538762373087342) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 1108004264985149452) (lf 11074084997)) (node (lf 29140078338053) (lf 864786790463569966) (lf 29140078338053) (lf 29140078338053)) (node (lf 94905178124558540946620442) (lf 12886278208) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389402717) (lf 792718756098211854) (lf 8389402717) (lf 8389402717))) (node (node (lf 81000833945388945089052676) (lf 3424565) (lf 9076626829067826954262) (lf 81000833945388945089052676)) (node (lf 8560118005452542083208) (lf 14227767363) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 117111478853765) (lf 8264961095818015064110) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 828752501791981604) (lf 7852597349) (lf 7852597349))) (node (node (lf 11879456911) (lf 3309933) (lf 1062968272469459012) (lf 11879456911)) (node (lf 7010555477762724118670) (lf 105562780467216) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832738501) (lf 138550679928886) (lf 14832738501) (lf 14832738501)) (node (lf 139104127639757) (lf 1130531062973005892) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3825393685) (lf 954870333855924252) (lf 3825393685) (lf 3825393685)) (node (lf 1098979476296319140) (lf 774711505488019486) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8117540287063797563540) (lf 1130480481410842632) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204310421719) (lf 972858892499451912) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4764852231) (lf 3211535) (lf 972874286065123342) (lf 4764852231)) (node (lf 8412526040113757855906) (lf 12080144436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4094074925) (lf 1008923975550238806) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 1130537656418992142) (lf 14832738461) (lf 14832738461))) (node (node (lf 7526974222789667537028) (lf 3195205) (lf 9002902910864219226148) (lf 7526974222789667537028)) (node (lf 33538393350181) (lf 15033983072) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430052551) (lf 8265105211006091182126) (lf 14430052551) (lf 14430052551)) (node (lf 16443547813) (lf 891803996086911014) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013723795) (lf 3219847) (lf 1099008065946943596) (lf 12013723795)) (node (lf 97318524526761) (lf 6346391615862070296604) (lf 97318524526761) (lf 97318524526761)) (node (lf 1958031) (lf 9298167925027583557696) (lf 1958031) (lf 1958031)) (node (lf 13503584176538450182190) (lf 1098987171132375110) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1269899) (lf 900806791724818462) (lf 1269899) (lf 1269899)) (node (lf 93696104703966975552176150) (lf 100066161770526) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164807) (lf 1130511267736879112) (lf 135804116164807) (lf 135804116164807)) (node (lf 974953) (lf 972868788104249352) (lf 974953) (lf 974953)))) (node (node (node (lf 1140924423) (lf 3490077) (lf 1098997065864609806) (lf 1140924423)) (node (lf 127005875314855) (lf 954868685058244672) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523341855) (lf 9297969755648862617644) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 118757658886164) (lf 1826975) (lf 1826975))) (node (node (lf 9961448981879765196810) (lf 3539277) (lf 9076861025044543668262) (lf 9961448981879765196810)) (node (lf 97318390243469) (lf 85771570872336) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012103) (lf 9298023803242437673012) (lf 15638012103) (lf 15638012103)) (node (lf 15638257831) (lf 891809493645049904) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136348821) (lf 783715955024183312) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 94568469331996) (lf 3557187603) (lf 3557187603)) (node (lf 15101141137) (lf 9298167929425630068808) (lf 15101141137) (lf 15101141137)) (node (lf 16577880243) (lf 1130534363923857512) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777399822) (lf 109962438402120) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9076653869361651925158) (lf 9298167906335885885470) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687700) (lf 698139315498287116) (lf 123159866687700) (lf 123159866687700)) (node (lf 2072701) (lf 8707754990291166740488) (lf 2072701) (lf 2072701)))))))
set_option maxRecDepth 524288 in
private def p38765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc252929b0b9623b43de891d12a54b8611b828ca5bf16ec1dc87aaa5bb23a492652db808605140f780a505ea037296cc22f00ae494637a9250a5af1c9c3a852d5894600bc25d52c789564b1a969c6f7246d4b4643c8884a59f0b5422a523ba476237a963c04b258d4b3611786f704e5482637f9208a597258c4908684a593125c1ad52c78a1a132a962c02b246d4b0e18b8270a58323b49558270a57f2344477924ca57b07bc95dc043103d4ae6158809aa56f002400c86dd0b62132a95ac009002a4ace2d98184a563002400a92af8b6a0ee40c452ad8fa21f4c380860aa557247445152a991ce2372953c6af0edd4a9626c9229125d4a8e18c8270a54321542f8c8d111de136226bc4a509ad17be2f786250be14a7e3bb86dd0d71143e36e85b10a1d45f6255917ca53b010c0f79258a50f0f5c943529b8de6172c26d5299840e49c2429c91d10a54a5e0348098880b1c1c03684ea8807100c2208404a52b1b4438e5221845a4882943c22f250d4a4e01f806d01314a460db81b5001a042404a528f913e21864a78860a51b176c275528b801a00240d85289801206ca943c6eb00c209ca942c2b70a32026a941c67709be17a28d9c0792365470624891c0837314243698716836b06e400a81b48f5f08d4022825c8f5305640c147578f5e1a843d447538eae1a7c3a9496592ca22ae4a588aaa5031e343c88d54a4ff0b1c194527d8dc2099293dc3fb07de0aea2d4c5a90c6d49e605180dca4ef1ddc3d352758eee1b743d3527389120ff2938c159036549be34e869f0edd49b63f59078974702e45d1493791a224da935c3b30305239e4ae88e709b10916116803105ce0912934c1590311499e0bf83c0a4cb028c08d526381460382930d19908aa1dfc1c647d58eee1eaa3e8c7d10d521f5292fc237051f1c241474537890614da463c95b118d4976184830f059e037a92dc7cf0f9a0fec2f552598146037a92bc1df03b2037a92ac58b0f05494e11c82cf004948de02c9236a4a30f34139524f802e1ae2926c6f709b3129426c524ba2ca1fa4898494d894a019426d489580ae019480147958d9609243ca8895128a2532924c38108a9491e3ee912aa48b113c1835243846e1c1435c5241924e213291fc067243d48f60438891912248ee4af884e9173253c45c52398e2209c4493892e916b257445a5237894a136404388e712ba213291ac2cd067d24164ad89048a1f12ac2878041099548ce35c87fb0efa18da918c50d0e2d48be37c8718a45b001c447895d1071256621f88d312d62322423c84712b148ae25184b889ab129426a522992ba239a913c22d0489489603480948ef31fec3bc522385ee11523bcc7790c6d48861cb86c3006a091a90fc2cd0152046a90ec7a11015207e0ac818481cf1a04249881e81c7038c00580e68f931fe433c87c91039486e0ea8477033207f290cc79d0f2e1ae2406c7f9090e19d440e87010ca6203439381868c1719d490b4537859a0d841a245338a66182c29b52178ff2121c40f52158ba2484e4878886a423208c6d8483f9aba36c44138dae831b197440641878fee202c40687770dae1ae204ec187001a063204dc09d0012026a41ec04b098d14f6003883f1079029e053853d01c121ce4ad8872a3f31a342ed91f8a41f1244410520d8da61312905c6d5052e1c6a904c23707d60a84146520790263142902c6c30489480e11b9202913312b444c520385320fac1465201891a206a8ffc5b50bfd16de2ec84ea8b4f169c2db8636a3fb08dc37f829d051547ee1fd91dca3f313f430151f7871211528fac38107fd47ce101811b003606ca8f8c159036d20863fc8820a3d312ac8f451ef895608d40268024a3db162431b51eb8d561a748f4c4cd0ada132a4a0c95d128115562a785550bc218da8f3ce5b1cb218da8f2d1df1261478e370804d0991238e48e88e2a3c3080c0d8801b0235477e4af8890a3bb1ddc3e948998bb613f4275484582b61152199c845113102ae0ef80aa865f0ccc1978454a3b3209465751cb8ab24762441d1cb1105476e3fc881ea3b3155c1a251d78ff20a3c382870910414756384828ca3a708dc14751d182be06c28e7c159036147363b681190689472e4b5891ea39305f40bc8024a38f1abc3d351c582320b341a251c3881212828e0c7f90cfa1db440f51bf846e1c2c14751bd91c2216e4a7885a927b253c49e51bb8eee1e924b7c94f12dd46e632991b78fee20328dac95f11bd46ce385828ca363247c485c96b121546be43c89209153258c454490f908e243a8d6c365094146ae471891d112d46a645f895b10f5206e3fc881aa34f1c9c3a751a5859a0d028d1c6fb0e2d46861668749049e0c228cfc6d10f4e1aa438b47218d3a1f3a38fc71f0d3a1c828cec84912cd466e38087cea33308e411d8454a32f0b3418551958fee1d2c407519391aa21e64b18878a323092c183518f8746235445ec9631179463625784b10c6d462e1be83a2a31316142cd51878b0a17428c2c381059a11528c1c1d30c9a07a2425c84b121617428c0c329087a0f728bfc37d07b945f636e84caa2f7223c493c95d113520ee41d89270d3522c64a588b0915f25ac45751798b1217028bbc8d322eb25ac441496d92da222e492888a9093212443f517383a602d40f59171825645be43c896310c945b6398844f0c6d) (ReplayFast.packedGroup 6 0x4e6e329880ea60f01849835399877216f29cbc64f0b7d4e560f7809ca72748a4926532b81c207cc99553918e4e25129c7c48109414e3636484baa71709cc95584daa713067426d5239a3ae227c3489238a70f08841b580dca70b1b048eb53838cfe4e06245820aa48f1bdc18b9246a6ff01049bec6d309914a4618b9290a6f71bec38e5379856a4d3a9bbc3cb26a54dd659b81a316894dce1c18162a6e31bec98d536f8d1e48aa9b6c2a30e354dae2dd917ca6d31a0410553678a4a02aa762cec31d8a18da9b2d3610d8200dc49891b509754cf602e933ca6c71bac13853618d821c429afc70309d54d4e9269317a5564b321adc49706b54bce02f929ea4d749ac92652c18db2132294fd24d0dee0c5c935529b86424a4607e928f04e149ae47788a504e1496e382828aa48f4c4413a523992861d72918c70b09d5488e37e84eaa43b1b5c9114161a31a0582902c70924b50a3614c828ca3e701bc9484795845a1e528b9c46522e547860219352a3af1bac91c51a18d7a1c4225cc4a3097145b637792c092a7018c4a9496b80de47824b1c06f23e5257e11b91d692bb1ff48b6495b89564d7a4a8c0532679252e02b92c2928b12ac94f492d80ca4bca495c4a5253524960329316923b056c935491b8fb6491a48cc22d2409245e3fb921c901b203430549078da648c20f4c1d303d107e60ea81f883ff07540ff48058fde2012124c22d0491090e1168242848f08b412341eb83a607aa0f6c1d303d907960e981e483cf074c0f344bd894612f2100c1d5040107f60ea81fc83f707540fd4275845e09d2136c22f04d9136e25284da84e308bc138426f845e09ba40ac7f11029236e1af91a089bb129426e488d91b62232440c8db110121a646d886891a324944834875924a21d2421c8d11085215646888549083247442048ed923a23b247ec94b11f923ce4a588f290cf252c43348bf92b622fa465c963119520e64b1883891f7258c47d48cd92d623320abc96b02ad230e4b588c2922b25144a8485992be216228fc95d0a3d001e4ae80068d3724b434d48f792561a6a30cc9190c31233e48d8618919b245430c48cb922e186228fc8f70a3d10fe467843e90d7233421f4839919610fa0abc86b02ad001e41c80069083210400348439086001a974c05f25d14b3603292cc880b12b4202527d846a49f292ac7fb24a909163638244a49b0194926418d8fee063241ec4ab10794836255920ca40701d4901489980ee2262905c6ff2415058e0ee81628f071fec3c142d784720b5a40cc7f9103120763fc881c851708dc1454289846e0a220fac1d903e9099611a826484c708d4131425f846a097a130c23504c10a1e11b8286898f12ac26344cd89561332398c7fd0e61202e3fb880a90131fdc40444eb895a13aa1c6c23b07191646258859084bb08d412e420b83b6082a407c7f7101d132625584c8898b12ac26251d580ea4752977c67d25dd4cbe383932ea41301d490451fd80e247f23e4c48d0f91039e3fc80e6a37f01e48df51e38956478a8cac65d23294d7e2a184c8a6bb16242f4535b8bce1c1c9acc3ef23b94d5e1d98454a6ab028407e535383de060c00d80dca6a3141425685d908094bc636c92f0a30b12248c2487f90fe10fc49288ce914b234445244b9806602e425c534f8296026a91cc22f063248e22f8c6e90be14d3638087270d71475611b83fb23a94d2e9528710a69318b42f951938b1219dc2f643e3846e0fb43848288851b08dc146828b07c60cba481c963120516e68c9849882c31de431b81610b2116a62dc85a8a68f08bc19082708977128c25d4273845e09ca983c22f0dd64c1a960c22f25d20c849605345823e021a147c075046e0fec14753438dd213629a0c003010d46ce11b91b2a67f044401252a3845e4a8a8d9c3eb23654cf637592c2a6771b043728710a673049404352cba596240a99bc6e925494b7e3bb86dd25bd4cd63948636a6670bf422a493790aa24dc3885331926e2152977c76d241d17962f292eea51b01dc94645a58b4a18da2b3c5670c6d4cbe25680770bce13aa996c495044124ee4af893aa657148431b494f82964ae242ec95d10b9250e4a78942a5f30b94362852f25f14ca644d835886b708bc1ad5327807a02624a4c75d114a23444a452c78da64b1a992c20303654c8e09b8094a64319f48c652c78b664b1a464c96b119210fa98fc6a10e2d4c764008ca2a58708bc961531b8eee1f3298cc6cf25ad4c5e1e592cca62b00f404a5313846e46ca988d28f01f94c3e2da86048b8f00f404945c38b8618742e352bf80ca4afc92844cb8956132a986c4d925bb03f443088ea91bf18b431385e8916b237c4af806525b90d6e138835b113722d444d530b80764c260a0809490db25744365307879609ca982c62d0bd14bc6255804725e14c0e2128220a60317741f781b4a5ff0ee42da87aaa5fb0cc422a52fb86221d721d5c3ab08a949461179250a5f31c8c39c52f78efe1f3a946c6fd095a140c94651fd866a47f297ac6ab0d5a0092979c4a507ae4a6c96692aba55623b2978c54b09914bbe2ef8636a5db19dc31b52bfa57e22922dbc4ad0df6140c2db52eb8dde1d72974c6ef09b14b9e0f7804301bd17c62f888a4a5cb016426c43f98ef611521f9c3f307f21152971c68f246d24a64af89290d35488e911875092a7)) (q (ReplayFast.packedGroup 6 0x45248b4918522aa1bbc28c9011013e3e5c7c98071287e439c0169236a87f01342b3542b80964daa4adc04712b54a8e8b4918522aa1bbc28c9011253700bc91b48cf8a6a23f446751858ab2027a2b3c2972309158e2b1856687cb1bc4951409f814644848b4851920224214029831b02464a6c89a943f124e48a442e941f21fe1bfc15080fd013e0284820942b22aa01e4989828b07ca0d14166944103de010ca21c14701b95106842929b226a1464808916901464484a1f8927283e43fc9049420a87f4a6c89a943d0a32404405191210246014c8b4884d10ae223c04393e520820284a1f90a5282206f48aa90cb0dde482494890fea87f4f9482084ed0a3240447cb8f93287e4524278915522c21a3430286030bae153c2d7543fa87a1b4c025943b0992439c29582e101814f96276943d02664554a0890a5008650ec87393e502664554a0890a50d9a091c913838f05b2051c8f0543d8a324044013802d0056439c852943b855a1b54a14c3b504c54a6e28c9011253600bc0159428a86b4b1c8b0542b82664ba2a0fc6f112954b261cc9434a537028c890916906361464808812300a647f442888b9259147f628c9011010e07040e191612196429494692c722aa13c48a440a3a2d2146480891fd01464104a0f82b3053a44d487f86f1287650ac84280a1023e4a6aa15d3c90a324044278942aa87745a4a0f829d21fe1bc415991350552439c28c90110146410401491fd284a421409f855922aa239c46e81c322c24294289868d258e16048a4852b28731b3491554258de200a408f9424a86f070c89a54358d96091aa19c4f109b150c62899160a85f1b5438c47318a461cc29c3c38108014ae608e8086a3fb1464808805700a643fc8fe90848147507c8b4851920220acc14e913521fe015c0e081c30146432c8b090a5210a4a340219155257245b2099c51920224ae427880472291028e05181330a3240440e081c321964294101804303de4e1aa16c1c3214950ae0e19429a292458496390a4a84f0f2c61854258642508e043924104e150868f990caa83f4584a0ec5130e3d506e47684d8a833156484254178dfa140c38e54118a3240440de941121955056050832101f950469469160a80b13b438f53fb80ea46129e8c519202207040de9135076a4292984c70b05150bce1798454a573146480884ed09e24f92942c68304550a3617f82610f5e1a7434f83a9051a0cbc009828905ae0f9422a51f3837a429228cd16123e614648aa806d0a0a4c2a28cd1f3007645849e89135250a1ba437b916721fe146415b93f6a50b47cc8b093d1226a4ae48b3814125094ae68f9803b22c24f4489a92b922424c24009806b00ce43fc842933d113a477c28a814301360aac87393fb09de45242a184c701c216cc16c90a5006a24629fdd2b922425014984806b21fe019c842933d124e4f8e4978710a61347cc01d93fb261147cea0893d1226a0a7c87f92b9224247cc8658061056e459c37582ab21ce410401882e11232223c49392c3210a09c418c93e2a8234584a07c51527a547ce8b08515208247cc9e9c14d013547ce9e891352572448415582b7053e439c8b390ff0d861baca06888f124e4cf484291610a2a04e48f993c8a7a3503c87f916127a214649e9941100a201b403491552196501c45188ed09ba1724a09c68d0c05504695c9121281e43fc8b093d10a324f4ca08856f0aee4dfc98a871f229242943f382af22d6439c36886cd0e2e502c37e86f9111e45548b4892700ca4a8aa08d2b92242503c87f916127a214649e98f971f265044842805d2586228c47686030c0a172433b84dd22aa4a342a790cb0b5e06fc8525411a5724484a0790ff22c24f4428c93d30ab2157c8aa916900ca0c6413888a311da13742e48602a81f45849e8851905461bfca07486d90da223a9e9d3d122c2146437193d321fe0a8ca07d2950fce45aa9e9c6f70de24f4c8aa540d80620b84913540b806e0e5c12351f380ca01a495c9121012a009c01f803b21ce41041709227111e249c91492cd078e47cca04c5c909b9501e03083cb04e550168b086c10d7e4524287916aa807241430c5401829a02529ffc6df04c54ff60a69314a7f714548b053f98d3a09829fbc06b01314fd637c871ca7e71b5413053f1a3be4faa9f7c58925d94fb64728333048d4fae4988710a7d3482489a53e783de088a9f2d1490da6256a9f1c55f22d14f8601d8094a7bf1b3491391ab0975461637f86d525c20a2c131918504c14f763708262968b2d140cd8b06a7b7110c18553d98dc209829ebc2ff04c14ae68b0851525714f5616c82ff1232439a95cc14b25714f4e2ab9168a573026c95c82b5226a4f463f59166a79f477c12353cd80da140404a53cb80ce02529e4c55922a94f1e2a18580a78b1bdc03293c3863249aa9e0c33d277f1c148e9525b867a496a9dec48b080116be2d785a4a777164c9dcc38f013947ee38491faa76f07dc11253b585fa029639580a4a75f1a449d752dd80be4ba418d92dca7670e041de53b18e120a2a080c2d50d7103fe080800501fd4ebe18d875c8b7716ec26653ad8d4e1d329d5c67f0415029605282d68323064429e51bd8d8a028401982e5018246f491553a98dd64a429d3c68304494e962de8188a7471be43678718a743123422a539f8d06088a9cec0690125) (q (ReplayFast.packedGroup 6 0x4f1e28393c6a58b47f48b380a321fe1bac28c901128a64b14a1853c38dc24f0a865c0a321fe1464808802b210a014c04f8123267a228c4298087037a13cc865916122aa1c0c44c51fd8a32404401580a321fe4214029809f0df250448aa86f723fa448409192c31146214c04384f1037245228fed16123e70acca0e5135a49a4552051c519202251248b391fd226a482486591f32892459c8fe91352792439c051943522914f26024943a814751248b391fd226a0a84a1e85192022421405191210246014c9e4889710a6501404353c9813e51248b391fd226a51748b586cb287a14648089085014644840918053281a091c820838f27ca021c0f7884f013a46d42c984baa3fb146480893c90a324044051912127f6439c016944922ce4214029812323fa213c8ef92c922d6070c8b090a5258e16d48a492bd0d9a503482053fb8a324044a2491671f2e3e4c14b945f27f60124a16545f8a324f24808545d8da20a84917545b88aa51663bd838ca8af19f440e545580ea0fac97054538a3240442799430a8a3012436f83bb04c5512604f94492621513e48685cca897011c26354498a3240440519121210a048c27986e922c2512c8a4944f005a00a487390410a865122a27c6e90a32404427980a322424214a26c123246d512e3748519202213cc0519121210a4a6e091929aa893146480894450b664b1485254478d865032a22c6e1009a1332a18d1550aae027aa10c6e909e600b49e8c6c30bf94ebe0149236a4070b5c22a43f78e5e0b5a051c09f066e1c140519167053a0a24917809f0d3e1dbc146c67d22d1028e04f90850a324044051828d07e313cc988428d813e0cdc38285192022014c7cb8f93268a410414690e7005a021c08e93af219601d490191d3226a0fdc1f881c3214a4b6c22a428d813e0cdc382851920223e5c7c98291008a0a2c1468075226a4f260e090ca8147027c28c9011210a014c05193118aae45528b4c48d1039028e42692290a32028c80845ab8d5e1a7c3d540a389e64d0a04fc09f22ce45a42d593d121ce1b0c37287110b56028c8208519202224d44299345210a4c4402c93c8a623146480880a3208216ac49a8853268a4214988892ea7f31b0c37293f128194d16014805326894f468b093f910a624d49e851b3852646ca9fcc51920224fe4029805927924212a0cc5db09f648c29fcc5ab0a32404405190410052021c08f9085262224bc8b093d18b5645a404f91670dca1c449b086bb0d7e45248b585070b624f0e02684caa62348a42d59169013e459c372855909b245522fec937010d16ae2d585fd219516ae0519041013e459c28c901109e645548b085ab22d22264385855921fe421402b832101424c448c245fd89da027c8b38519202213cc8aa916109ea45247cb8f93037a42942d9868d107a17f429c853f0bad47862a785d78bae174c31b45ab8a32404408f94188147027c8b385192022028c27684f309ea45548b09149008e150c2b384c70d3a16cc44c94208abb14ac91540a3813e459c2ae90e70d8645a437285ab126e028a2d5c5192022014c9e140a38b56028c8aa85192022021c8f09121024650628f0c11d013e459c2ae90e70d8616ac051915522d21b949d790cb23c2159c8a493d1214a458427e868d0bb617f42c99364a7a3010c0f792bd0f52164c1c793ed09754ebe28c9011037a07048529161226a07bc34692b9893e08aa8f0c69d113245822aec5ab0146455428c9011008a478485292b9210a014c2ae8087037a070c8b08123219644d489082a511320bfc9fc455da57242148b4809f22ce1b9442688530aba250449a9121275e1c428f0d1e12787421495cc0a32791478602285ab0a32404402993c32242157495c91e0a7871464808805322d2027c8b386e50636048c043885110a622e449a835926c21c4416c91490d7e49f41dd916aa3c33e5c7c982ff03de4b6c8f083af27a21154865849d040a08822aec5192022014c022809f22ce45a442689270aba43fc8c2c32126c516ae05191550a324044016802f21ce4524370856789f2256a099c3b50305028e8b4809f22ce1b9428c901101460474099923681471464808805922d2027c8b386e50146011c8a486c12695028e28c901100b245a404f91670dca028c842916d25d243fc47491df026648dc09191210aba439c3618919048e0b6420d9135093e0a641bc455d813e459c7cb8f9305fe0a44130828d0dbe44d43f4916a82671464808802d005e439c8a486e112b6141c8b040a39f2e3e4c051914922c2141c2a184c70b5616842a9855d0c6d028e04f91670d821464808805922d21b949a5409fa862146480880a322424614092904125464524017809f0ab24554099811d0ace011487386cd278612ec8b094418b264fa63468604a7870114873813311ba23949c9833327d243fa2b3c5192022028c8909185024a410404f855922aa04cc8b486ef00b204742b393c321fd50fe34685fc8acf146480892a3229215648aa813300b23e5c7c980710ace439c9f488e791ce223a9f4c6cd0a3240440178247244e0e3c16c91e1214a06f4a0593e921954a8e369850912b5461604f8519202246148aa92a309da04cc278916122924b1c8528519202206f4865813d04061a3430282230b5607d2951d169230a4554051912125464f1487f52a3a546) (ReplayFast.packedGroup 6 0x13bc2788e23055e36f2a62c2e5298e2862a61c445089e0c2c4be855f067e288c31a81dd0c46077ca6282e52986286401284ab0a9a531e513852f1db60c5c72354c59c1637f4703831705c62862a61c44f0616288c1728a30946728cc5188024a97b07740ef94bca983490404354bd84c208d43518024944f07740ef8a2714520092511c44f061625f40ee81df1dd6288c01294bd1e82155c7ab86f71c4e08d476582e113e207644d380310d4a530451384c9016e13b44bd9237012237b2a60ce27046a3b2c17085710abe25ec0908e56a97b3bac11a8ecb1c4e43fc4478927297a155c7ab54bd8dee0194a5e4a23889e0c2c4be8eeb1c4e12ac2568f411eae00cc37b806514463b2c17086cd244e223c49394bda586157c72b4a239dd612b47ab86f709563d0401986a304c209945118f79055e37b4092941b89e248da511ceeb095a3d5c03286f709563d042778a232836019437b81df03b6228c99e82711cae0c44a5dc1390235288e2558f41095a3d5c277870f1dd601940198ded058204941da83b7010e3a1c7c6884f236a22d24bec63503ba188c0ef8237004a12ac25686a30a9a52f47138f411eae00cc4be8ecb04c20a5414b8ded1ef204944fac4f513531ba491b497d89563d0401981d905c228a44d480b712fa3de42558f410d9a0b8401984ad1eae27d41518ded09e252ea4bec97d095a3d5c2558f4109de246451189f5112e02444298ded297f016404354bda97a52e29f8d3f1123152f61718a32a977016480854b98d4612b425594b905ca28caa5cc1dd03b2386470d8e070d8a09841498295052e38546de8e23005e13d43748711126246d425d8593038606146ff4a1983ba077c50c8a15004952de1718e06a96b077c0ee91ef1c321b9411b94b3004a12b43518e1b04c213bc14a92e51b7952ce0ef81dd23de386401f80491b7a37fc27a93650b2a38bc36f81c31c2a0a4ca5654b18ab2386aa57c19b03f5245e32c8916a95b0edc12f54ab817607aaa54c6d90dae16f2396c7fd0e5a18daa53c239046e0cfaa52c6412821528e0d381ab004952862f785f30b121812a4fc5890bee16faa4ec27f057952461dd94908b47168c2ff549b8f321e7c35c54998d521a743d554978c825252265c6dd2856132c06bc0d703e90bc631686270bd90bb6178843305d94d2633b93490ad5525623280b503d5524e33091b6a91f11641a6948ea9231b7c13243478cee139c2b54343868e110c1a1548f858e0bbaa46c733236d522e24891da86cf0d9c09a8344a913120c1a054878b1e058aa42c071050d520e997923107fd520633c9216a8ff02b4174547d8db60982a3dc80b236e056e36b815b0ea14a9e35492a692db09e41418428902b0fac03a91ce840320544b68200a8f322b419454778cfa485a468c839118a0f62456c88b116507b6456884903d9185e1d188bb1182232446886170b3551d639a8649100951c645488bd28e10e8621e82db074151ce0c79186a8e30bbc21e83a2a8df1b5c96b41058a520414055546d908223daa24c6530cea12348db881d23b61d04a245467819a519aa35c2cd06c6042c3b68491068951a637f8716a8cf030c012546586da092c15c54638db2132aa30c6531015517e1ee945d918e221aa29c705051151263808186a87b2204484543b860e1b6c131543784960efaa1ac5890bd550c6079904aa85b0c4c1ed541182da07a2a02c44306114fee3078534a7cb1cd45dc53d58b4618da9e3c19d07b94eee1ca88c8a71b0df4464538b8a6223f443e536b90f221c2988c6d925b70c1c962c2d10e99496e02592c084bb012412e516b979a02ec5b4516784ee0cfa8b0c4230e3d452636a825ea26b02e4079834f224307fc857c12b1f93219c4444fc7a15e3f2403280631f8d3f268578fdd00c23f22857c05500ae016485750ff8d9a5032873c6d5214b00fc13050858dee09c2820d2490f554046a06812524793e5e1fb84549f2b01c49e04f91805a049491e9446923b19d440e48b58b2a4e3241ec5c9078e4e2a051c11d246d027e04f855f01451466370850712b50fc6038925a82b71abc3d540a3907a1464808908500a60fc48a4802f02b6021c4269229014643fc04f855722690ebe25d93bb048d056e8b090850a32404408f9041116a048c89092db03de010c08e883d07e245240178f971f261a34111822b090a11540ad891d030a060c8b58593071e0ebc36484bb27da439a41ec3f12292027c28c901109e24c421f8c8b5014643fc28c9011210a014c7c88f9507e241048b092c70b66459c85290e7005a47f4962808709da150c41e52c5823a1a349e351fd8d8600b43758053109e21348ef89271232091c4a8936304e60df422f831d063e232445382eea14b22d48b085b307e241042a1944487e345848529167116a012c8fe936b22d61afc28c9011210a047c050802900a6027c2d984cb098e1b8429590e7258a213c1f88086a58b1464808802910b2477c05f824703c24ee28fec0a321fe1464808908509da4d14426922922c213ec89a50a5a86a22d628c9011214a22d4a1b5155808a0982865c397048522d6852916123fa459c86591210a32404401580a321fe421402992c5023a047c820849f0d1a4f1c8a484f50d8222d427e9155249a23a447791df114a4f549b1831106e922d604f85810aae14ac8aa88b52455)))) (q (q (ReplayFast.packedGroup 6 0x24e6227830b062211141a286350c4612cc2a68949144e1c8c5198dbd25f224e48e5894125d63782519c6230c6a12cc2a6803f144629047034a279be200fc76749498d8a009c0ec82e3244e223c4498897128224f447189491c5637c4297803d16f6289c25e49498e461d7497c86ef2961251e8ef88b6927724ec02680411b9924ee6ee803f1d811bb6227844501ea0d04188897d004e24ec51186ed0d8e489c4478893128222e41ac844f088a0c440928e2b23961c8c3ae86ef1c3524ee227844501ea0d041a2831112fa0c2c31a81dd0c46077c8f7854d127604947158e9123961c8c70d86ef00b21d7426c88ed128d24ee02481df03ba47bc188802703b625245198c811d220b941ac88b712764be473b81bd038652d674f8f19252b0fac9454e919c3213c4a584c8183be07748f78087109e213442891b5245222e41ac82e51c3237fc45a8e1f1c5e52d471182970dfe31be2899294946738ac7a282e50a5e303c1288277052631dc641840f1e5925260ef81dd23de252250ece7b03863c724a4c059296225242ac8f5a92930b941ac88b712764be42ac8f348ddb288c7038ecf024a0d6445b893b25f20d76760804b1cce03de0ee81db038606f475f8e9107d606c207ac97d089e0c2c4a48a2301ea03dc3768a1d1b9a04941ae8a331d710d764a480f7143a1bb46e68125089e0c2c4be80f51446009c60a8c6f23a632041508ebf2966214445c849706b952ce09280270c6a18ac31186312966021c02c80551d8a3a449468ec6a967070c0e08e671d8e3a44025928d1d8213c47614c81804e373409282c31d920fac74880551902021c27a81bd1d82012c7334c818dca1af431a862b0c4618c44288853117224d44f987111c7213cc2ac8ec498df1b8c38586ff1d863b2402c86bd09e617f250ec6ed01ee113c185897d129203d451181df03b6091444988b913e628744ae8dc0943b1bb4227830b12fa252407a872314461b1c1228893127a22e439b812506ba0494511844f06162c7c2bb88331955257609e811a8ddb03dc227830b12fa252407a8a230c4618ac31a863112ba009c7038dbd0d8e489c447892706ae1bb4705875b80ae0f92376c7231c0e1b1c013922723be24c4447822d001e00442258c6f1c461bfc15091d31c2a1d6c70c84a30dda20ec3b886b90da238bc1df839918f91bb637686ef1c62386c2db8e1e8eb73854703822d001e0044225804b0da637fc1de86b9072e1dc450e8c6b10761bb43ad8e310f823202637c6e50e2213d42798e191c36387c02594191bfe06f47024357889e0c2c60a40f7889e0c2c4be894901ea288c07b8e070d8e009c0ec81db244e224c45c8c6f1bfa0c6c1ac83571cd304749964c6f83be076ca5d40f78c4618d44be80410a9a113c185894901ea288c0ef81db01ee0914449893d11724be44f994bb1c8d27ce18d812106b103de02081df03b63b042978c6f181e0c6c046811b1c7103d651186350c4638ac76780f501ee37c40208e6881ef03d41168e2b004e18d40ec862303b60494586824513e630245b58bbf112e03dc744804b1cd315347a2852f181d03de715813d1cb2028407b8167108103d63638e2b048a224c44b885b11c603d4020804b1be23a2454cc1dd03b2076c0e181bd1e5a3dbc758868d0362108c11240f59c56009c31a81d90c46076c2a68f450a5e31bc5bd8bcb245612f407a8df1007a289e0b78e8881eb18d431586230c62049427880c11eb603d44c6c55923cd25264be844f061618d40ee81d90c46077c8f780490a9a25247a28e2b1d1214bc1728b7b181e09440b68c769293188c31a81df03ba47bc2a6897d007e113c1858723131a289c6de89491c160a2c37186ff2966388a520c52f1941289e1728c1493570c64604498d809200fc0ef81dd23de009c128898d05ca26ac6ee8e77024a289c76d8a3386321bc402b889b86b2226c1384a2783be07748f7829303863c624ecc5d9080126ae17281d90a5e1b1497c8c6f16f631dc49f831911c648ac25e81751cd2371414b84f51d052636391803f1b7a252470582971c461b94a59494986321bc402b894904e125f6227830b03ba11140ef897d13b208d411e91ef297a26340128a2713560b94a5c8e2b1c160d0418c8a4c935712b431186350a9a113c0ec84451c4e3e247a08f5714660d047758319148202ec4d54a338dde00cc14a82971bda3de409284f100b2021c9989360944f113c1858a2693b3113c18589d91446289e0ee81df1465288e51194b71c4d288e17082e51d95286650c831b062e3bb250cc6350c56188c3188e3b0632479a4ecc97d089e0c2c31a81dd088a188c0ef81db1e16383c7878ebb14460b9c2a684ab004a08dc1a08ed514320c8471f8571023525f6227830b0c6a077431181df12fa3c2c707898d1d760b9c511854d0956009411b8ed50aae091477f888f0dee0194493827103b627642af85711c7e03cc4bd4a239d760b9c0ee81df144e14bc77d84ab004a08dc35284c90a16142415e89f0931b383c785844f061618d40ee81d90c46077c11a91ef297a00942a68efb095a14bc36280331dfe28a44dc80b5131a288c54c922b012223946ea8855297d288e27784f11e0e0abc6ea497d889e0c2c31a81dd088a188c0ef897d1446157c19f94c3046a47bca5e80250a9a12b4a628e0b1bfa386470d805d253e) (ReplayFast.packedGroup 6 0x6cc14983c70bb63b549668efe8b6f113c222844b09ea13c47838eff2292155c2db928d0ab20ab414b91cb1e1e3c542038e3f1dee3b5419083cd19751c7601f8dd504a2096c38e84f509e23c1ca0b8efe8e3b094462280491cda00fc6ea81dd03b2076c0de81c31d2e3bdc94581b3083e17e411242498c4618d4259854d0102383c785852f12fa113c1858249007e01246ea8e6d0e3a070c77b471d8e3a39b41db8c8318ed1c7673684b30c4618c478885c5127d09263118635096615340408e0f1e1614bc362897d004e113c1858ebb0492013c42b871d0772203c98e8f1090af375475d852f0d8a113c222844b048a303c44b82c30572238c37f922b09e23bfc78188990b6e472c20091d28e3b14bc36281d9013a164c25e88e506660912124cebb03b22dec013803d1cda05b40ec8249112e238c52084bc8a0714547b540f5963a2de405b8c8e810303d40408ded06af24dc7b5408181ea113c185897d06ae3d047138027024a020476580490a063de438e89f50ab23d5a38ec0f5089e0c2c4be83571e82009c71380811d9601242818f7909ea049472b9345109a214c7b58927126a4cf4775933b1f121c742ab92371ead1c7637386e91f263d5c2ec84fd2461140e7438f410a0613c47ab8f6b0dfa22640de8eae8a3f1bfc38c45039e82020476586d51d0e147c427884d236a249c91488b51f1a215c2818f57249a3bac14b94ad0bf9140e36a86fd1ed6140c2db871d013e0a5c1568eeb24a23ca242bc05900ae01547ab8eeb1d5e1bf414b94550bfb070c794451f824a06f40438f6b1d5e01649468f568103049487f889710a602047ab805909e2021a040d0ff112e214c447885d01024d142ac8e568103049404085570ab23e2472b84fb81420c6c07e43579c4e009c02680410096288c7658ded1d0e0d5c7b581bd1d5e13ec7bc8919111e249c0ee81db03864a2c0d98f29078e176c1f58f57259a3baa27dc1bd1d5e07640ed81c325163ca4346916104490d5e0208ded024a0134765802706ae213c8ef94471ef214347b5435789da021c02c8f6b09f63d5a07ac97d089e0c2c07a83570a3e215c3188623008200f42df86350a9a17f41728a250a5e327473f81d9148305bc5bd4a2580823ce242bc51f06ae3792392c0a10242030228fc357089e0c2c4be80f5126e36dc2fe82e5004e18d40e881d90c46076c52084b309461b14297854d144a2dec5e5868d0abe327c6e086690c821a140508121123e030442b885b0aae23846f084bd1ce6001c2c388cd0e4a147a520c44f061625f407a8357126e17f4172802712763774116804b048a155c6f084a51ce6157c6e080a102422902739c05f0abe3702637d41d1bd129067b98dc4926f07640ed814d0ddb1a3411145fd804e36f4020803f007a38645118e070bfa388c37686f90a2e241a376cdff1c0e3864311844b0c6238bc1e185c50dd9241e36887168bfb1b1448c91df1262155c70d84ef0dd21c421abc0f506ae17f42ab8e1a8bfb0d5c07a897d004e157c6fe81230bfa388c37c893709e238644838e1e926f009c09185fd1c460164043884f109a46d48ef8927126e290414b8e0b0dee4b0a49bce070d8e24da520c02703ba077c8f780491c3237fc45a8e1f18de38ba49bca23244e381a1abc0f512fa009c227830b024a0d5c52089370bfa157c72945fd80b21af427986e90bf924de02c84a5024a0b9401380a1126e39cc79e804d00963b24741822d048a3dce4478893000e216c0b380bc9ce704942788948926f1af427986e9126e4d12520c0270aae04941728f531ce6227445b8359062229040258e7b0abe392c99e8edf037a070c38291d31d463a461f58f1c948318d4311854d14823cd2739c6bd0c6a077431586230c62077c8da91df048a3b148f78f35194714bc27a922a86bb49049a2435786ae1b1ca06889710a603d44be80270aae0d74808934500b232062af8e4a86bb188c1ae880f0df20b94227830b190213c47398ca31ee539ce37c8e73120e3d22739c623101e328e4008cae9903188c40786c7281a225c47182e5004e113c1858f5f1e9e18d431189070a9a3cd429784bd0f16328a1aec6c7281a224c42d86f9024a0b9401386d106ba03040029011146713b438b435d804e0d7437c81b886bb14bc36886c70df20d7438b4a27892e32321aec4ed09fe404402c8f3486af03d4172897d089e0c2c31a81dd0c46077c1ae8357144e47bc02486d504a20ab42a68a33190214bc78c81c31ced320631191b71901320e0ec816d16f532060ec8b7b18ee05b463b8445089639cc3d3840f0eee0ffc6414a338c4618d42a681d90c62203c2e28a3318ee2dec6518c9d0f2605d47454a338a5e3c647a48e77073631f2513c2e5004e113c18586231d72015c519880f1da2289c37c86350c464c740dc854c946704943688a270df206e438b8ec109da1b14915923b010d289e37c852f03723b021abc2e506ad24fe2ca8c9c86bb0b94227830b182a03d414b855f127e25f471c80a1024a0b9401394b3109e2164060852f06b924fe49f829705423afa49fc0f50df250bc49f49498a5e46f249fd41d1d8d24e649f88e324551bb62ca839d18f103d607a897d004e1bb449c893b05c61b1c913888f128225246f880411e892526188844f088a1c8c3ae86ef129201048e58f349293113c22291cb1bc1)) (q (ReplayFast.packedGroup 6 0x46d442984bb010e164c02b8055137e3b7c7518e7b0362070c748416b982e078c59e9161024a00a40ef81dd23de020436d823503b21c9c8a48b3109461b042af85571c9602840299345109e21348da8859124e217425d922b12a203f42c9852b1dbe0c443a8870505160b64126824b017a00940c58e7b02d605d44b8853ca293305c0f18b3d22c204948a4516183be07748f781e31c3e38648b0928d1c5545860ef81dd23de386401786c10dca4cec8b0892f1c3648a4972528d805e155c70d89a90abe3c5259ec1e3182e02049758029024a4c749578b3d251a3b1a59ec44f060e07642ab84fd167a2e7c64b80bb0ae235b298ec6e900b23dcc0438ec710a624d438893610d761afc7608ed10a0e150497ac5b109894bae70f8e070d8600b48b08e1b0dd201649a551618aae38ac59e86e5023a1c449989160a59339dc0de88151d3d4abe38786350c56188c3188ec51f224fe402b805300aa3d6c76f8e4b1d460fc49e083eb05854aa679a8f731d814a367c893f900a63dbc2b48e4ea2c3021c02a9160a37b37fc0de9161902a38128a4c02913513e4e7038e1b1ee70164a104b3d8ab213f40f1844f088a112c1a28f1516222c8450c870b23a648c444c85d908020a4c2118307167a0d3458e4f15824604946fe4c179e2a305c0f18de509fa15646f8844f088a37041a2831b19a93c560f18c171be237946de8de119063704779c1d903b639ce09e86ec993b01948eb4c838142048496e4c798b9206ca60bc0810e4e36f460b8ddd00661b040f1844f0c46155c6f086e926c224c48da91df097648aca2385930a56373411a86db0ea21d344058c790e02061c3bb87ab2322283263cc7df1bf1305e6de81e30102113c0ee81df23de0c1c6e693f91be22e2e39386d90a821d42598c5571e692aee02587a893eb27d438287011de527d67ce87091dd9278602c84da937f07740ec8049030925f62ab8de0927f1c9c92148e3894208822bdc1dd03b2188c31881852732060a25ccefb04931b6462241e384923c1c0f184b91e06020422786230af613b449b8dd509ea13cc77d8eff009a012c2a083071cda13142d8893f0d4e202c3aa481583ba076c2ed81b28af73c0c49b82491e0e078c47184b9004e3c0c6ea857b12fa1fac40a8ef692fb16dc04348e38d821b0c77d804d1d75205642791df236a009c3ef8f1511c625f477d8815009239b445a8f110eee0edc3d54815804e076475d8815009d25f6013804d00963aec7368247071e0e743ea8f1091c7477c8da80270b2612ec77d804d1d76305c123457b80b2015c02a8eff1daa3a5c38588988973078c0138f0304923c1c7078081089e076c35d869d0db21b6c36b8efb060e3aec788857b1baa013c27a84b90b2612ec472885506664b2477b85b7010e015c02a897c8b6f07640ed811d0dd912e67838dd509ea3aec0ec85b70972225c40ad3b9048d12e60ec885311c648ac25c808700b2015477f88991d2d12e625c80b716d516de6ea8ebb03b2076c16182bd102a027474b838f084a0154123889710a6021c08e82208af73c4475d8efb03b2188c2258631007a39b42e283c30b2a0e746148b8b18f2023405a8b3083c7077c0ee8f030af600942568eff04923c1c0408c7f1df613bc49b8dd500b21ba43608e0f0066078c2c992a90975078e78182491e0e020463f8efb03be07742bd80251c1e16dc78884ad1dfe13bc37484ad1dfe3c0c49b8dd500b200cc0ec81db0d1a27d47368595116a26fc4f08abb11ba23940f186690d0a48a442a891f09b64d148ba94ae93eb07740ec81848af7020463f8efb04923c1c707844f046a0c1c2bd84f513e915ee11a823703b224dc15e89ff13e215ec4d245b79e0e4fa428a8dd50b6e1fac77b45b783ba076c9578e6d0fbe3c5498085b698ff1b642838c458a82132260bc5b30b6239b41ce8f108493092452080810a1a3c0a5bdc573044d2de6483880a8af702ec05a8a030af625e2520c1dd03be4bd2512c573044509261248f0292fb3a5c40a8ed48e3b1bfc9b6424984923bec0138e0f089e11144be86e30df21bfc37e83411dfe1c744fac9371ba91c7638e941a92fb0204286c6cf0a261c5a124c081089e0134020804b060e3c0c124850d0c461504483880b0ea509267368dd503b61b8c37f86fd1daa3bfc02b81bd1d2e09242e4928b078e4b3442bc8a311da137238ec1df03b6047408f811b1c7d09260ee81db036502be367871a8103113c185897d01023c2c70782491df63c0c026804b1cda0104013871d1e0e3aec122889710a60b9c1168dd503b2141c42b893f1dfe129402c84f3010e2de40b380af108124fe44c85b690af3c1c75d8245111e249c1738dd50c561114371885709e63bfc2ab870b0e0e3b5415e8f151042015c13987b5182d215e75d82e71baa07740ed8c0d037a52740d88e968e3b013475d8f0b1c1e09144478927009639b40208dd5089e0c2c0ed871d10ae3bfc37f8ed5259a06f41e3928b1d2d215e2868ebb1e160b9c73686230896241c4078f1107860e744008c7e8e3b4a342dbc1bd1d2d09260408e0f1e1625f4227830b0c6a188c25986c50a5e153412482e71d763c0c0248e6d007e3754259802703b2188c318871d0b6e48ac46e892710ae097c36f8f110b8a1654686816d1741215e0248e6d007e37540ee81db037a070c74b8ef72516) (q (ReplayFast.packedGroup 6 0x5ac0dc8de901622a642ac8e231ca63df474184ad03ba077c512871b1dce08dc012804f0526070c792471b8142014c092871a944b078c0b581b91bd202c42278a99088a15641a28e231ca602847be8053024a4c24773871b8de24a42058c16b037237a40f18e231532020422781dd088a077c7a9871b068208dc0588f7d1ea61bbc6f481250052506c79e49ab83ba0764024813292bb4a54755471b82d606e46f48a991efa388c0f181df03b61c6c11b89ab1e7a13c4641895d1ca526ae0f18e230102113c0ee81df016312ac36c91ef0a820094183804b01623d9c0b3c50725e902c67418ec905c208b402c84a5005207642258f8107861b2c1ce940d18ee2ddc0b3888f0162001a38dca9902d606e47be86ef1bd201640f18e23024a00a422781dd03be3b9c18c82711146214c04384f11e7a47bc1838ec9057a0b844d541b9944a2a6431a862b03721bf42b541b9944a113c54c81b9060e0204367871b182d3e667058eed1dbe320c71d471b846a07740ef84ad09fe0094126871a96f700a40178e18944b077c22781b9060e2a640ec844503b604f408d8341144a482a0dcc1b916f632ca78ac2a1094132ce0ec81db0ade088a60bc6350c5615aa5bdc57103712cb65948b3f16470d3458f4355a38e1d3a0dcc0810c461d4c40580810d9e1d443538a99089e076422281db182e06e41aa834111c604f42508b7a944f1bbc91b48e385421c621aac1df03b615d408d41b981021b3c3a886a70e32305c27f851315321114315808123b6077c0ee86cf0ea21ac435980250d4e1abc0dc86230c620d543e79371240a17ac1f782b900920944a4f87aa86ab2a642228c1709fe144c276808103be077436787510d621acc01281b9144e078c0ec81db11c615fc1aa84a104490d56318862b0bd23c5401381dd03b2076c15082ad143208940d984951f8e021c42888b906aa387c1708ecf1c72509475c48e3982e13fc31885130c5617a454c81e3010206e45138f15089e11141a291db03b2238c1508a19164a2cb458c8afb16461ecc05d8e3091c7076422281db11c5305e0408c0b8d9e1d44353871683731b3c2a087510d4e06e2513c1e3153202046de8ddd1be21b3c22784450c4618c45138c0b1ba20d0418c8c17055a52b49e48df51b8a17142ca8cdc982f1b3c6058dd10632376422284a1092e332a605c6ff182d289e6058dcd05c232cc6ec84450942289a659c2a1283a3792605cdcd05c237c422784451ba20d0418c8c72953302046058cb315313dbe7a784f11e712de63118b789c0f00b40148e0699671b3c96b86f90ada1c5a54cc08118162e2c0b581e31c4637a479e8029024a2a6476490ff0d9a225c4298cb320224d1402c8f98996713c47b74a999bd21b6c54c8cb300b2014c7cccf530ad2394a659c6db25ae14ac5c58f3d010e213c8da922b0d1e155c91b8f5298f30124a484c0b810205ac0f1844f05b20c1c36d8a99181632cc7118c791ecd3dbe2ab8f5298f3077c0ee91ef1e7a155c7a9812500523dbc7c286f300b207740ed8087109a48a449589e118f23aaa7b7c5571ea6128c7cc8059024a00a40438f6f10a20c4445c83549f3307640ed84950d1a08927b7c02900b2021c426885d2452213c2af8e53246e135c92680a101f61a64773853d051e06847554f63889e11143b7855f067d32ce37c8c0b03c6020422783070db6077c0ee82350e321c5c12680250abe15d478a8998981705ac0408c0b1bd1305e14b871898173794598c6f90a192a660ef81dd23de13b42ab8a99116e37a254cc4ed153213c445b8f52953313b479e88b78df21c5a0b5c081089e07740ef816b116e285c8f783071715285e2ab897109ea13cc59849719bc213bc6ee48b782d613b40f18081089e25c41838c1709ea13cc45b8e1f1c32386c2a0925b237922de2258f5f116e3b3c7b78f4505c21b642a0925b098a3a242d88f9907862a64509c39d181522de2ac8a17116e3b1c5098e4e942f3b045098e46916f156422586d918fe150402584c50b620f0c45b8e671c66284e1709447128e27ca45bc44f088a15641a281d9116e0b8471c831b170e02ec0b68cb2916f049401488b710b2477ca238e390142014c18d80bd1426285c63581690a7922de09288b7037a27cc1ac8e35283228627afc1250c6a18ac31186311d8a3cd47ad8f4f05c2511c36c8c7f0a82012c26288931cf616c445c8f5f06b206f43ed831106323a8c7b1828f1dbd305e4b8816b09da078c0408dbd1be237341709447112622e44f98dc10ab237842778de51bba1b642a084c50b622cf63f28df492e305ac0f1844f03ba11140ef91ef12e236f46f88ddd09de37842ac8dc1068a048418d81df03ba08d4256802503b2308c5948b87049a31cc05d857119b126fe05d8b1892e3077c0ee91ef046a078c27a84f31e6a12b40128559009239dc7a2844f03b211141a28e470636308c5c3825102da32d20b5c1e3182e2cf48b08029024a05ac4df89a912e126fe0b58c1703c62cf48b081df03ba47bc11a84ad004a0124092844f088a15648e589bf109a214c4938935229213f49578e5912a23bb4385889925194abe99d8cd50636391a946ce89037a3ac28a4cf6f26763ce2748c05300aa393c44c8e34937f00a49a280871c9e015440a8e3492e3049401481df03ba47bc0ed8f5b1e6a4cec3608931126a) (ReplayFast.packedGroup 6 0x21c590884d028e1a5c0508e2696d73abc0378e57024653044a548519ed6076c0a881d90dd9091604083571bda13d4278802f1ef23d5c7b580771d5e214476586cd16d647cc1224b6b810200640048b1b1dd63b2c03b8eaf00e6395c028844f1e160c24091831716d6389c050940d0d2e223a5b5c08100122daa428c08100ee3abc36a81c11e520ab4a0b4081810231ba05fc0bf10b62142040c081028e31ba6dbc68d0b0131de8bd922698df07640ed86ed1ed5303e023854324ad2efe22781d903be037c0718045061102060a8808096d707640ef94428bfb17f47434b31828600ec04b4b1b83ba077c11b807900492c663668039247a489a586d2c7037a3a1a34bc22f10ba249c138826d01f21a5c0cf8006942719bc0ff49539e0e13cc77f494989ea3ce24a3c0792611241e46a849891d722ac46c489b83b2076c11345b783363a9a1ccc1dd03b24aca1adc1d903b608821accf931c4509e6a23894706b109160e08f2883c7023413c8dc100e237440378dc907320d6c12282ad1bb20f2c6de8dd503c637b4172844f0616112c22283fd016204f458d4245811a375413c8dc100e2078c0288ded1b7a37446e68245111e249c2db435b811a00246ea82791b8201c41cc844f03c60c2c6f68dbd05ca01cc6f08dd100de37240ed8bbf27e63734122888f124e066496641e38732023413c8dc100e637840388dd10dee36f46ea80b100a2002447582e103c637341568dd9113637446ea8df106320d6a475c08d04f237040388dd11baa02c402887711be2226e6f28b3107311dc618c932907c915ee36788b68733023413c8dc100e237446ea80b11b7a0e6418c857a873337040388dd51bd21dc4160813d0731217e4b88c7f1bc90e666e0877100e2374402880731bc21bdc138889f11720e646f6889d23be511c6e686db001207640ed885f05b24c0c132485f9b8201c46e8805100e6378437b889a8ee301c46e8805100e6378437b8271113e22e41cc8ded0012078c1ac44e18796306213ccdd5011a09e46f080791ba20c5c22280e9089e0cfc6de924704f2378404684e10ee21b3c13c8de10dfa1c5a3b8c08d04f237846ea80791ba236f405080b100a24ea46f4439985ca0d6213cc77111d6375413c831b1be2379426784a51b7a02841cc8293052e37643f58de887331c1404680751b9236f46ea8051001218d4227862308960c1c6e682e10062217c6e289491bb20b0c96385131bba241c58c8df5077e37b42a683990a5e31da4a4c1dd03b20a840c28de90b2616cc4b893df1bb9217e01882e1045a054c003888f288e432c6f482a11bb11dc66ea808d11d601d46e48de5094a36f40508db70162014422781d103b2076c3b883071b9a08b417080310d1a217c6098b0d16d62efc6ee86690c821a1487f891f111e15c40038c0f02aa14b629688cc8ee323ac6ea8279063637c41889453142637a41e38705011a01d46e48de5099e36f4058801910be37744b889491bda1c9c36d876f248620443b887c112a637e2509c08d0012113c9f993a30615217e6de8dd5011a002422781d9089631fc28392b5256e0c2c6f68dc51bea0b949ec8dcd0786284a13cc08d016236f46f288eb24b609e492041e385b2078a13cc27900ea372425280a100a207642ba857101fa217c97192eb0a7a054c6e292b5251a31ba975c031006637348f18ddca5c7133c34c822d261a37348f1920b255f25c46f4529183b2076c111525b9bca133c07486350c5649042b5808d00a202c46de80a111d63794004844f24b631fc2ba928d1bd2482c1838b18a51b133c37489712619496e6ea8dbd089e491e1858ded05ca31ca475c4cf1b7a02840748dd50162023402881db1ba201ec18b86f7248e03f41e38861036a23aca0441e385c251f46e640b1823a02c40f1524183b2076c37641e383b2076c3768e1e826707740ec802b1c0e04cc6ff40b183c602c408e81d903b60494111868d1bc946f637b84dc8b6f0f942bdc55f1be1078e49b80b1011a019c70f81211c9d02c62db8f02811b02c40468515010231140f18091011e113c0ec84450c4618c40ed8221044615e425082ab0af6109418385bf248132ce01f9400811b02c4046814d19650236040844f016246f401f8307188a078c046803d03b21114311863103b624dc11085bf09421094920d47b0ea5481679c8f6709de3d3a8e3c05d252146f6a0080b0988b1b64020850b1889078e22780b1237a00fc18381e3238e00f449b8e7f0c62188c01e85bf240a0b8470f520583b230440b78b6aa38f00fc49b8ec6a37b02c4049814d0161458671182e11d9138668b08e18968318d431586230c62386c1708ec4963b3ae418b8e3895fb2d0457e80bb163945861708ec0a293113c22281df03b6046c2b4834096ef0c1c3a84b198d9e1c9c37c8b790e9d2a66043884f236a4b8c915471b9d9e3cb49e48e8889f70a849d143af838238520dcd1b523be0eba0b5c08724820f92058c16b03c62a640dc8e231efa37a4058871b16323b9c02b83e5113e218427d4b19895a3df40ee81df046e009402580491e7a3b2487f888f10ba13ee27d8a258ab2394a27dc12500a613ea38dc0b102d606e46f481e31c46049454c8f7d089e07740ec844503be076c2ac83451ca60c6c38d91ef060e3b241708c0916320af416191bf084615dc112471b83c6))))) (q (q (q (ReplayFast.packedGroup 6 0x21c429893516d631fc77140fb811a03040388133010225441ac816b00de0ebc5bd80290056383c70d8e0501f638ac6ff8c9d03821afc70a92df1c5d0ebe375808d00a202c4043884d124e4d8c1d78319246e3bfa1d7c08d00a21bac0588087109a249c13983c724521114037862b1eb63ac449684db1f3a17248ed87d082d7023402880b11e0e388c7738f7d005205aa1acc08d0012254c1ac8c091ea50d6627983ae8267157c06040fb9c4638147058e3109e624b2060c951011a014400c80b101020d6436d81331ea63bfc7258e1b014200a41d79345109e213442c892710ba4cf476f80751d4603ec07e831106363d6c39387052486030413e872700a218ac31892a7051231bc3a685f30ae215b49ba42898e4e005c00c862304c7061c31584451039030604086db011a006439392430e0a005c00480b1089618c4131826105120b6406092a70a561f043a6949b0f050ebe27684f516223cd2099c08d00a200240588b4109e61ba46f68075275e1ba42798dfd2542381409983ae9bdb13cc04680511bda00a47078dfd253e382a6f6c6e909e602c491b4dd58a56320e360922a968302340288009016202047838e231ca600a46048087109a249c5a08eab00ea3b9c37b894a968302047838e531c4602340048c0919063df439380b100a200a4043884d10ba48a405083590db6254400b801900fa188c0c7892b00f63e14382924316820c440c38c6f8e4e1dbc3a6856d0f821efc2b8937501f52d060408009181201440148087109a21749aa435992a2023402880b10102381c4a98087109e477c1ac8f531dfe2d0448c8ec286b30d640588e07010225444a989a9011a01f415e828100ea02c40288e07010225444a98087109a48a442791df002e3c1c7648e231ca63aac87f9011190624ac79e86cb1efa3e14635d3911f01254e922808d0012254c60484ed1ea6386c27a8f3517163d7a604c4f309e23d9c63f8f3c978338e49748ece9643254c77f8f071e1e1b9491b435992a2491405881d9162e0d6460a8b73017615c462a495180fa023403c8951057a1114039844f067e014400480810aae2f645908ee71d723b547058bc11db52f6627c8248964302340288b211e1e3df47678e2b1e8a2f0627a8f909643381c922808d00a202c458688a310a6021c590832118122db470c84f522c12db678384f51df52c3637883e504e2288e1908e3e92a30234039807900ee014400480b100fa020458682c10aae2cdc4a88f0f1df63b5471f8f071c1e13d4a1249519446254472c8e531c764e147234951826621344298927126a2dac4a8941f1ef92dae7738eed26763b6a59bc4f91621288e04084ed1622288c27a8e9f135606f473b4b219ca613d47234a239d5626ac5114133810e4d140994b0d961a3c1c707808d00e638fc03c8ed500a2020459094250aae3c3a590c4ed09ea3bec588c54123c52c3604086db011a0024131807300f22c342ab8a18961b11140468073089e01e419f80770162076422581db161e2f045b685710aee3074610864b0cd21a1448f91752436089460c841f07f9288e0de8e8293bf3e6476a4399808a0e624c4d1cb128d238e37f86cf11c517f602480a2866b01c409f83348a073d4c2788f3c866b077c0ed833502350e6636d830504c10d7628b937886af152492b4245a74615aa0d0c6cf0ea1067e31187530ea21b5c40540a3860251f2040c08101463de42898f6a8147020405185031bd9028e04080a31eae13f47b540a3810201f4387819f099e146c3748f41005e13b40519240833f02042838f6a810302041228f41033e0d5c72b807300ce01bc0d0435786ba3bac0cf82451e820204004844f088a112c07483571d5e01a403b8ded1eae13cc7bc8f6b25464b1c95b8e871f1a0e64765830d078617f41ce91f31e160cfc18b8a2318d50e6696386d32546113c225839927b2098c18591f307810e66227844b05520ab418583c124f90d5e1ab8ded048a3d040408009037a3a1c1cc8f6a8d2f047404d435d833e09147a0808100f201ac03a81a19eae37b475784f31ef22c347b5419f848a3d0404080510012113c0ed83571bda0d74038807900ea395c7ab8eaf094a067c08e8151028e3c2c1858e2700524d14050884f109a48a434b827d0342277c5ec81930a791a5e60693d9144506862528051034214f434c92368343068426b419f81020d7403c8f57094a01d475780711cae0d5c6f682451e8201440ed8c0f1c4e00a408f934501422c1c4c48b11109e09f429e819f166d0d761ab808106ba395c039806f18de3aba1aeceeb06ae37b41228f4101021a5c75780771eae1bdc1ae8c0f1c4e00a408f923686bb05440a38f0b1c4e0d744a5469781d23bac1ab8ded010201440c7807b164204740a881471e16389c18b8029268a028434b884c96430d5c6f682451e8202040288c0f1c4e50942ab8f8890a31a342e0424581022c840358ded005e214478580711cae048c03c8f57048a0144004844f03b2077c043884f236a477c5b5868f0dd248ac7bc852b24163b2c184922701ca288a5b5c081164201e47ab80711cae09144288f0b00d64a6c6f64b2190a23c2c122808100a23bac1ab8ded005e2c847ab86f716d631be7b5818f1de601ea590c8511e163bac1ab8ded005e09140408051089e111403980771cae0cfc75783170246) (ReplayFast.packedGroup 6 0x2402192c8826712b404081d903be2c6c1ab80e51db604d416c83050dd6391c760894b005a45ec48c40f78006030404084ed25e23cf407b814706ad03de7b384f11ea600240218e83037a20547554003889e11140ef81db00063c1c07b8ee70aba3d4c099800903a204740918e530abe0d0408d41d18dee0eba099c00301ee3b9c02b80c11e0e04cc79e802f00fa020449681d1010e3b2442786db07320c1413291b505820ed41db8e83116a3e022aec00301ee3b9c02b80c11e0e04cc79e802f010207640ef855d001201cc49681d11ca6021c764884f109a0c148da892701ca4b0c295936e8abb12b400180c103ba077c2ae8ec9046a0114012455d818203dc0018ee71e0e015c0998f3d005e2244043884f23be46d436681d10976091c02181711d0503de00180c11e0e076c2ae84ad1636010c7418891038603dc792805512b922460918a2481ef000c0608f0702663cf42ae84ad1636011476486cd00863a0c03c802f010e213c8da91df01ee12ea2aec1331e7a00bc04081d903be3d4c02c855d1d920c1402280e5125a14ac54c455d80b204cc79e802f0102076436681d100863a0c2ae811d0246394c2a4855f01c63df416c86ef11ce489a2aec6cd00b200bc04081db010e070c427884d1e4a46d48ef9229097622d412385931f020e3c36b87ab0eee3e14495895c83a304cc79e86cd005e02040ec81df125a021c58c884f05b246d42ae80e4826702040ee81d903be12ac023854b01ca495c16c8305023a3b2401681331dce08dc58d80251ea601440388075010e394c755884f109a477c914922725d224ac3658f7d1f0a27d46354133805a047402b8087109e21348ef8927244e1a3c4a581351ca5000e060807d0102000c25681d1004e00bc016802b1636288c09941d18006155c060800312a612b40e88b1b008e010c022889083a30304001895303a202045118edb1682015c77d8e47024626340434a238db2159a4c6cefb14322daa0e8c0810a9202b40e881d903be0024028807900e6039492b8305023a2f6476080871b723b6c8fe8e4692a7000c060808103b2077c2598953131a002402880730a92155c1ab80e5023a0b64182808716323aec58e8b6a931b000c2ab89530d8212cc00184ad018201f422784450682263476a8f0f00ae302402282bd1e0613f42ac8a2318353026040854903ba07640ef8357004a039408e823505b22c6475d498d968228644c6805316d6048c0434b6b909a214c493893526c62daa4c6ce3b131a015c8eb4b41826a45224a9c003095a030458d804512a6155c08e807d089e076422281db0ab20d144a391bf0586108c11049a99cda048c71949538182000c2568b1b008a010c360895313524cec2ab8e889353000c06086c11352213c8da91df097601e42568b1b008a1b0407b49a9895a2c6c02180450d82254c385808700a63a442b4933b131b18d431586230c6226324a9c009126224d48da91df10a612ec043805501ee398c40a8e7e81ef05ac07b489183b63b0473b86c31e8a1b94388893123be48840de94b486b322d47678ed31da21c9c3bb86d7248504ce7608e770db60e641828265076a0b02001c0c10102000c393813306b2009c017802d010207640ef854901ca0c147608c7f1d8d0d660408359112224b608e835691230d644d4808103b2077c2a48357026a039472582d9060a014c7618087112224621acc0810e4e24b42a48358925b011400486350c56188c31882d9019a24b48ef89191d8a26a4091855f1c7124b61f5884f11d2021c091934319010fae0ef81db00b2015c0298edf1c960cf408d4359808a010c02381d903b6038c08e8359109e021c02c805700aa39ec76f8ea303864a5478e43598102477c1ac8e771d821b0c1238751073a1b5c7a44359a3be46d436084bb135239ec761816b82e2091a099c0811dfe0164099816b010e213c8ef83590a92067a1acc08105b20c1448c8eba82d707640ef816a8267016404081d903be04740998027005e037c2a58efa826704740408357023a0d62001c0c10266000a1acc6e9010207640228ebb0a92038c16c83ea8267047404081d90266016437483590a920d5c0718027008a0b6476783eb91ce24621acc6e9010207641ac854924ae038c0138047008a0b6476086c327e10d663748059254a4cea099c08103b23d6c2a48357181e038c01380451e6a0b64761933b23ca2462001c0c103ba07640ed8133046e24b400189a91eb61b941ac933b0d8224c449a91b510a612ec043859300a2015475181b107d63c740e192bb1cf50d6604081dd03be3cd42558047004a0d6402893d092a30b640724003846e02040ee81d903be009c001802f005a254c1ac92dd12a201c401284ab25522c8618280fa86b318d40ec862b0c4618c40ef8ec506b23cd24a9c1d903be3d141ac8ece92a307640ef8e4706b238e2496c0c1010207640ef8b2102d7009c4964133818202040ec81df02661bac0b58eff075e48dc496c02f005a3bec75d83598a960c14072416b82661bac060816b1eb60d641d7c027246d0d660b58dbb00ae02b404081d103b2077c2a4835701ca04d41828e591d9e00b48fe808682d71bac02b831924720f92099c0c1010207640ef8edf1ee63ae4182804501f7152407240c181020234058800900a22544060807102660d6407d8e0b0052)) (q (ReplayFast.packedGroup 6 0x370402e8271113a477c01881a10aae2e2c4b841a1834225f209fc557027d067e6ee852b0a92320c0198dbc806303046f4800301020b641818030827f378409f84ed0376374492680810e4e23a48ef819f018237a400180810aea2e2c60782d900630c046de8dcd006224620cfc003010237742b6819f05b20c0412441bb827e13b46f081a1018237a400187eb1bb20a641f141a180060c4419b83571ba104fe0408727018237a40d0855712e21b6409f41a1818237a459e80810e4e1b5c3bb8aa3153e1ae209fc4ab0c46217c007818701f315043a640c181021b3c09f86f91466000c04086cf027e06846e686f90e4e03046f081e31ba2493447480f91bba142438b413f83c603046f080030c6a18ac2b5813f037647cc6f241bb9bf2374437b806503ba111422581db1bb20ffc92888a311da13742e485cb1b9201bc0dd413f818218d4315856b000604fc0f18dd11bc2020436781df03b61bec122811b00de372438b871909da0acc9bb8dd8848b1bec0608de103c6374403280810d9e0c44519889083c7030404080030c6a18ac14e83350489068615493a281f300e48da91df2872064429582d90341000e0f180031bca053407c41d183ba077c50089ff004903e61d7808101f2098c04640f981f20ebc0f180810c5618c4036806b0116019c03485eb03a21114227833f03b62c3c5808b13033616dc74b40f983c63c0c0f1850d011a02c4222806b089e019c19f855d01f201b4315863100d217ac04081db0af62d142dbce93062e38d22bdcc4524091576036862b0c6201a42f581db164a16dc58140f98a1a0234040857b00da03e2145c6cd051514361d78263010113fe03080631dbd13ee069874c82d74d849b2893123be05aa25cc401237d0fae0df8dd883c7000c49b81e3028e49021d7c009007602321abc06511210a2e01c828a867b01948b64289916a0e749f6426382860d5a124cdcd032300e4366922681f318d431580670ad502be0ee81df13f227ec01240038102000c07c84ed0d9e22dc04080af01f2098c001819104923dba0c8c2630321074608e8357016106460ec81db1ce6305a09ec813198903e609e80af0006113c22280f9095a2c6c27f8559067e155c50c8cd481f3020400180af075e092419e813d1e6a074404680b100a2021c426892701f201c476f83e50abe3d6a07cc62b067a188c31a86310102000c05782491e6a074470d813d075e02c40468051010e213c8ef90ff1d8a213442e89270946113c2228e4b051202847ad8345161a0c6c76f80f9052e01d44fb81911d45074604081d903be15241ab813501ca0474725830500a63b0c0168087109e46d40ec81df16320744a1c4289851215ea19ec081000602bc19e83af805a00bc0ec81df04922dec5908ec0867b01640578003010207640ef833d075e09242a48357026a039408e82d9060a021c426922917822c6472392e91e890ebe19e808100061b3c39383af0a921d321d7c0af067a02040a381d903be037c3a580dc86b30064927433d8102000c1d7833d0abe0a2604686cf0df21c9c227844506b20cfc3b7856d05121d321acd3a3052e49142b69318867b01640588087109a249c427808d094a04f400186350c56188c318833d06b201d491b868f0d321bbc71591e71d624044050853d02a6070438d43af8102000c2bd80590162021c4268927027a1b3c19e946906b3133c4ef8a1921090cf6058808d00e24b4c91b86ef1dd90a2e91591ab244d04f6001813d0a263c0a09ec081000602bc1248efb005e0a2c77f833d00b204f4295854901622a6209ec0810516000c78186350c561a342c0813d0af615aa124c50904910cf627684f109710a2e7818003051602020e8c52b12a102be00180810012023402380af1df607442788eff1e060a2e37e850c83a302bc0e882631dfd0746004808d008602bc7368081000601640e18ef711c63b5414586f903a20c44448428b9daa3c3c1d7916d1c7d02be004808d0086009c0018081089e1114131855d0dfe0cf41ac80af068a0a2c1508a1d07d6070c004808d0086009c74489a9144d0fae7968e430dde5132057c0810006157437f8009011a076422281db0262088c11085731e2a02ba1acc6ff0012023402384ed1ede15245bc8753019a36da19ec0030aba1bfc1318009011a011c040850d1ede0204001855d0dfe002404681d1067a098c367850d0a924b5c06683eb05b213ec0228043008e009c4a4884f23be0d6473b8ec121963c621acc0810006157437f8009011a074419e826300221b3c286854925ae03341f582d90eb201140218047004e24b41ac8b191d850d660408087246e213c34786f3236a477c9138ec106b2399a2aec55d04c6020400188e7001202340238edb1dbe13c40138eed075e1bbca268e3a8abb098c004808d008e000c040826700ae15747b788e7075e28644a4884d124e0f9413886f71eb525260138087125b048c727492b8c5611148ed48e78012023439386f91ec61db40e8455d84ce098c040855d0005224637b926a8abb002431a862b0a1a1be42b583af889e11141a0808d03be076c09a811a84c7000c060c0c10101074600780110d9e188c393876f04c61d3406c874e82671b34a0540f782da0792060c6fd0d9e13fc38b40038102030400184ed25e22db407b84f309ea25242a48f350266) (q (ReplayFast.packedGroup 6 0x1e941e04c1b915e21da60bc17702f6009209fc18f027d30463938308981f03cc5fe4c09821e00924afc28f12be01c40cf4bdd86a2338a5eccf9512be01d41054bc1833a07225c5c2c508a92dee22483be821b04340124b6f9a6a066c5ee4b6d870a1e0a56dcadb15be1ae21c1c38300492dae32f81f4940b1f1c5024b4586a6304a5a0c5230a4a0b5a080d19902021152592c46f16492cf612582bc964b11b465f4b23870a1152590c0f303fd2c765d581b91b0d2c6e350869d0fa52c66383807a962701d44af4b0da2ee12621d4c3a905e52c0e02384cc9603006c0db4a9f86a2308254cc77d0d71290633e88189467019c0cf4a2781520b5a512c30914470ea422a4a1d8d02124c4104a198ed21ae2502c7c10d7125c639a897093ff170c2de862d03de15324fdd17b04e527de33681fe849303cc12449f58ec61cc24efc48b08a926ae02293d69353068c33681fc931b05fc06d81f492fb1934a4a497181720bba4aec3812779254e12582c292a311ec89a45418cba150238ec5170e39252637591a08743117c1d044cb8dba132a365c665230d00c6365803092770d44591493780b250ca496c66d295d239e230941091c701bc99248b780ae461245ac03927bd075e02e92c282af075c0ab489188ca15ea12fc46904bd217e032908490bb00dc45a481588ce51d238dc5dd23f51b9e391875c8d87492c3ed87e3225d0fae33f83ea82cf1b6c0b340fb8dba03ea34cc04d27b11a3e330880a8c630abc87345118a224dfa2fec079246116ee026927c8b6f121c90b934d103915062a091b68af7192ca55455d8c9616e4a55453d82fa07d2286c64502de11a40f4427784ee49ca27fc67522d1138622c83530931132e262865f0995112e32394948373192c0dc43eb891e046410543e38c4207d21f0ce211c3e18da1efc477082a06640fc8889110e22c44639180879306b49c143afa42a07f219cc44306da0c2219bc1ff1f9204b219ac66d033607f214cc48922cd0a2634084931039098e224824b0611097e32681ea849306640fc424580e2497a0f1c74b031906ee3418228837302dc0f541a1877a05dc929419f89264da20c0c43d08da12641e4832282cf0114182826482a704c494e413f87c210dc1ef413d80ae4d8a07dc04b0b75030601c86cd097502ce32b852127dd028e03491f080630e741234007814603046f480810166002442f8de1000e00c402886e301f502ce0518de1000e1a740608de9000602040ee844b03be2904059897109de47bc023804b0a82379449d8dbd1b8a059c6fa83c3073a06ea059c0070006028c6f080b30dc600c407dc8e909b100c600386a70d3a03046f48081236a477c0cf80310ea102ce032805f1ba20cd46e040a3800e13a405188151bc9028e0038703088a18ac38388211bf21c2c2258dc9080e028c2ac8dc0814737441eb8df1089e11140748321069204f2003c0c1027e37c40d084ed0372377495784a30ab237946e088991b92001c6e6822d0072028c05980fb09d617640f18df881f7016c0608de90dca02040ec81df001201e49588dd11b8a0c840a98271113a477c29e8031014203ec6de40b3800e068406081b9255e379444c8dc90ab2370409f8df1089e11142258dd9016601e46e882bf06920ff419084e0816737640dc81a101824abc6f48de509da13ac2ec87e31bf1028e0608de91bea028c3f48dd8814737d40dc8ddd000e373401c81a109da03046f492af0ab237046f288991b92016c360813f1be21b9400181dd03b2028c14c8dd1064209c444e889f236a477c4308919048e0e3c1ce8dc50492060c2c98043097a36f405c80b301f9028e6fa81b91bba001c6e68039034213b40608de9255e15646e08de51132372402d86c1027e37c437281dd03b2028c1248181048a060a0c0c4ad071e06041238b1b111e37444939346849307740ec8185048b002427585d90fb637e2051cdf51b9a3774311844b0c6237142e283c30b2a0e746144007834203046f481b9255e15646e08ddd1bca22646e4805b0d82128c001808103b2188c3188301048a37d412482a51356028c1cc8dc50b8a009c6de859502a602846088b6f140a001c05d88dd0979092612281a1018206e49578de5113237242ac8dc1027e37c4001844f088a112c6ec8249052237441a483fd06420f2c66042498102000c18086db089617f41e0825e848b020400183010db6068406081b9255e379444c8dc918f237141f582a52959078e06087df1bd106e604081b91bea1b642a081671bc906e60d084ed01024bc46de84b30006112c3c281b91276012c0268dc507860e742a081bb83b22e3468780b702a22cd20dcc1a1010203046f48bd910bd06860608de9027e37c437280030102068418080311b9a477c36193ea834304fc6f880c11bd2020431181b9236a067c3a98de5037623b449a880b034203046f486e502ce4d846ee41bb9bca020409f8df1034203046f481b9236a067c3a886af0dca18ac22281db23b61fac3ef8dd91bf24c043e687cf1b9217242ec83ed09fe136c6f0419f8a82067a0dccde5126203046f486e501021c449b086c31bba24ec63f41a1818237a437280810d761b6436d86d71bba37346fa81a112624d820d0c039051237140ec81b8827f03046f4813f1bf21b9c0408727000618ac222881d0ede0c4419b83391ba2) (ReplayFast.packedGroup 6 0xd2c16380f303fe240423d81d508ce3d0444288891b6e22c40b2817f065236743ac8645242e462433c8da69e8311ec12489f71a723cf63e48da69e73083c6074f3583ea02b40954f2d911610fa5a0cb4108a93ca659082491a793c763ac947892cb0b1c4b24f19814a11520e3c1c71769361e25084850445071e0d08ce31b0e071c48b880910161ccc32e8cab1e0f119405a834f058e3c6466bccd705dd3bfe13383fe9b0f361c5da4eaf8db6469a09fc47d115e230c09f4e59882212626c3cdaf0342338c78181c71e1e02d41638d8707023962134c26b04d251b2037c06f0361396623283bf078208f40b28e589b0f0b1c05a846503423c0c0e987ef12fa21dc43e88ab05d208f469c83bf08ea361a72cceff03c932b633d820a99173bec6ae4bd98a420582572c1a1191620ac65641c79c0a071c08e8ae525221fdc243919915be3c520e3cbb515ca3c743d087850342338c0e38cab17b202d41a791708b0f191c0b7859e838f12140d080e901e203b465581a1071e4eac0c78bd9016a1194163834f10fa21ec4558873120a0bbc17486c71b3a191c116816f038e166c04184a90b0e3ca2572cbb519c639cc7438f0f1cb2068478180b51d5e3c1c45782c7090a039c572875906520c9c23a82671c9e34ea757c4850d0203a41058ae5890a076c3fc919915ca063c0d0811d0942039c14483730ec21d9c3bb828f0d721b7c3d186d11b3e0afc0b7844b00fa21ec43981c69cb33a1c6718e731e1e02d423282c703423c0c0ed84850ff2466408e897d10ee21f443d84a101ce0a2445788ab10e60dcc3ac87770e020ba411e8eaf1cb20ca4193807d08ea099c15f8d390da20e0456d872f08a93abe56f87010eee1a04074820b031e0a3c3b086b90f461b4475782bf00fa071a794d22d048d2596233881512ca25c2792c7070f9d390e23a847d1a79198e453887708ca02d478c82ef0e6606320ffc47b22ea22bc0ff83290cc6390a78ecf0f19c61e840d08eeb17fa2ed4079834f1e3a368432391729e3b2c84442887917b13c66232844b16393c5675194769e1f06846554f0b8e121f3a783c86302553c0e1a78caa9dff335c1744a8b91022a2a776c48709413bae23d847d18013b9e31786210b7d38ce610834f182506860d08ee70cc2076471987f7023a3bac3a08eed0452124c8cc8ec69ddb3bb477dc82b1b613bce340918c9ddb38cc6ae4eeb8342524c77348218df22082773ce331c093b8e3db8edf8b0a0ebe33683ae9db70b341af83089d471d847514ed5a2de04ba769d36b039d3b2e3238eca9c5f4994004925884fb09f401d8e2e9d9f191c22d8ecb82de07a2764c44907620c22763c7f70512039c34087011ba12a7e54f8c3c9c67318c1b58425023a1284125842506d6110422184851c653b16a0284a09d87157c0cf4ec18fee1984347949307720eb499981f49d770ee40fa4eb982de4622758c48306c21282757cbb502de3672755c48509413a9e33e91db103a1d845024ea38ece526a74fc79f0e8e2022143c013050d3a5e05b81e69c9711a40dc4e359c6a221a0d0c1a11c96121c2498e229d2311a48c14e4b9bfe392c0d0849b1d213a4e37f82c29d233a440d084850886110408e8c63049638ca748c49d03413a2633c948a9d0f047411141a1834236bc741d1c12421393e1c083fc9c8f02140e64e3590e607320d0cdff03423572519c069146506860d08e15884a318a545c96910090f8e17d845484fb00ec04941a19c8e37fc08e8e3515162a1c70a8c3d04960f8c1c0827d077a08ac0bd81a087c738d408e82291bfe38d47238e15187a092c1f18e4e9c2b38d4723811d1d06092c15c822907c70f8c6ff8a87151604741158e150343092c0d04e839bfe30f471ace470941068671a919108920682727c2c30dfe393c8e94e7f8c36187c2b54e4f80e2393a73dc5210ad539de0cc841520b225ac85a48218df6208270dd21f24ca0c2a70ac0691c290f8e125803d0076386a1d4c3a905fe0ed41f1498d8cb62632739d2111b5d395e326850d02de395a736c6fb0f9d399e005811a9cc71d64a3b4e5984be45bc0934e57a87a4622729c8c310ed391e7238c629c9f01d49d54e4b9ac2208c6d74e479bfe0dac6ae4e438eb2476a71ac0d51c6938fe03481b69c771c0495387ce9c6b07bc0638383077938ce1de93e7232138c68168feb023e417a717c01301bd38ae035925e9c4f01ac9df4e23823a08a2710c0d5060d04fe710843d06460c940748813027e082a710c3d907b6063c409820b01d20caa70fc19907b9386e8c88e1988920ef270ac0672755383e337921a9c1700241434e07810a312a702c11d045537fe4188dae92bf1a04249895e9bf333945ff82491a751cf622483c28e7722ac44446918e7a1a4439d4df5886612626f6c73310113786290854d0ada4f0a6eec6fb057d23ae27088eb291d37468c681869b9b09441de4bd99956112c6ce495f92be2f6450e4dc988b606e26e2c441077936f63fe82d108a92c863378b209b77019c04b4db78fde22a441c897106f636dc6c84c0f981e338a5b5c0db16d536e633e91da9b6f0ef432f823d28fe07d2604c1151811361e1bd88c89a6b11ec0ff4113822e4cfa086c1130219035e0bd80d693ef03cc23d89f699bf523c66bc8ab10f93206074819e970b2e140dc8cd698df337c9e38cbe98d7)))) (q (q (ReplayFast.packedGroup 6 0x61c32c8bab013a05c420d901ca3030b1c24284a1069604740ed87f72332198c071813f014a117c0b6841b03ca460480e4391872232aa8c5c77729321f3a8c2c16d08ca079480d918190fa02744558659291a0bba1c8cbb518c60e446718e43016a029468c82c708ca36c43f8916c9c87390c65f847919cd45b60e98d3902da0df443f81e48723119c242842309420e446d8847d19c50e461a580a51a3236c4211839119c545a620d83a287231fc405a846503a6029408e82c701ee21dc43e88c911560e4417782e90e660e4c0c691b701c6196404e901ca2cf0d942419161884612828aac0e32055404623b88c322ea0f640fc826701d20cfa233c4671d0d22ce459887a88cf119c702433b88da1382054c33b0151119e2338dae990b21dc07b446798c62ed46558c852022119a640c085025d119e4be887b117e21cc43b88af08ce338c1a782c71f261e3490880e70eb2106c0b683a3039210dc0c78c810651404624291ac872310f41c882e89087230c46482c507d604640c7833f04ce0f620b9c16902e6210a16dc2db087d32167c990110812108c5da8c8508ce02d44be887d10f622ac45f8ce3069e0b1c0b682ef1a7220048c543558dae0d52808c40908464554642c0a516fa321463d8461208205b41be9010a2ab47040528d19176a119c4be887b117e208c8a4cd3d226b0df43c6816d0745439e1c38454865705b476988e6864f0cac21c8326a1971b541875085909203da6d4c47b1b51410632688e683d31184323817503d126a623b89a8a02321ec45f878d07453ee616688eb891e23aa7cec04d27b93e660d1866d07ba51740fe4f93814a34627c8c6d10f4d3e368d483a292cf259c42488e6951719342348a8b04bd3e2618583091f0301149ff4f7d803a003c06f4f798092207a7a0ce0f1b6139de36c851a9c2b123c8e64a198ec628622f0c11907d619fc8c68b230bc21d443948161184315ac26f8580814b385473b8f4103b21fdc052811d0452123c8cc8c2119153dce394856a9e83381470ace151e813dbe2a4818c9ed700240c24f639fea1fac8024f5f80960ef27adc81f1abd3d5e01e82b89ea7162c31b4f49882a34e20f8c1ef03e13d16009800901c13d06052848309420d9463145e187d619fc290856b0c6e17840b04f398cde11fc0fe4f298f4219644074a1388fe284a692c415083a349278ccd5f007e0ef2787d28b24493c1e39a8d9081930b4c06493669d0711b424c4e779b5e3a0c0524bf7833a06645fb46af8d5e1a9c3e94e3390e6221a703d48b103619e438487d29bff149c9f74d5f877a25c41304c138db61d3a5d1c7fd259d2c8e3b2876b0d7123ae08c83eb11d601d419f4ae58ff62c8a475c345067e1c1497043f79bfe35720e3c65723d904fe5d18b7d016e327a054c0a907ed029608e8d5f0fee04fc73b81d90452029424981a1a3323082052c11d027e08a46af8e7703b206843fb81c711d60e0424584550cc2524c34780a51d7523ae6098ae51c8604fc6af8e770cc2071c20494930d1e1ccc1dc81f5015a23ac6ae4ae5827e2b92609c11d027e08a46af8e77148a304c610c66103b2524c763872701cd304e09f8cc91056339a09fcd5f0fee071c0d0811d09364a4409f866129261a3c1dc83ad1e3207d209fcd5f038e245c08e92910fee126c8cc81a1084a127c20f8223184204fc07382891826198c5b88f071c0e37b2331c65d031a1cfc763413f8342071c20484251abe245c610811d044638cc24d841f1c863c3c1638b7118ca30d462d81d308ca198c3f8816f0896232443d8873039219fc1e8813e9cf705bc80d4ba3816a2e8a6afce771cf6083c7948d5e9e6b063c6404d5f9bfe357a794c8311cee39ec1078d5c9e2b28cc04a40d78cbe035a787c425182539ee0e3811d1c2a08a273bc1c7023a38541154e078e0238cc0ed87f90926466408e83b9075a1ddc8ee84550e5e0b5c4a2800b0026007c05480930d72067c3d186d126b6177428d8b7118b6381c0b78fb89bf31edc9e34de18b1217142e085f725e137362c7863682f705ec6e64db78cee39ea6d4d175115e07e4191818f19cb099c1fe4bff910e22ce43981c885d71e140b2918883e325c48aa83bc838f071c0ec81f10ff222cc330949305d6124c07391990e4e3b1a459cdaf106222ca4b8c3bd0dbe0f020f8c1f112e23bec6b04971905622ce0f88d5c91170e044ef42eb9c4607c60e381d903e21fdc330868f05d6121c8cc87f726423c52175c1c7041e2ff40d08ce31e0607c40e3868f0f32524c36b8661122e1fdc10781d9023a0bac250919906e6222c1c09041014a1cac16b81f50026007c35c827f1c9e0ffc3e5927091173bac0798f291a7222244438199082a219c43981c902ca3cd2175c0f3023a120469c849d1ced07c60e3820f1ce6121c250834b1e1e338c16381f117fe03cc23d867d242e1d6419488b3111627dc6fc87c91b5107c60e3820f17fa39cc7878ce308ce1fbc16381d508f63d04442883906f63c3c67182c708ce071c739848709420d2c6728f3903fe229c4b887f903b2499c1df83c105d607c40f787331bc23642175c3bf08aa08f416282ea99cb071c1078e73090e12841a58f0f1b6e33945ff82c701e611ec33e9217103a1d643d8832907be22cc69d888b0f9227dc6d44db7838e083c7398f0f19c62ff43c284870942) (q (ReplayFast.packedGroup 6 0x3b6e1bd878503251e260b687889a231e2c68843918722318a6f6c7851bd93a1e18181f49ce706b41f54e4386060dd270fc65b27dd38167a293e09b430c4c1ec4d9f8e0e48ca6c9c171231134b670787b51a3b221c4638c6499cb11dc23f8d3c99b70b1c22f883898cb0df42068e1e986b118c4024c2b86fa3cb21c8ce73186a388c041839106d62df40528d191b62106c6324391872230ac2418365094210246328db0997f184490d4c65814a316e68c8bfd1a723d041be847f0f6a0664a2f4c2b872231946d84391a9261a3c0ec848108462df41b28db10fee1fc41a586d7014a32ac6718c0f1a322ff462d845f058e3bac50981d506f62224615845511621ddc39582d707221eac3a88013003602cc0d94c218cee3082642c40d074531be005801b031131960528d191a720df462dc7f1014a32ac6718c0f1a322ff422f82c71dd6284c0ea8f2c986b020c1078c8a98572214444883911620dec77f832297bb36bc7838caa970b1dec50c40d9849a03625b8c6db0e99064e230819303d12c7696889f68f03007400b811a873f124c58e4391887a0dec672832281ef05b40e440839c0a020c8e0811d04460e7c04180f7014a2e1431c86590f02316c5b88c2b03d205d4230887b117e24145ee8c3506fa103c1c84c5f881a0f725eec7c918be1e448c447818f022ed256cc5dd05951e060528d19090e0dac250840916fa2e1432c81e308c22b640b6887b117e1e0465f8cdb06fa0e423c0c36b16fa34e423a8780970b121c58ec7f903b646648db87411d8d1e061be8461090e0dac25084090ff2076c8cc82890d02078c56f8d9102da06e443b887b118622fc6fc83a31b4e1e143df88090e8e16da1cfcc631e060e7c5da45e18f22367a2e1c47527190e7e0528d19073e36ba28ec70f00fa0af2233d1a911cd0e7e5d5887b117e106c23091351a7105a6021818281b3036418340839c0a0474041822282a71e042c7838c810705a404180f718ca0d7c2418b850fee029468e8bb708c20b3416c81db163a1154233837b02da17846c9864b016e06e443e887b11fa22fc1d1839f0f0a1e4411e8da11db60c1c32c87330a6a14cc28e84b3116a4fbc0a984ed0c06170a2f0c4610e9646541858785015a17825c2c0a51a3a04741118bb7163a34f42068c7a82d305a46314a5b87120ffa0b4c1691c090e2e3fd838b08a9008e35a80230719210e00d800d01bd0e9600d80de82d304741118bb5014a346405280f7010639cc1d2846102d206e46c84169814a03dc0418e7303b6120c16687f708aa2c741d2837b10ee106c23081d309060d7c3f8884310f622fc439887d11fa106c23082d91a5a02dc0b6839f074608f43c88edb0e6614cc1f588b5031e05a2421c47910850e960ed8483059a1fdc22a837b23320d7c46d874b232a465c76d87850ef602b411e87ab074a296c5c243a588c20e9484288c0874b11840b683a4975711846428dae970b195c0ed867f0232148429b8b230ff63d4a58ec35f059a046414c4ad988c207a458e408381063a1a3c7d1df244d1e260b88baa8107020c702443f846a08dc15d42cb8abe4eaa164cbdd1ab909a624284290941020e6318f93176a03dc7818e73083611840f180831b2634f40dc837d02da21ec45f83a30f0a1e4409f8da0810702941b581e308c2074c72184850fe2020c5c28cbf10ee21ec424837d0f6a05b446188bf087e31bc1d1839f058a1e143c8823d19b60c24183865902a63782041c1e30105064e0ba8f8c81071fc42308e43010634e46c8837d0f6a06e405b887722da230ca1640839c8605b43f8846115b22b7469c8d9106fa1ed40dc80b710ee21f443d916d1186219c45f82c905960f741ed83a303260c743c78789024e020c134501d849a0364187415382a6010c3d493aa9e0703dc708c36b16f936ce01d80de993f1a743b74c8582da460a193c267064d31ee0b684611b6645248d4918281ef03dc655457b8336072207bc0f71c09119e2078d3c81ef03dc5da41c58eee1f3a07bc11d01ee088a0b4c085038904fe32c880a81ef119409f848308ce029407b81690696318c5be84a11a32364469c84090af60df443d816d117e0e8c3c28791101631c632c8d9c82d3029468c811d08ce04fc07b80e318c647041b280b51c222df42328d3918e211e46d8415782d2055a638c1d309060d945be84a1081234e41f5811906fa063c64288c311920f641628267067d03de24187f703b6466405a8465014a1974331880b0f0a03dc1a58c6316fa128468c8db11a7210243f8847922da05b41d091a903c917867c681e481ef029468c80b508ca03dc32e880b031a1d1439f873309061fdc0ed9199016a1194052811d10fa22ac17782c508aa1dec0ed87f70cfe0fac08c85e1231a057c90c8b2328b20a141a44b7d8902458209fc13f1d0d27163c4878f0d350e463c883a2863f1bf435c413f9c0a27145be80a518f61184233839103b61fdc24291990cc6327c0dc887d10ce21dc0e98c71023a038c09f80e705121c043408f03025604bc074819f051e1d846e8816d010a196404e90191c020c7418f85571192407c1be9352938b338c05284670722076c3fb84852332198c68c89c5176a0b1c1a780a5027e346408e80e3093e46124e2cce3090a119c1c8811d03b61fdc8cc866301c604fc07382890e0202948c089c50ec2) (ReplayFast.packedGroup 6 0x3fa269ecd3d0b890d0e1a182d6a0d704840918fa4a0cb11041df5063a60a15aa0aec15d0309416e11a905aa0c319844074ce5870a3392445c1db111541763209172a093412489e84f12295416e11c8308a0a741247fd905189de3ff2824c4f309ea44da6a6c63d0c763532816c6db0ea9404639980029fdf1b4436a83be9f2f42f489883d721e13e4e320863d0c762e827c8c7b517213d26a4d880e9e5b06146af4eab851e17a26c5c235046e0afa62dc23518b534f68f183c496bf02dc5af4d3b8992003c35c4d1d9a3a25fc1a6897a9a3b0d4c1a88a149a3726a45414d118db64292679c0410991339e3d183be974f18fc320863d174d33963cd925498f7002c004811a8b5b16b49ea4c6b8c7e190431d8bae98b708dc15c4c2b8db21312581c6d91605025e036803f012d303e44181fc96cb02e405a8b6498031fe41c093a08e7b1b54368925d061e0c24021873c97ef16249f7854f0bd50e0e0ec9199070611525eec31b062e43ea5dbc32122352eae354869d0f492e1681682e7219d2dbe31f863d0c76362a5acc6831c452ce6316856a96670f043bb8b0992e231aa580c08509ed27fe33285cc918b41a47fa811f206122ee0098b008ac311ec0ea85608cc7124c33148b58cb246da40bc1db230a082a23cc68f28de524a18ec147061d09261248c628593196490c880a84930b241b882190492106c5be841519e5092668c82c904260dc4124867d090e20748e0831c87b331941be8cdb11890c763d8831c8723066c5ff8334863b2ed45fe8ce308f62df469c837d18ca231443c88bd102e2eaa189c7910325092668c82490626102421182c9042611e4600831d04322eda18ecd3d06fa33940ea819908c231ec1c891751186486c0fc83d90c222324162831d19ce120c80844798626102421182c90426316a1cbc4791a590e4643b88bb102d0c4e189839104260e5a40bc46102da239c1d186390f0a202a3c7d175243515868ba88c3119207e418e83d8872f36c45fe8d191a72339469643918626092400d8b5916662ce423c8eab1a5a2c22189c24916f90b2600d8b568493006c1b88b5682f307640bc401b8036318a041c19b1c69006e1cb801b0696452404181d907221fe48e0867d0592485c24384a10ec21d9c8cc881d081210943d8817919c62ff469c8d190ac20c4c23a824906fa51741ed456199c62ff46d78d391a3211d40ea87ef08c630ac12443978722123400d834b22c244d200dd1491c460e44243801b28ad0d565fb8b6e8047008c5c2401b87221fe404181d9090e466433e92170e021d8400d81798cc2374200dd1490722470460791490036020c5be8391090e128421291c10cfa485c3b0870106aa0b640ec87f9023a0e5c2b085c90f7e205c0bc90651f3209142b4806f1ea646ac876911521721aec127845500c21bdc868923f09ba3fbc474802d0f1d205e1c8867d242e1fe404181d90b47196c2a893ee8ac31ec48a49180872f07643bb83970eae49d47c884c30b12164c32d86370ac21594830905d20b6414427788b486ab020c1c884870ff207648cc83550cc21a3ca4987770dae168a1aac01b0722121c250842516fa0d522f0c4771a390d561c88487010612848a481d9023a470433e916d242e0d543ab8179181e41921aac3912382452404181d90ff2303c380835520ca1f94830905f2602412c2f090630d9e469a2f0c80117ba34ec0598bf686ab47741aa80b317ba418a00dd18300360e4424385e128ad1cb620a81cc8bc30e4404181d90cc2524c34786d70ff2121c8cc87770b4719f43fc918d0b6d006e1fb801b0722164624394568037006c8e0839089871b7c3d343978eee1e9c34e91dc82f305e42f08d1a82f31e34688401ba2920474114849f0722121c1b591a9014a006c7c9839702f21f2426191cd0bee1d5c7a4906b0fca41ba0bcc39702f2130e38a92770a2616421cbd149181d05e604181d90722205c3fc91cd0bfe196c8c6870123321d840bc8a990d7214a43bf920282f3020c8e685ff0cb607641c887f902f21f9c3f5908323fe1b7c8249053072e34620bcd06b0fca41bc1aa85a320da18dc2908bdc8037020c1c88487014a0dac8d491490ff204742618f93102e1c044ff801b23ae467c6078590803707642ea86050cb618dc396852905ae11547968179003607d24ffc7d3263e4792261c0830722121c3fc81d9233204743e487c70f82180c7c988171f2e479438b869f0985164683487e720fd130e0ec85810aa2197c31b8a990b22130c36886cf13fd479630191d7a292303c8e6d26d20d146a68a4811d235208a28d5c423084a0e327a9c7811ea61ae28d4c3910cfa157c90b51958d7200441324e6780ce399c04a518582be11528c1c11d229208a2037cf9900dd006e006801b03b24caa8c0cd191a722ff46d3837d081a3c1a8b6c4870ff23e6433e9217103a02a49304f9780360e1c7cb514981060e440d0820f07ed38861268e20a26b470416441a1892607643fc81a087eb0fbc213415f87ea057a842c41b083a33ea7e2c79302ea3f1280fc3ef05953e6600d801502352a668c68a990c6d1f563ea881c9f2751dc1c84f5386b2007c08d4f418cfa155c90b466383b61fe48cc866282bf057c796c77f07193c1e23b8f988a7b196c06a853c9e0701d48e84eff83ea51441834eeb81e60cda590c47d1641))) (q (ReplayFast.packedGroup 6 0x9945b58cb31e663adc0df8e8e996711341e0844707fa1f8c76c8e9d1e3e39d41eb85cb19e205b45c84963863232f2282c7eb0fbe3cca137c03f04de018218dcf230fc63dda137c4ed23f509b63fc87d0826f256c18540a380c2028c276803f23f5028e15782a71e120aac7938497055e0a5477482ab1e4e3ab41e5844708a20a9c01f806109da11341fe80a3067e3c2472a8317094232da051c0672645018e030806d09da32ca030c2af00c6028c0308f548147018c1578e71052a4e4c7744061855e0a5415382ab00c63c2473889271e4e3ba403092611d590186030892507960f947aa826d24b63dfa031ce712452249c15582a7052a3b5c05180630dd604dc75494071e4504de99e86eb026e3a7471b831b1d6e0f34966826f1d4a0c642b48eb286374d449268ea4826f1baca0392871e664d449268f1e80c70a540518e7124523a5409b924b1dc2018c26c413781460a5474a82ab1db2113422383fd054e39c476b803f08a204dc38387031dea0d0477783cf1dca01b42828cb906364c8c71e4137895a1ff43fd82350d721b7c8d040a3852a0a9c1558e711dae396c49891b5026e1b8c37580a3249504de14a82a7055639c476b89270ff61fe409b8963267a09c41398311078e394473087070bce1f5a730d229124e0f9413983c704e20c4499e86330ff618a431087f90c5e39843eb870124ce479a730c5c909b6499c7264e51878e0aac72892671c893946738892724a2499c7304963826e0a54738922912c613647704963852a0aac76c9257248d028e2268447052a0aac92b83ff095a00fc3fe87fb0c4218bc11a925f0d723b7436f82531de2217473580a302b2176c9d24137852a0a9c1558e711dae249c3fd87f924d604dc38393510bce4cbc3eb8091078e3b9499e826f0622258c7284137a4d60a5415382ab1ce23b5c493813700ca49b493e928d06324a562af8f5ca51b09bc1e39266a4fb11443fd84470ff20c441a0826f0e020f1c3eb92738bba3d4209bc295054e39c49148451088e04dc1a08ee100be157c71e52718bba1f3209bcee100be38f409b927112c549ae14a82a7055639c476b9229124e4984935926d1dc2017c71e526da67a0194726526ba4d649b4188927300ca09bc1e68f64a4e7113422383ff1dc2080c0da92718b921352936c44d088e0ffc933526b9e3e019476c5267826e25aa930c03f0a0247ea8f7c7e31e453b5e4938ed723de3be292bc501265d47be9838e990ff21f8c78b8f0526a2177478091bba3de1f42738c2ab054e0abc3fb88dd24ae3c2477c87e91e261b7c3f18f171e0a143c77e91bb0d82164c25d85b5006e39c292bc92f05560a9c14a82af1cb63c9c77492571eaa4afc1578295054e0aac4978e5b1dd2495c7aa8357055e3e1c92b8f55052a3ba43fd87f906323dfc9a983c72335497e3fe87fb046a12ac37086b8a4af0abc92b8f8726a23da292bc2af052a0a9c15584ad1e4e1ff43fd8447089a08d43d883ff24ae1ae436f87dd1f05496e18b85691ca9495e77483cd08a2111c38183411efe0c6465c85051ed1396e3fe863308a618a431082351cb612b47c786e11b3e495c3f487e31eee143c7d052579e661f6c791850f1e613e3e3fe8451088e1fe47c78f1b26763cbc38191cb0edd3e3e25687fd0c661fec22986290c4208d47c78d9f0d721c0c92b87e31e99495e99d92558fc63e7a927cf8b26763d0a7c7c6db0dbe3e3c37591a18fd23bc27c7d1a10fd23e3a72dce5b0fd63c7c76c855f25e63912925c6e90dd63b82923c7e31de949163ed8f309cb7396c78f8f5d26761fa479b8f610a1e3d4272dce5b0fd63cba72dc6e926761c4435f8e5b278a3b7272dd3c51cb548fe6228f2a9cb73bc42878ee4993b48fc7268e3d193a396a91fd229124e4cf477792e91dc148f67728f05267a394291ccf551e7e13c46f552378d821afc7a552338dee075c8bd8190a44f0b8c913502785c6409a2ebc6890bad48c636e9160a45b2d6c39a8b4ea43f1be438282bca42b018c2e584dca4230ed43d7456188e2115c1be84990ac2234a902c16f11663b2a901c487103910b60cc921b081a2ffa12ed313128e09742448537085a10028fec02f0d8a12ea598c51516613e061db8f80a3f701a4a0051f383ae1c9442d889ea3df0f1c96651ed80524ce28f2c057010d253637b894c927314bc019893925f1477691484dca3af329c39a8d88a3ab19c4a1a51a9a0ca12827b5c0151ed5460e8c18c4ca34f110c250519f843206128c2d143100244fa8c1c085162d46068038801201545e60f39173a35e1a128b6c63b0cca4b2c8c451618c9e17d48bc5149a9521d343fe9334a26b3a4496881fca217239c96883349037124440d47318e7e1cc23cec7450f3a203a7f6cfed09ea13cc8854e978c963a5a4fac2d513e900c601a8030a22b1184a52444f889e000c399830aa227194ca3d510f88be51c22aec4650ab9420e03b9482871707741c5507d8bb6420a82bc3bf28560ef25eecbb720ae41f418c905e976f2f745db90eaa1db11940f54bfb8cce19a43328bfaa17316c41e050a588e20cd203ac07524e134d60798d34967319dc2f546258c4a2ce2841c07709d541be009800901b941ae38586b89c6338c48358faf024a4052581c54b160541468ea85e89fdb443c27891129fd341247fd905120093f9e7f68fe709de) (q (ReplayFast.packedGroup 6 0x3da2534c061010e13b491c81c3278629b47b449e180ae047ca0a48ed8ade08a2287c5dd1ed10c0666282a904da1f847c342a984da0184223844d05520c0437d871307fe143c22384a11a52104c6a3450f846a1b5418f850f278623b42d887e10fce3e82476c7e11eed143e3f0850e860308d436a831f055223b4136806300c21ff43fd925f0d720c044f080a314d238de3f08f6494d31fec3fc927093c31fec3fc89e124e61f324f0cee1088e11341ff8f65079a29a42898f50860327842788e370fc23c5c77a8301278a3e7a71bc9e109e21fec3fc87cd0f9e17242ee83c71dca4c5c4a649e18ff61fe476e86f70fc23d343e687cf0b9217741e380a3259a4aac4f048ed998a09b40318061046a37ac15486d5063e378c476925f1c6d23b66e986f700ca375c22884470ff2113437d86f907fe37ec1a08df324a20f3418c88a3052a23b4a044e37863e378c6e987fb0ff21f846fd883d24e2028a41ec6f700ca1fec3fc87cd107a1f3a18fc7fd0ff612b418f4cc58fd609b2661c7fd0c66114c31486211e9a3cdc651c4ad1b3d2eae3f48f748d7f070c740402b805200ac70143578dc21fec3fb85b10f5a0eec0e18e8e84e3070c73e426d80c601846ed8ed904e23c6c35f8f1f04da3ccc92f87031e5e1bf47938357125e249c45b85591c892cce3fb87db23de3cc42d88baa86af497c37e8f27198a0d5a35fc2711e36497c35f8f270df61c4c79993c31e4616c43ec8f308d7f09c478d80611bb63b6402b84f3266e0d5e92f86e30fee1c4435f8f31175616c479142719db209c478f83571e4e1b040308ddb09e21bdc02b934a86af01846ed82711e3e13c476c82a91df22ccc37c835696673be476c830106af4f1479743018ffa1fe43b7831106ad09c63fe87fb046a12b41388f270daa0c7a138ced900c601846ed826d1e661bd4226844707fe12b427a83010e063cbc9b084f5005e015c4978935124e214c13888b7010e0c44722811d12d50c063fe87fb046a1ae41298ca284db1fec3fc85e70e0e1f32031c0610ff6111c3fc844d07fa018c154826d1bb63b647938e9d0dd60c047998cc316663c6c9b08c791e3e1c1c3eb85d91e4531e63758057125e249c914938925992cce0308ddb05523c9c66180570ffa18cc22986290c4208d425586e11b3e3c7c99b80611bb60aa47938cc30ff61fdc63c8f311666092c2614c798dd61afc3884b338b761fdc2268c791e4616c45994cc389ea13cc78d8f1f0e0e497a180c06104da376c74e806305523c9c18087db1e6231e40de8e7499471fec3fb87db09863cc2180c063055209b47938ed91d3a4a1c44e91b500c2376c18082ff1e56385c6518f1b1986331627693c31e4616c49224cc38d7a3b6474e9287124e24bc65ec6eb0e21328e01486bd194532ce297922a84db018c154826d1966258c3f1826c954f1ff43fb8aa699733d4479d8f710e06497a659c2a900c21f8c6f54aa78602304a18dc5571be509b603182a9089a111c1fe80610ff61fe4136831b1e4a37ea18dca9b0e0e0c6a54dc4ad0ffa1fec3fc82350d721b7c4b18aa70fae176454d4aa78fd23e8254dc7fb0c521fe431787cf0bd9258e0e08eac84db113422383fd00c209b44b14a7989e613d479b49638ff61fe44b187cf1bf5258e0e087fb0ff21f3c75b426d80c209b46e981c11d2909b6030826d0e0237ec18dc1c11d6d09b60308fc700c60aa4226844707fa1fe4386826d0796372c75687d11d4a13cc34e86e30ff618a43fb862f0b9217ac26d88e9236a1fa475a87a50b62164c75086c125a909b637182a900c218a43178273114623b413685c90bd60c6c03084db09da258c2798ead247206fc9e18a6d8b663a124b1c4ed00c237ac6e584ef037e377c6e385b327850c6e75281c11bc509be0e08dea826f3da42798de680c7113422383fd00c2114431487f70ff218bc1608063026e1b8c37c86fd068217cc1378f331dea3c5c75b8f9f07960c646618823198909be7e38447089a0ff4137831b08a2111c1a087f91e023b847ae83cd06320a5218dc451088e0d0418d8e95079e172c69b431b8ff249441e688a311da4854759829506323a6214accbd0f663312137c451088e0d0422683fd1df23b6474e8f1f1e5e0f5c2e58962826f08d4226844707fa018416086d500c61ff43fd925f0d720b0413786290c5e12b42f9844d088e0ff4289813706360a54287cdfb1eca13c47a642958ff20a541e683d71d390c6e6e98ee109e23b7214aca790f6629b2137c44d088e0ff47918ee5095a18a431785f31d521fe41e58a7914da1ecc7bb41378c5218bc25685f3089a111c1fe87f914d22a6c55387bb1e663bd41e58eb68147379c7a884f11e75018e3fd87f91cd901863fd84470ff2113414a82a705560184051826f07fa018c7928137089a111c1fe86290ff218bc2f587d0826f13b401f844d26a20c6c37093c30a1e16cc1e0826526a20c6c2d9850f09da1144659923f0e6604da659c7e91d1a06fc75a431b889a111c1fe831b09de3a8478d87fb0fee1fe43f487cf1e961a743d281bf0b6a39e218dc44d088e0ff43fd87f70ff23c7c75281bf1cfa1fa43e78f610d3a16d43d2406384de028c03084ed05560a54031831b196632e471b87e31e3d38de27787e31e3532e67b284ef1e9932ce314862f0be600fc22686e12786132428785b30782) (ReplayFast.packedGroup 6 0x164015829700c2378c7aa84f51ea20fec79b40ff80b200ac149829704aa3c7c7aa80ff04a6130a07fc5f10b7600ac14b805904aa3d5436082911e020a4c78f84cf005e146407f86bf04ca094438d87551eba4cec4988935236a214c6418087038214ac02880531d4a0d9c7268203026a49923aac7fd0ff6490c4cc857515451c6e7ac87fd0c661fec3108e1d0a9a24e4172852f1eba28a4921426581fe1afc12a80591eb216ec01582971eaa1b041488f010ffa1fec11a8265232a01143828e1d12723d7235fc02b0522016412a82971eaa0a4c78f80610d7d1c3695e8e7c81ff00ac14b805904aa3d541498f1f099e16ec017829100c21ff43fb870d126246d407f8c830382164c29581c31d4a1d5473e8953049a49a2386c05904aa00ac14b8f5505263c7c2dd87f72676130c7ae824b1d5d17c612a805900560a4414b8f5505263c7c03085f10d7f254c261c7fb0fee1fa42618f608be3095402c84cf00560a4478081251c3a01140918e4d023a0a4c78f927903de09c212ac2350056143c36f829305220a5c12a8f091df21fa47894255846a00ac287825304aa093c36f870b0b76146426782930be21afc01582970526133c11a850f0dbe1464385825504a617c4379c9631e4d1afe35f8e9d00aa1c6c99d85571e5d1afe3f481c11d6917c6310862f113216f479192690d7d16ee28c84cf00b200ac1498f371e361c2c0e08ea111323cea28cc059005608d4370850f07f63d42287c7fd0ff612b4835436788a2111c1a2836724c5135e3fe87f718261d34182852b1b7e00cc641405980b2133e030802b052e37ac14987eb1bb50fee01582930522113428383fa86af0d5c9e143fb87f64f0a1abc5b321710166267802b05260a4414b8061089a0d5c02c84ed24724f0c7b483fb8b6216cc1e085ba80b300ac14b835700b2133c1fd84d711de215428780291c4a14647b444d787f6497c37192e487f700ac14b835705263c9c02c84cf1e7e00bc287884d2452016426c84d70de617247c383fb12c5143e0158291052e3c241498f2714d204740928123038607047128e551ed23a1475682030a1d0d5e01585f124be1c2438687e90fc63ddc1ab8fa08e1b00ac2f8925f0e120a4c5998f328be313cc374805900560a4c14887e50e1a3be478d8f310be2094412593610e3700bc4988935236a214c64180870a56047409281231c2e498c722470d8fca00ac3868f7503823ad43f18fa101f3177407c470d805617c41dd81c303823a04732871b0fc63a3a2f8c7fb0fee130a1fdc7fb0ff21c241fd87d681f31fec3fc80638e121f32015c063005603e415487e51de1159e3fd87f901f90a963fd87f91e4903e6030806301f200ac15487e51bed03f638385d90f9903e601580f901fa13cc02b85f081fb03e4493892f0056018c152856701fa3cec27a933b1ee2155c7a840ff8d8213d496a40fd8ff61fdc07f80fd166e3d4207ec0fd09da13e44a48f5881fb1b8422886210c5e4f0c4ad85c1061603f22b3c02b00c60a9411a82a90ace12ac370925f0b761094536870d0aae1c043b8cf610fb63d92386c451088e1fe41a08c7f063233ac4158cca8acf018c15480f9124e24bc4518853113a46d402b802b054a1ff43fb856709da13f47808f3723da25240178c831c3a3d6429586db060a1d522b3d2370ace13d4a2092d48acf1f947a540f980ae00ac03182a501f213d4279870d05521f7412985671dfa3cdc1f287708acf12ac02b823514da4cf41f28c7f0aae159a63fc7fd0c66114c31486211f363d746cf8c798fb63e7a536c7fd0c66114c31486211e023c4c6cf87db1e2d1f763ee85bb1df91f761f285bb0f5b3cdc3b8c5571e8d16ee2dd8301809a1144180470d9e0a0f9465c40f980c61fec3fb80ff00ae018c152802b01f21bb41f2933d0dd609cc1e3813d06221c3449a88530f5a00bc3b891e51f36397c08e85691ec225ac63c8eb48f5b015c03182a5005603e4376892f07ca4cf47a38e490ad24e4c79b47718fca00aa386d23719791bb615487e51e250aa63fd87f701fd03e60158063054a03e43f28f130dc21fec3fb83b70f5a16c478240ff876e130a07cc05707ca00ac99e925f01f224bc49a885323da03fc38182a90acf157c72642a98056015c99b80f881ff1b84716856727263d7207cc05707ca497c026802b00c60ab4152894901f21c047c58c7f1ee103e64a4805707ca4cf492f86e10ffa1fdc154870301fe03e404f42a9a4be1c3459b8f8a81ff1f6c92f804d0e1a47ac2af8e5f0b6248f207ec3b50b7500ae0158063055a01846f58ee9054a3c2402b80fd1eaa155c2ac8f7f1caa1bc41f281231146471c429934081fb4f1497982a91efd00ae03182ad00c237ac7748057054a3c2401592391ed2155c7bf831907ca227c43085591caa048c07e80a11c4a03fc8fc8eac81ff03fc0fb81bd1d0a051c287c1ef0dd900ae2768063055a01846f58ee900ae0a9478486e124be4f0c8f186e30a563da42d9895b162238940158f7b05ca04948f98e550ee2157c7bf43018a3231fc18542a98abe3952136c4ed265e48e2031c2a9198a09b403187fd0ff61fe411a850f060212b435c86df1f061f742f387cc8fbb1f747c3430185523314287925f1dd201847aa9239107a0c02287ccc505523ba403187f906021c1c7aa850f0fa20f1c9a984ed2826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x249c39283e5252a393209bcf0100c200ac22884470a2e1c749fa8ee1026e3d7203bc06100561ff43fd8235095a03fc03b8f3f1ef60e6436d8aa71c4a143c35c8f0900663ba437187031efe0c6413682651bd509b60928057284501de2ab8061005601dc5538f8b1eda13f41368567013d09b63fc920684cb1404949407784ca01da12ec061005651f412e80271ba901de00082351e861b6c03b8cc284cb12b403087fd0c66114c3148621046a0994927933b0db6143c6cf8f8f1f3e0aa43ed8f9a84cb24c48da86c100c200ac62684fd0a023db436d817309ae14ac017922a84bb1ff43fb902c84b7200456341738ffa1fdc5b840f99002313a03cc0331965000603c87e5000102668d8868480f305cc03c8f871ed209b401587fb088e1fe422680990d3a1f343e785dd1d5a0ff407c825d1bd503e60e08f26813305cc03c8f8704da3c9c7b4800100561ff43fd82650092096c38480f906b23ab404c826e84b73c9c030802b088e113477482751bd6145412d8ead07fa509a13ac83d0e023dfc19e8e5503823ab42ee815911c509967938f3f0f0a00ac310844d0c5e0f042e28e85073616546144001800201e41368f691f061fdc36f87fb0f4a09d47bd802b1e7e018431986210ff2099478489ab1c4a15342978c591046315a132c34b1e4e111c13242759e4e01840158447154e3c24132c265094217ec18f400184da000436087eb1e350006136802b06ce24c449791b5124e48a41fd80011e623d2c13a8df704b63ad4492825d1de109d63748936800348a4136817300c200ac11a86df28a200047a68f1b1cf209d491487fd0ff6280435c8709249a3b72000c6df00c21fec3fb87a50b2612ec000934287f7018401584471e763c8c7ba86df28a23a0401b922b02863c142508497187d050e01586330c5218843178aa702850d9e37480610e2109b60b9807900c20aa41368f831f421ba491b93e3052e3bc403286e90ff2249c91484db0b9246ea136c17300f209b43f28f86868300aca0742978ff61fe438483ed0f9d09b6030807904da1f9479f8e8510ba237491482970e12493477442978ff61fe43e687cf0b920fb44a68ee884db01e4030802b04c20ed434e842907da1f9441e8ee882e705cc03c826c82873db44d5814284cb3c2479384470fee1fe42508497052e310a0b9c07902e6099218fc49718710a5e61e8825188109d628a81c31bbd09b615480a284cb1f84793425b807e145494b417384b605ca130c0492851097601f851527ed096e15487b10a0905ce03c80a28133145404c40a38fbe1f647c1407980f2144c36a802b0e321bec0518f770fb23dd2051c02b0ff61fdca2880a2828714bc1f0413786820c6466a40fd88a203f2051cee70f49025e3fe87f70e99018603084ed00f300ac38f40618146025c03084ed0056113491c8f550d323e748f193c3131a04dc03c85b10b660f04082c68d02a24ae2051c061012e041427691e30146050c3468de6828713cc3468f50820b29e46f184ef1bbd028e0518061012e13b4015844d0286378c2778de7020a377a0a1c061014613b4015844d09ea13cc79b8f51020b1a647ce93c300f226342d885b30456127c1e040a380c2025c276802b08a20414051869923c6034c58881510615041604b814309e613bc0828dde8287018404b8de309ea3cdc082c15100f103f60a1814f0615025e276802b27a501e601583010d31018603c80ff1ed201e407f80611e7e1b8427682350c5212b431087fd0c66114c6cf93c30b623e0c3ec8f8680f30184276807927861f7c31484ad046a18843fe863308a61b846cf8f770b621f947d040798ff61fe479d807701fa3d3203bc7e30fb63c6c1548f4a80c312b43fe87fb046a01dc35c84e9046a1fec3fe84ad00ee1ae438186290c4218cc2298d9f0a1e018427a84ed0056114422387f900f2374c6fd8df309ca15641a48dc30642307c3d98c2480f308d4256802b08a21134317803f012e098494b932702c60094a33810480ef018427a84ed00b71b7c36d86c10946156402d805100ee01e40368dcb1ba6379c6f78df71b861bac2ab8df30e460c840b985671bf505ce117877307ae1a6c452827480b71a742ac86df0db61b0425184b30c66188431784eb0aae097401f8049008a096c6f38def1bee370c6f98dc70b8a07d46df854d20fa176437287230b2a14bc0508dcb1bf62e846868aa900b61dcc0b9869a84bb1a7427586df04aa379c6fb85d90fb637ea12ac02b0131018601580ff00c237ac276929281ff08d436a831e80c312cc276802b1ed203fc12a825d1d5a159c7c393131dd20f5c22884470aae15647bf834900c2395212ec567088e113420385590aae159c0158ead089a06f474283b504b909562b38f8705523e0c3b986c9094612cc01580771132176c8d9935f0dc615647748f7f1caa08bc02b832104aa0f1c13a889d113e24a443087231ef60e64712811f26a90956310862f23e21714a1f40ff80fa13b40158451088e113479386f304da01dc44c85db1f0e4d7c38590830ab23dfc77483491caa0f34030c3211831016698989d90bf900ae2288447089a0184015829705220a4c07f84ed00b21c2c2fe925f04ca0d9c12a8f6886cf13b42fe870b08a2111c22684f504aa379a132c4ed0bfa1c2c2288447089a3cec12ad1cb20fa176425c405981fe) (ReplayFast.packedGroup 6 0xfee1fd8af4888f05bc81043fb827a20a456f43ed810e15d44cc43c1884a128209ac361026904de0438575026e26621dac83515210ea63208366868318e41a081d923190e6e765816f1da50c060ed8300873318fc31e8ab486cf1a148d7911486b3220c342435788f6442a1a0c6410c7a26e219ec47b1dd50c7e8ba8d348637371425043018ff23bca17fc1e9287a166a154d0a503362ffa14bc199081a413213ac16504dd09c632f80d103e909be330814703e909b620f938e84cb19642e2425d86fa103c3db8f0684b719642df42558fee0764330918c83e3098ca1b41738702107c24083fc829305bc8bc405b83b2195402d414386c2465a09ec573010f021c551413982a2051c046413793d203cc5264087803200442769401010d04d62419234824b0b8c0c8410585c648ca07fd17b244103f6277910c812f2a444168af4810f12ac2568087209213b4351809681f319e431b40bd8d621aac35186b515b6028e57a882515dd025e3558716810f1a8c35584ed095612b48298717200901e60308e4a80ef0064008809480c302dc9c5405b8ff219d48c640598d3a1a9c3a840559fda3f9a029c6c7244d01363938c9f0e9900ce8db94930ca60892015c14b04510006026802b00023e7401983b71e46497c3f087eb1eee1bec7b4404d8056000401980530dc20984310862f0b8201348f4405380663c8c00080530a1200cc5d580331ed1014e0158061189900ce01580011f3a1134019850706ad00ce000802b0d320c0401580011f3a114c223869907520412017cc69104a319a002c1e10449000600080050e6600bc01980531eaa016c6f5405380561b5407f8de30a2e18c49fa80fd00a63d72019c02f000a000403087fd0ff618843fb862f046a00cc79b8f5509461b1436a805527920aa473e85c51ec221742ca88dd00b2096c35c40598dc61be437d86ff1eba3d9477087230ee608bc41d40558daa00040158f1f1ea2144c9bd8e36806700bc07f800500c200ac3fb803305523e0c7b484fd01f100ce07f8f6901fe018401584470ff2113427e86f318a2176c9978c4921063e1c3dd8c30805f000401787ad005e00cc02a805b063501560008de306823d42019c0010066015415487e51ec1015600087eb1e3d00ce017800500c200ac01982a90aae3e6c3fb80551dde25244988f71236a13f48fe878b189d015698983ed18f100ce01780550aae13f438780610056111c2268f2f0066226402c83fd1d6630c41e78a9a80ab00bc2ab8f7080671c1c92a402f800a1af4030802b0e461b940198087012e01dc0178efd1bae3be4251807903823a6478287f909fa176c62889fd265e312449487b91e2d00be0198077012e021c372800500c200ac02a8079236a1f9401784fd189900be00286bd0002018411a8f230e2224bc493802f1e961b7c2878cc325b23b72017c061005e320c7ba86df028501e637286bd00c24faa02ac0050d7a01849f58ddf000a1af4030802b236a01e46df8055135501de04b80870dca001439186bd00c200ac05e8931125e46d449389410dda0aa409280771bbe37dc03c885d1b7e028c6e3412580564bec4a34077855246d400286bd00c200ac03b88b71dba3bc403c885d1c1a39ac051c2ff242101de00286e50e4601dc117805704e60f1c8da80050d7a018405182a9054a3d347d084a323fa1e1c49440bd8552001403080a30fca3e844a482971de1028e154870f0145025e04380050d7a00040308f371e02378c04b80bd236a24c44a48ee1052e0aa43b840bd80c200ac03c8e1d05fe3e043d78f61076a217473e4097805e1b9435e8061005611349b08931236a01e46418e1d0a56052417f80e303e21eba043c00100b63c040a780530a2a3d42029c03f0eb200ac31986291b7615aa019c03300a6016e01f806d0a020952029c03306961b9400286bd00c200ac228844700a6377c388892f124e016c4c48edc80b70c6409e40559bce13f402d4053800a018435e8939006600ac99d892f1282014c02a83110632251c70640558dca1b9c002405380c24cec497894100661b9400287230056014c3ae83110632251c6e9405380560184002933b005e1d64019893510a6014c58b8123125e2504372872300a901de2ac8e3c80ab0d2c22884470eba15648e5831900a9014e1a58451088e047409a91e5010e0d140298055928e38f2019c0050eb21af400080611e6e24e470e933b126224bc8da80331bc647f42c980550b2601840158f811ec2217473e83b5272901560308f1f03823a9402a8f6110ba1c3202ac02b28a209c2019c001000a1af4030802b00662cc47a8403380ce01ac64e4005800201dc79b8f5900560e6470e8033012e3d545538f0100aa3d740028de31a220b6401f8061267624cc45c89f31c9a019c09c809280ab00ac0028de31a220b641cc8e1d0066025c7aa8aa71e0201840b9852b190623848da885b12621c9472683f124964d82002c02b0732387401980971eaa2a9c78086db00c21fec092800526763d740b980550a563b84641923b23c9015649f856d14010016360802b073238740198061126224d48da885910a6097425d808705b2164c0028055017a3a940f0816f1ef239f204bcaa71e0200ac1cc8e1d0db601843fe87f7012e14ac60982d9026e378c1328ee10ada482a132c12500ae4794427884d10b2)) (q (ReplayFast.packedGroup 6 0x24fe49f8a0e929b25345308791158525363c6878b14a925260019198928f041c19f48058c9a259c402493f905e281a49cc517012924de0078017003a076406e808c926b08e411d905b20221152499ca5d0f1a2baa498ca570f1a2b823a5c74b20b524be242919892531acc3528239046a3df43a6830c921305b44dd457f8afe2baa470c74d20b523661a98a309173155483148b7801e008410e8182913326540798a4890c307dc110485d8c9a442a2bfc82715e1004632786b30d5a1a9435b85890b7e15f42bf801090b705bc0b889ac90b3003c00e80dd03c63df242ac56f0ea1214e68d8a64909f07643fb9198909b02140e7483d943605b44d3483b891a20364158a368fd30df462f47e38bb6480238ec7c50e391f7e9168b1e803f07740ef8025003e529a1a2c3450bb20cfa3eec0a5168d1f6e009800901bd1eb64598e908e77068c20787b708ee45fa398c64b02de079c25a887d10f623f448285310c261662385c0f3058e07e439d82ee85ab0b5439846f38fee02ca321c5b71a4e1bcc219c21b167616dc6938a7304222f7c23886431a7e1f6c376868f09221e14660835101e61c2c43388d90ade107469784990866115c3d6470b825a021438547db9a8216dc4158d268c8716dc4188d268867190c53986ed0866124466045b78b6e087469c45b78b6e1c6e4148d408b6f086459d820f17be19a438d9175123e16dc34247d78d7e20722dbc63b0b6e34c23dcc7910b351ebe3e287bf0a051eb667a89171a611e1e71f800d24491e0e3348d348ee702d466b94968b6f18f4697863f1a7e18e43208b930f3a29cc4148d410d1e524c3cb867d0b6d1b968c486e50669111e26f8b38812f0b3404b8363067e465c22383068ee3107490247558cea480a392c5c1157616f238ec67910311c6e69a8711a3823302386cbff03f91c0e733904e886729cc2828d27083a03cc1a884331a6a1834381870b8ae634a2381c4b5010a165c0968869121110ce1a880f308e222248ba88b111a612642708433190e0ca43ac870d0e06121c693846b14e619f440c87b1106a34e432991b70e82061c3e2870a8e1b202c30d86531a721c3490b88351a4d1c3640586591a621a3c5c988090e8e186c30e8a730dc21c3467a879105fe161469b87bf0f06110440e470da382330423d8a7310121d1c370880b0cb234c430e8b6d0f621efc385c6e71a6d1c0e3858d310e06349ca3b8a730dda34e433481e31a5e18f43fc86310cfa1d843b38cf5103a05e45c9917303d11c2e5398659236e1d0428787671b711c0e53986ed0de720d469c46ed8cea194c40e86bf23b50bfe323817505fd1b9e0cd8ede8dcb241444346e18ece1d842814057805a015c63b82728d931bec3bf8502879f0f3c1e590ee8d8f42ec1e690aa8d8b006c4c840bf8142047c05f93448d7f1c048db8727030d05ae01a816a8d7b1c9c381850283d7049c8b781ea8d7319c49ae46b58cd2303c34246b18fa630043e646ab808e2c0c26686dd101d00460088d3a8d4700447a4438380220e0a164c01105911a6e0088c168d330044591466780222862318c0111d4518a60088ea68227004408945f180223022086c0110219040600881008bb7004450245d9802224fa2dbc0110b6d16ee00894a28b5b0044a4d4567802247222adc01128cd153600894488a330044929450f80224862282c0111019061e00881868a07004435c402580220092280c041098d13f668f8c7d0e6a343a25dc00109763af470982e71e1913a604a803d03e9136e211894689af336c46a44cf873a380a261c0011b9e0b8c6f744bb8002130c25d8ecc89870b8c1708e2889770b9470444b9a3ba223a13cc12104f112c60a380e2895f01048fd44ad807a4892255c69d0f99114e2c485f50b79079e0b781e684f30b8413c444d88361074613444780221b6c49f43b5801a4a2204bc2cd06c60d12008c09700220ed456f43fb8cea20621f6c5b50d1d02f624691da8023025c56f801128ee02f21ccc681242d04e624081388683107c8fa426589060d848d24255819e0c1a0f9d3db094104f62328eca8273107c9c3413788fe0cd205ec82915e9028e24191ac80ef114403b40978d1a04f2043c18903e9016e079834f2095007e09d81310119004600f80110cfa016c56f8255105e2bba00cc36b12a500460438019003e19f456f882f15de1fe4008822303b6124c16582650bfe177440e4019810e007c33e857515be20bc577801f0ff2004400c8139012d021e346801080ef0004184401f80221a3409b855b15be07cc00f84ed00ee160405184ed0d5612b4255865d231a2de450b8503255d007e55181f315be04dc35886ab0ab61dbc008856d003e021c24180bd04aa0d0420482230596063c920826515820e6443d887910e624840e4868502de199c4ea4265895e12ac25885af0b5a09921cccac11562272c180899886831aac358876f090612841b28a0c860305bc74b41f395be1fdc05141378ab600442ba8577003204e405e87f7012f463432c8604810f025c56f401f86821fdc1cc4011827a2b7c1da83fb010e15b4558855f0eda19f43fc86b10d4612ac00881d9041e09548c681370e9a07cc83890150a5e41ea008c9cb07da0474043856d003e004406f83fb090e04f456f8ab10abe1db405b882f15de405409b830105961964560881f088d) (q (ReplayFast.packedGroup 6 0x20a44cf483b906a0f9a406c47108da276a28bc51713c900462fa80108a2f145c1f3805b101a0f9c34784ce901b086c418868f1335145e1f385170e161ef6418891715d51c2e0078021047608d40c283c28deb066490245178a2e0f6420483e707d20aa40728427159e0f9c41587c915e1145e1f38021001e060c072822507b2102428b89c68d8f20f41548a2c8a2f29740b6916105522b3a270ca651506214c7198bc087ab076c4148775152d0eae11b8239091e251a16fc45708b2286a0cbc82d15e1016e08e83d901ca065c28b805b07560ee416f822107aa20c43478a3487ab039408e82df044210241dc816507aa0cec46b88730d1e20c40e4819913d50f56418868f14e90b7e363811d126e1dd440682df08b208443ba816508120cec46a8879105627441e8c0b503c90eae08e893707561fdc28b919908d608ec11a83c30f42016c1ec819708120394007801d07a2287c53584e111aa21e476789af0cc207d407088ed04221dd4052882d14ed0f4608e893707561fdc28b9199047608d41e187a100b603941e8866103ea02b409f83d48d8f20d405243d588d620d44159493014a1ccc5188af10422116424889e51492066438543d1823a24dc07282210eea123c68e882b023a003c00e80dd13a22b2451b80b51cf50eae1d0805a85b71ab43528237001e005c11a80950e2e0af202dc3d90a2e065c072811d126e299437a8a871442003c11c801d00b60b6c4ee821101ba26cc05a86c70f790b6e0b28409047211dc0cc81c910de45d470781f9152e03cc3fc8a3d09220eaa02dc0e5023a299437a8a871442102411b800f046a007402d8a7f1076084406e89b303a6119405a816f240a112c80b90191c02406c1ea83d110920b6a41dc0e514ca047435686a5002e008435b823b046a08840d889dd03320f0c3d2884f10761f3c54b87b5027e42ea41dc0e513ba047400b801d092228f408d813f2861016e0728a65144204740078239002e008411d8235003a20ec11081b113ba06641e187a11526208c54b87f90706124451e811b00b520ee072811d126e1bd45438a21001e007410880dd136602d43de87758ff21dd23deca650d5a1adc3e78a970f6a1a3481f4775847208ec24984548deb003c11c8017003a1a0c115822910522a5c3fc849307051b1e3fc84930755145e0cb83d901ca109a267c83510622b820cbc19707cf0394546419787b210840cb83e714610fa642d890914a90f9e1f3811d0d661ab4352800f00421adc00e883514ba2b6c10880dd0306271c05a84ce87cf0474072813e832f0474072813f01ca04741108197109e0e864188aea839720c44f54197823a102400b801d08d60f9c1f4848d091220ec270811b11a623548ba819720ce072c07983d2832f122424683d3002e007408e84890236123423583c7046e20ac53189ef03aa429407983a11c8241540cb8cdb0dea09cc3ba88a1122a1ef2267c16d203510fe415899e87b3316c048c43f0d5a1a941ec80910e2d0f6662d843f001e005c49c43d7893220d459243d39056293a1e7ca87078320a454b42df905629da100c66103e9072e41589ee827f2a3446c899481cb0f0409f80e509061204243848508d61ab400b80210d6e1f3c1008a37149e072c0d88237079e109450841cb93de07541638237047608d4508842518b60ef403e84cf02ca066420a90ad214e42fc74d81cb07a60b7c439886a84031adc072848709021ab43e783c1027e120c242846b046e005c01083d7084a06c41ec89d70cde27e43da819921660c5c18c820087b3275c3da819921750f5e35b80e5090e120435687cf0782121411b83d9099e0f3e28b83cf0d8e42d21e7c3d7079e43a228bd109079e42ea267c017004206c21ecc23501ca04fc11d83bd077e120c1ec89f913e2003c010834f12f225243d0919e87b304fc3528c5b12ce1ab428b8716878303942408a72827f039424289e5027e03942438af08743293c00b801d0236016c4cf413f827e039424183a1078200840728481002e12140d88483003a046c243846b0d5a1adc3e783d9143e29444c1834f01e6106c24d905887b308dc1ec80f3099e0d3c6968a1a899f415483383d720950f663f881d5130225ec3da83d8874328542408483147628e43f881d5090a005c01081b103320e844428f38874312042418a3b081a0df422f846b117a20e41d0849b21690f060728481099e087c1e044cf8042120400b848503621adc24386ad0f9e1ed40cc8415093642fa1e0c82914dd04fe49980e50f0a5184243813f101619644148a630f222b2209fc78514ae1e4409f8ab681cb0f0407287f9099e22de417882315cd133e07283c10fee1fe425dcaf710522b821e0c931078203943fc800f003a22dc10f821d01ba12ec3998963099e208c4cf44cf8ff2133c4118a62899f08d44e380b51516133c70449638fee29844cd89cd016a05b4701493181ca1fdc49843c18782258c0724967884a10fa4b1c7f70ff2254e5078823142125264118a0e92631fe451a8823146d03960078239002e08ec00e8931109e1154001808d0e660634072493f927e0b9c17290d0927f40a4171902e9263252435282390d6e08ec22a84a103b6076449b821f127e108c21287a712a620044988a6114ea27ac334842d02da27324a9c02103b2003c0c182351e223a2c76882e31079) (ReplayFast.packedGroup 6 0x2ec66f8890806702bc8e08032815f1b1405780330d8a0d944a94033806618841b58a0a8c431b14173c3a1151900ce362803315d503763108623233100ce019882315e100ce5248375027e1adc35286b30d5a00cc7a9800f003a1b2406e89950d8a28c435986a5046a1bd44d080f31c7237f4173874f01011bd605a8dfd01e62792364c1d9027d1b1e2c485f50bd91b1600b89948d73123c072455ba626414229fc3611f710ede32e880e82cf0edc0b34389870e521a0bac64702ea166a19fc53f0a72168431b41b7801a00240db428386422784947885e812f1224166833f05061fdc04b855b03ba439a04bc7f709120b3422791f7012d0d16244844907120d12270c03309c10f8e00083e2875711dc1d541e78c8e079a314c23b0d9116de01e939c8aff17d435c434189020d02229c64f08a515f632e879c8a3b1b4493b45178c862e4a27fc7f71ba105e63fb8178830310c40c040238476008a27dc4911c0d13860ed8ec6899f10546fc447383b23b0221fc001144510ce23b8c6487cf123431442d58cf2483c16a87ae87a719e43d7881c832f07dc0cb8639002e2d641e983d707b320a463443d387a6065c31c81f716b246dc3a280170c8218ec5b98c5d18c2245c616882904ba31a432184870c510f5e33c83d5890e0a5a1e9c63d18a90f3e2c485f7088d0a5e3eb921684df4bbc3b682d50bb5065e31f8c66827f08e411d87f9090e1152072c7f708a902be2bf8a8c81271acc3528239046a0c1c27d905a811b24d40724017812604743fb800f002e0f64046884f2332076c44d893506960f4c1b5836103c602bc50189d7134a046e05b813e811b0f6408e801d032e09bc24d849d0906120416e874b10b2046c973808d023a008400b81b10b6e27941ea829714b9065e1e78093032d0f3e019811d01260f3c2438228879f00cc049811d07ad046e00b801d0412046a0cbc197079d0f6608e800f003a0f647b780e087b3024c1ec83e7003600cc0cb43e78126047411483d98126047413782dd093a0f5e427822287ab22644f243c190522bc20cbc19707810f4e04983cf823a1b1216fc66912a1072e23081b881270b7c049884f079e12440e543cf81260844049884f07a6123416f9493079e194c01080170362107408e8781092a10cc4f28a49033222641a8904d2096109c7218eba87a7072c16f43cf8d1e024a16fc2df15190e561dc842685bf087404941d18ae61c5a049c395151a047442c87f7001e08e400b823b23720b741e78733093a115416f8093000e02142b981d085bf1ab4352800f002e0b7c2bc8717012a362a1e7c49f05b90e560e580331cd10b7e35986a523720dac3a842dd847208d418380e484df076c3fb892e839720ac578413f8f0603cc857408d847608d41de405b963a25f2008c05b0022086c16e83d901ca1a9435b808d0f4e109c427848d079e04fc072801100b6086c04682dd0d4a1adc3d383d9084e213c2468835079d023602d80110436083416e83d901ca10841dc8271011a299454389dd14f6066423b863d0d69023602d80110436023426741b38cd2486a046c05b07b20b7400883b904dd007e1a684988023016c16e878507b2039435286b7003e1e9c3d28421077202340fb8225036628845498011102a15f453d401192c245d4008885283671a9435b87a50f7a1e9a046ca8d03960854267403383b61dd200fc39513ca007c1ec803308420b7c046839505ba1e1420486c708e2008400b81b307aa123424483d3069a12644699175214a20ac56a43d5846e08ec11a84070f622b3c852819b110e21cc42381cd0a3a1fb2019c01f072a0b741ec840901ca109c3d0803287570664771403381ca00ca046c01f072a016c16e83d90812039411283d708421e84019c80d006620ac4f287f70e66000c8cc89c708b60f5404683ab092229dc37a8ac887ab287c37a8a2a811b0d3404643ab94761bd4521408d88b6126446a88791d9e2af200fc39500b60b741ec80e5144208944d9846513ba1fdc20486ad0d4a003c00b86b704760f9c213808d147a122400f8100811b26cc529816d0fee1e1404683ab07ae0f521f3c40908421e8453286f514fd0f5e352800f00421adc3d5818300210f563d88a8309c21ecc27f8a96875708dc11a87ed0e1e053415e408d88f6119400b895512ae45d443c83351d9622440f28a8314fe29ec056808d01650e5602d80e5042a0e541ea8a86872b076c3ba805b042a20d409fc82b15cd016e02d80e5126e261c09f82210eea10fa09fc0e500b6261c1ec83950842260c236897b08b224dc204813f0932234c8ba83ab10921dd441e43ab9306005c010822912ee06c40cc89a9216e263c2fc82da872b016c072898705ba0f6435286b7072a1e9c213884f091a10fa1cac2dd07b2039449b86a504721adc11d82210f4e109c3fb89de85bb016c1ec8409001e08e4010801d07ce145c41d884907ae0b7c1ca80dd12e626040b6818305ba11cc237899f1c2a25fa16ec1d312f6039411a813f0932406c8468e6f2126234c16e93ba872b0b7c0078021046a08541d58a2f14ae27040c18a4502da074c237834d058e4234737909309320e544ac43d780b6145c41d884907ce0f6420484210e1608541d58a2f1382291422c834d07ae235443c8ecf156e245c267470b8e1620c448b899a909308341088990907b)))) (q (q (ReplayFast.packedGroup 6 0x7543f8866f0b5a221450984a70952233443781cf11f2018425186f5023e14c455643ed8432264a0bfc06102ca1a8c4f1866f099a2ae40bf8a59085a29c432d81d90dea165c57187f70cee4fbc29480c1035e139c1f694348deb0184370c6f30d7f208c57144cd8cde07543f8806109461afc57184cd0cde01844809175243629c410c89930d8f2c84523916714111afe25484a70c8a500c25184a90c8a1662355c82b15111a8e030882b0dc11a662b185f28c3318643764649840219846f090608c332bcc30c8aed0c92272433083d707b919fe2fb85c08c9309bc30c8ad715a6192441a8a848c932724318c6610af9186641786ec8b3b163c0d3817726e5165e030863f0c922ab2137c5970b3a09bc0cd8631137a19fc30c89b48cff09bc0cd8631033a063c03084950456047433f46318b3a09bc1ee819b0d4509be2ce859704de18c434c86a3841e279a34cc59d07bb20d4547418183020f72318c26f137a186441a89b48c33268c41489d30d0217c441789ce8be319641ea45cf8d02159a137c4a5095219942e78913111a244447981d50d4607f44d48f3908761a6431c863d0c7e09bc4e989b5136e17344e7426f9e7209bc5408acb15562b142e6c67d0acd09be0fe847b1e722bcc25184a504de1734580857d156615b4552457d8cfa0f52137ca9514ce28fc53e857d04dd173610c898b130a26742be82368b3b01844e1859d15d201842e6863113c5173603086a30cda17c45448913043222344c989f72382291a2cec66b00c212a425287b3105617345448913041e223409b89e2899b1b1c2ce40fb8cc21aac100804b01f6133436c90608b2f018430c859713c6270c0308631841a18c22cbc5970c7619ac25484a50d0a247c48587b313fd19fe4d18975136219fc08493808b2f18642cb89d300c2270c31d86650c32268c25484a505121ec404cc09913fd165e2cb86bf13ce1bb4419820f151d1bb60308adc8dc3083c54446bf93da0184571820f106a2a522cbc4a309521afc332863b2596165c363c7850d1d1afe0308ae90342278a35bc1710d7d186603084a9094e0754351866d033617c4489890f111a07f421d86190c76270c54482190c63006c4c944cb8952129435b436383360eba03cc4e70129018603c8061151d01e610e8079043e265a03cc6c70996085c29583630c621b844e9807915f11b862958631094612a425387f11392074c05b853111f223fc46688810cde097c4f64363a3721ccc57987f10dc20d8c4e446e18cde279a363c4cb043e0874019852b0c622bb44cb89c900f3128c2538078857f0afc24f82bc8c6318c44e7864b15651a6625484a50d311afe3c8859c8d7b208438b44f78ce21b1a030c061099715bc557412d89961a3a030c06104361afc2b989971542128c25286bd13ce47040428a4b09ee03cc1a888f510d204b2030c9c900c215dc4cb46c98992114a35fc82b15e51af61088215139201844cb46b78b5a513a359c4a3094a2c02356c4a3094a44ec3f291388d4b01b404a46a38cda17c490990a48b73116c20b85b911cd111622283c08d3712441e042ff8f220bfa34cc5ad121a173a333d43d1d951946485890086c7074c32840618946129c6e4864b00c1003e1b1800e8ca312a4253864b016e233a318c64d0c9226da310c48d078117c625484a50336173a2cfc41f1c9d16762ce86090b3d176e41f8835107e20bc4148d6685f30be421f45bb91ce394c3f445ad894e12a4465451d8e7e00821f7c6d10df61ddc1f7851d26b21eac0e284270cb20f5a14cc35f0531005e01c80168acf121c32e82968a9b1f74682450f8a1e05b40b88b9c8a1f2e240b78d028a0b1c9c7b9450380ce4c2a04bc6d70e520082007c00f012d0a5e007829687ab003c1ea43d7801e0f5a1e9c00f07a50b5600782d484df003c13744ff801e1f8a25dc00f0d790fe600786e087d3003c3d743e7801e1afa1e0c00f0dd90e8600786a285cf003c54c42c9801e0b2216ec00f0d3505e6007817885b7003c651428b801e1a6211dc00f0ccd08e60078630846f003c1f34113801e044a11ac00f0be10436007810c83a3003c2ed4187801e13fa09fc00f0b75037600785ac8183003c2b34093801e1532048c00f12890236007850e8067003c2824025801e061a010c00f0a0500760078024802f030436693ec80230fe4405400f801e04fc310800f801e005c008821b132900460198a0b0022003c3a5823504720c1c7be86ad0d4a08dc0a081d10579003e0198a0b00220b6435686a5046e003c01086b7046a08ec16d801d05720af438b84ed01221e9c0c182e7043e126c82d8929011a03742a5852b0515024611b8235141600cc00e82b900220e84212809307d100760198a0b002208ec16d83a10122050400e842507d10b6e01986b30d4a036c470401d8d4a1adc3d38033141608ec0a082db09da024400882d9001e008400e80df0742060c295865107d2126c82d808d0a960a2e31785c5051502460198091141508ee16e82e6827f00cc505801120b61ccc001813f05ba08dc11c823b046a0f0425d814101ca126c15c43c1878212ee45b84ba8783005c1e0899087d3261c00b82e685171a9435b87a7001e00840c1823507d22534847828b21310b7616e803382a200ca310ca8d106a1882362c45b0b723b3a310c6a50d661ab435b8ada815f) (q (ReplayFast.packedGroup 6 0x88c06381ef03520e220b1c30f0616092c12784490a3223840b14901908e1bf416048478582211c15c48ff857a487c8e94869855621a41874841855649720d8d28b0fb606c2412c24f0579050e0a1884106111d368248fae874b36044128d8283630e940d847438ff61d0c03b453f9ce614fa260c361059a50ec0a14047808e497436c874c808f011c26088f291f31a749d647af890a4eac0d3838d0f5d23de1e4822291eb080c111484583ba2112479d2db061d23c63ed93e086b319a41ac8782907320e4185874d8a0a1d32130c30710720982476cf9918f6062241cc30b0db60c1a223d2a70ede1d0c41c41538c5e054c22a4079888e01e459c48e18b1a054c6de802091b320bc67f48cf86fa05b4642478b8f1620d459f478b8f1623360f188a1906a22823c5c6830f1620d444c88a10cb20e7c114489b8cb222d44058741011a21ae3b3871c8f1720d46a6878b113222848e08e9f111a2f9444d886a919733f46a98b9904de349a45bc775239d22864178d628f171e2c0dd489b8cd20d623c5c835250a1e2c44cc8291ac91e2e3e480e70512124c0d08821084e1d5c3c58ad9225d223607382890f7e0fe2435cccb0f062f92434c03b24b9216e1a88c2290b320a46d248538dfa17ba427c16f1b190e8632e83a0847708ec16a43ed87da061a424c61d0b1a202c3ee91b6908f1b5438b46b9859a1ae2420c04524b120fe2c6874a907b3b0c073483b83ba3732283c5070196007241cc2d1061520ce3a085ab20c1208620e8415104120b61a88bd0835f06bc0d4801c9043106c677478ba50233fc3c58cf88fdb1054617411fa93e49d408f47438e921d0c01045078fda00721afc2cd06be0c1a027c5150a0e013a406c1ab027e1464055458f846a163c2b18b38810f18742c78086900716342f647ed8a324d9a3f4c2cd06be38823f1c03d040109063128b38818f031c12047dd8e8e1eaa31dc63b0c7a36323ebc82f16b51ef64178c028f6b20bc60347af8a3211523d3cb5d104a2d6a3d2c307061e1b3c962477f852e4e7c3bf86ec8f3b0dac2128d868eff0604341877f0f3a0dac630479d81ce0a240c08485052e407c6c3477f8d0607fc1cf865903020a5c5d8828901ce1c0424281db0fee1f4c3bb877f1012115417b8d871a6e366c1378d17084a31823c0c49b084a516a3bac015001206222bec57d0dd91db61b082cd1dfd0a5e0c0821d16aa0a5c24386ed00351bd613f8372852f060410e81ff0cc20a5c6d386ed905236b221bc66103b21fdc8db868f0dae1d0417b921d00220ecc3d542978cfa0a5a194c41908960c4c43c8437120d06060c0856f0de906066ac818123820ca20c0cd590dea07fc5aa86ed1b1e338423781811762116c6e4887911aa126441584131b5a188469b41818ce60604194c82b1b59060620e81a10c422fe469b80f308de06640c081f9111245d43d888b111a60ca440c46ad8a4e0232120c0d5003908fe11f82410d591d3e0b881c88e971d1c3a080208e63068411446f596aa006c37a870f9ab220b46d646f584521bd4115470b906a356237ac1a103fd1bce6d687b51a6d1bb667083511ab11ab635586ac8dc33e445d943fb830207e43d8888922ea0fec45888d306531d64194418188e210440cc81f91112221c8ba88b1118e234c0c041ff83fe36aa358c0b70d61018603089c48d5b018447b46ab80c221020ffc8310d5a07fc6ac4327810a0cda0ffc5c50ade07fc8e086aa83ff2d545d884690b8a1aac30587591b1e121c725821710ee21ec8ba88af117e2fe4670847b01e607e40c781991a6e0c9c68b816d0f1a106c1d1843d03fe0d2c5be8c60864f09b40b9834b064d1b1e322879318691afe163834f05dd1ace05b87308d6345c412f46ad8b8a08746ac46ab904636b2351cfc902510ca66fa83288033109400c467f95ca1ac230ccd17222a2ec22f0d2d1222917162d6801b16a916b64178daa8b2f066435a44cd849646440f7831a80eb04e403a8340899722144438839118e3682262c5e1243512a624791c4894b078c1eec4c518561b7440440998dba1312030c4cd0dda165c25283dd090e018414487b10ec20f4c5688665013101864f383dd090e165c252806108771d841e9406195a20f74243806106c71ec4a2b40618dda19a4030864103a612a4265843b06c5165e1ee9477099b2bcc41486ec894b12941ee86ed10522bcc26688090d9e1b647a086ac899b1a7c252869d05922afc06e84cd14bd1296376882f15d90f761ee86ec8133018437686410952129404c454b86de09b2266c06109520bfa253c58d16d9128e3fc892b030e18dc1f6c729236d09be1be840f062505fe33d813f0415047e32d85890cfd018630c88290c3227241378061159a047c20e841b02fe2a2208fc0610d56018435189e3023e2ae4266817102ff296405283ec823f018435189e30432264c0528a59023e0e5c538411f80c2047c10c89930d46278c33781d50fe205fc2d688850d8d05fe030865b0432264c2c481d902fe527c2e28a9d0dc21624030859715c61fdc359867727de149c478808d22ea1f2c2728f39031e17ca0bfc0610cb607d42c481d9008e05fc2e086dd0946165c2648ae30fee4fbc29392830f960232251c0610de6152c57180b310063db20bfc0610b62192435f411f80c21a8c4f181d902ca133455c817f07da) (ReplayFast.packedGroup 6 0x2df43418187044602c401794811842137c31686330a52149c1ed868f0a26022c047850b0a2a0074120928302b2096c8c54513a9261d1c34784df16fa52042db85130bee1eac8c5877b269222dc17e830508aa126c16145b7a926137c33b8241250608d4147815f02f20f8c389849b05810f6ea4087bd0576255a11ac4df0cee0904941828f02f21c4c15e40738d060f6a038c3070a3201cc03894a1057a1bec4948716830f1e2c017948107b21e2c1078187090a00bca4083670b6e4eac0878db309421a0c3ce82ab060e11244a4808f079e08d404e94868b6f1a0c47a8c210a5205fc2c0808f07b1061e3c5802f2902061c1ec45b5922217ba0c3c78b005e52043418581041e061c10183cf10520d9c5be879d0b472eec6d28d4104de34820c3c6830b02137c3c584850cf600bca408c210792082c3128e7f0a52149c0d381ab02fe0f640c786830b021e2c1b384a1016200bca40879d049a061c2fb8725097e237c1f7851a830f18cc2508f930b46474c15e851311be1ec40c389448b471aa4a4c91ab10162e2c0d44437805e51dc1ec43898cc210dc74343678f1600bca3b895285f300443a54259905e366212bc0671c36083c43441a9905220bc6918d43177a33b41b3911506fa11d40e984610c2221fa023c96b0ad2011c302858d1671021e41780851b0100be2af802e808f15a433b919b12d65282022c077144a128201fc48707a500be017878b0d06021c6c3804511ee10a401f93a30e7a48ba01fc087008a011c13e809b0a2a155c341802f0f16361c21481a9007e09649ce843b1c7617ba0d4c0450d0600bc3c580871b0e10a40238677060e0c3c22484430446082c2db83c30dae10ec1ec40478d06021c12b87db0352095c0228683005e1e2c0438d87016210a4023849b05f1011e0228683005e1e2c0438d87085216042ab804707b109a64148cea808f19dc243881d0ec20f4c1118e9f0416011c2ee851a84af155c0228683005e1e2c0438d870cee088c24d83c9041609a44068257060e0c3c168858107b206c640e83d30bba39da022c683005e1e2c0438d870b02011437c82ad0e2a10ec3b7804d85a23042022c5a30aa2155c3418581010e1f6c3c5879d005e2df433b80b1008a0c1417e88ff0a2a06c4953804d233624cc42485e883631fe42438389044501162ab86830b02021c2d187db0f161e740178b7d1b0e19dc05880770b6a23fc022824f08764a9c8cd87af03620f3c2f98849065910ee243843a8c8722344af88248b6b00ec42045a38d0600bc3c580871b0e168c37c82ad12520c1c22182d107a61dba2d1c78b005e2df434180871b0e19dc2c084bb0446126c105880d0356093447f44bb8556023c1838443101a088a1edc6051c610aee31f863d10523662043c78b005e083c058808705761be43b787fd0e4e149ca498e1f065b25643de42bb810e0f6404392a724de1e2c017820f01621a0c15d832d009a01dc3de85a312b10cb633b87f72926198418285d910760af215dd2a724de083c33b82bb0aa20cb434794931266176459e87aa865b01343de80771c3e256215dd2a716fa466c937820f1c4e0cb43479493040212ec15d824b0f5616d44a842bb84021a3c18382bb088611cc97f8950865b49bc02688f306160aac8d340878f1619dc243881d0ece1d840bc89470f16121c3b083d30d06021c38a8580810f1e2c017820f0f9219dc243881d0f621d9c3b0817909420f4c12784090eb21ef404380ad12aa11ec3c180f30d462224443807d1162231c32182bf04ce0cb421e83da8d471e0c07986a2810f1e2c33b8767090e20743b08179041e1ef43e48683010e2c4c2c083cf12b32dbc4abc35912ab20bc67440878f16121c3b083d3049e00bc33b881d094210943b38179041e1ef43e487f901621a0c15f85810aa214540478e1f010e2dbc03c818f0c8603be23b86b481d703bc07586aa907716042a8808b1076031a017c02f0f16254e1b583d8929b208c6cb402f8ec219dc3c58487103a0fa4341836b005e1fe44a689531d3e251a4a9c817044525363b086770f16121c40e876706d605e44a349498d06160217bc82f1b4500be3c5836b005e0f64168844307a63a7c3c5836b128d00be17b82d112921dbc4a6802e92a317bc2f4928b0b12021a017c78b06d600ba4a6d1b710121964a4c49498cee0bdc22186830f9220743d889490446524c3de8669105e190c262c4c51a3d25263c5844306d61f2433b820f0416063c4a485f1185a2dcc61b826f18b9252633b881d0f621f245d38945905e2ee46748d3f128a347a4a3c82f18cd251623a85ba82870d841668142927304d44b685068163000c05889358e662efa2b2c67709060b340a98637126e045c2b28113126a099249bc6770a6e04d43b58f0325ee17ca49ac38b23a23c2c2f9443f887e0c1a499c7f70cb24fba07cc7f901f124c63208148925f2dcc0f38c5c84b7162412d480da756069c0bf8529101924a636790ca922b319c5b98e4b18a91c86350872092270f24705817e8a8f24042a394a0922316343e74909a03a163a2a3c24505821bec42345458b1200f42a28094807b010401e85be8a8b01a4036943482c719dc2908b390c6e13942a2854702c5238633b84e50a9e238431b49078cf6069c28c8388916f083c45b8200920346fc4804389902e054c2f441a98792))) (q (ReplayFast.packedGroup 6 0x76406d84e509ce023406042cf8a2e224464340f7883603da160caff11222c7a14ccbcd11222da2149c293016e02e45ba4293937e2bea147c34f196105d62c48848817f1e440ba4029805202fa08ac11502270474089428783b2387a130c43b28ed095e23088ce849f120492442458d9e468a11ac8a107ed082e017877e8163047405841fb8cee22e20b5c6c102d506ae33b8bf68353102c2b041a788ca1dca0c3c46f08e22f420a6c16d226904c606e880a80ab20d40a68055198e2f3c31e81310f9232dc0a9c4770b2d053641a88991aa2053431e87c908f61ad40cc8d26829b01545f240c1818219220a4ce9f07d10156450883500aa332a098c829199d033631e814880ab054c44c8109079208344468289033e257c2ee85e30bce01540668659295222d2066c3c9119501560b386d90d9e15d40a8814d1a8e0154829874d20920c5c7f040c389260334061813102fd052605d814882cf1e7c40441639902056631e886510ce23ec49185350c1e1a120a9c835114222643418116823f1a0c45081178e6208aa08acccb069e3232089c93b06a631ca088c03f0d49036616e8200807f00ec3f1402f807e00bc8e0804e8197000c49a844e811f19dc026d1bf009a2ce2045c6fd0bd101bea42806e80f31b0c8ad407783c612741c49492807f00fc0178b1680df0f241438912807f00bc01f804f90522d7201fc6830f160dac0278d87007e00bc11187d7090e19dc8ed8761103a0fa43df87c506d62df40f1874b04ae20243688642809f19dc01f878b06d62df434181d9041e01bc02785890cb60f3c06d8e670a8e01dc3fb94930d1e0b242b186990e8e1e5c37d9435048a4bfc15e816703e901de0458110809f022c01f878b06d62df4107806f03b21a0c0658677005e1e9c3fb884910661984347869929320092026d1bf1d5500fe3c5836b0d0601dc6c3849b0d061e2c06c80cb00ee0dac6c3803f09be15b433b8b7d04464a4410581ab009e16242fb85e9051e38ec6108e7f0c660134483824d011e0af2027c0770f161a0c11186770416069c1b5929101b2032c6c3803f09be15b45be802f013a1e9c3fb884900f2308473f8529236e202c0bf8781049a462c17e804f250501e633b820b034e06ac1b592a70f5e46ac126808f1b7a487c3b7403f8ada19dc1b58b7d0ff2121c40e91db0ec200fc1118715102e190c1678db3097501de341878b0196036426f867706d62df40ec820f0226128422184871c4201dc2c485f70cb617a406d811507ce16dc2858079293d04562c484df0cee17dc2f4865b0ada047c0f7883882271e2c24d80d901161e2c1b5820f03b21a0c06584df0cee2df403b85890bee196c1e7853d0bd2036c0af811129260f9c07283e3046a0bf403c81f4822300bc3d340778f160dac0ec86830196036426f856d16fa00bc3d387f7109220cc3479499038a1dbc03b851281171e2c33b802f090e20748ed87c50ec2022a06dc7fd1bfd0366017894903c61f5a065c36b02b21e72045c1790fad01de33b8e7f18424d2428a86331171013628483ef0b7900be3c5802f1d620d84166868300ee01340458223018f2dac06d826081171e2c017853f009b01dc3c5802f1d62120c1b082cd0d060364026811904462dac06d835f00022114089404d884a0d8416680d911b6120c29b813512721c14149838b009a008203bc78b005e0d8403b81170116046408880b10d06251c1118eb109060b343fb86610d1e03943b6822301aa031c1c183870851022e3c5802f06c202c48e0807716fa3ac4212848302321a0c11187e901160b34089838b02a603a433b82bb0f7a19a44a484df0abe099478585f3031e1a1444181fa81170b34241815302321fdc33080e50ac6159203bc78b005e04d429b870500ee14fc8e083610162120c16686830446011c3fb94930cc20be203bc78b005e47041b080b11d62120c1668299084a054c4a484df00ee24dc072804680ef1e2c01781351d62109416682990a6e1d9438291c1041e01dc16488290b4501de0178073a382011a038c82f1a7d011e414882f1b6900be023802f03c6251a023c02f0ada01cc01786770f160dac5be8683008e01bc7338547084a399c7cc8c7b0cee4a441118b6b01b623b403880010165011e01781e300e61e2c1b58b7d0d06076c242820f022a1e7447a80472902022c228800100ee1524183408b8a4219dc3c5836b0d06071c3028c6b013a06a416280d902a6058a023c36b041e23d433b8569008e52843808742808f148433b9291038e18141b58b7d12d615a40238b39087618743a4890880e71e2c1b5802f0cee1484045856b09ca1d0c1a381870d06088c2b6852103b22dac06d8e1f27fa01ca045c1870d061e2c017808b06d62df4953919b24de15b433b836b0446036c22385570df21c14a508f0f05822cf490f80010195061e341878b005e022c290867706d62df40f181db090a083c105879d034e06ac28380d9058a11440e38c6b0351032e29086772522088c24d81c70cbe036c30288e112a1022e33b836b090e476c21d8749049e407418780cb01b605fc1114079811614548e78078805f00bc21b878a805f1a0c0c3822306ce1e2c0178159884a469c266402f92921e2c1b38b7d0d06061c11180b1005e52040ac806f0cee0f3c19687f70cc21a3c424918b0d3105664a4878b06ce) (q (ReplayFast.packedGroup 6 0x58c1344509801e005c284853f8a621c3a007c01717f6003c376863d0a121a144908879177622440ac45098c7a142415d400f802e003c023453d82da22ca007cbfb0dda0aec31e819b0d0a1ad448f8921085e11ec23f847722ea21e449680e91a822eec13481b9001e013a1fbc47b07ed14de0ce87bb230d14c610c82968a5b12048e14515a2e62242289c63d0d0914260cd847f0d69141e1a88b5a89cf045459644df8842393a266c6af103513165b4831d17e912ee33f80a905ae22ec0cf40d58016002406a80d88913107c9d94447833a066c582443ba9260764600872b023510de0da83b50702107c7ad843586e22df21e4c879105e347c88a8bb8870f3bb41b78222863b074c2c28ecb03ce05bc18e43678f22364a1afc7010cfd0bae1c0842104960ef41759436863b166421a852c828714dc1328143050a1d2a183c19d03361ecc5f04045906a354200bc017008a20a48e08d96808b011400b91c1010d08f641a8c8c808b005c02291c1042600bc0fb81db009e011c0ac80b9060e20a411e43079266196429391b700b20b2211ec63d088e08f46d242dd8c7a0c1a0a9c40d0e9d011602280170d06054c16e867909223a2440e87bd0ec61da40bc822285bb054c15dc8291809054e00b91c102a50a4e21280a282a7011434181530451096605b8930836347646584153802e058c31e882902a635020b1d16707b105664148cb082932f3439a8c0282571224924410b8b8e3c62022c0170d060114085812b0cf21244744881d046a1d8c3b4817882570114043411b8cc2524c02c8130821701149d340db906a2f92043c8351131011610c8017008a20a48e08c04808b005c022882923822eea022c01700e620a4022808701b6245c8e08366810f0da433487c904da10da022c0171052120c1b484a1081219a404380db008a245c6a08da5033211dc1fb40db802e20a48e0863d1a8211dc21d40878216003a02ac41f1d61005e00b8cd9010e19e402a80170c7a046c1eb85f10cc2036c0178293170e08f466e40db802e0154043811b07ae19843e4812b01b6084c5e840db8c7a19a406d86848257011418e411b802e255206dc91f124245d443c921b05b9021e134801780aa005c31c863d0c7e021c1eb8d94810f005c31c8087236e202c36b8149025600bc08d81d901b61d42095c055043204aa0a4c8290c7504ae00b811b8c7a19044148ba8810f0aec00bc055029200bc08d87c9002e2d3c1f783d70cc23284163834f1a5e2e94a4a81a710f61ccc45f82611012059c3c282571a1d005e02a8149005e046c3e48679242e096404385f107ae1984071835f002e0d3c05c82c706b2121c1308b69175a145c23a8415025620240b38785171a02741c3412b8ec219e4399931902c605645cf812b025e137c074807d0362067a00bc34f01720b1c4488465034e21f439988ab10120ba43c2889110f2248443d88bf10fa23f443380b919021a1411e860f1a6214c412b8016870f117c1be81711c02185a1afc3d70cc219e42f8802f060f329c5bf82bf816e08f60b7893103ce183c306887d10f623f44828306810f01540a4811b04b21f24017838905be1ef44af8087041e0b7c3de802f0ea602e433c8487103a038c9f2883d0bba40ea043c34f01720b1c4488465034e21f439a8867115604bc174826118ce01f4043823d0e2a0afa12cc6790fae0f5c2f8866104b22bfc05d889116a621f443d80cd02de23f4482860f0c1a0c1e29a8ded0b3509660178b1e823720a40a4802f023632945a8825900aa0b1c1a7835917e6083c5d49495034e21ec43c8733120a24848db88090d0a19643c2860d1b1a213c2cd411b860e0154414814904b200bc1478cb102360b7c223411b858e046c602848508ca069c82e873301d246dc1e48cad0cb235040c78da5082a4812183c149009d09664148259029200bc41480550f4e0a3c18387b519620d7c1078bba86bf0b1c0d3832d8e6a36d2183c2df196105260a483070f9234bc23a8597065a0152183c149059f20a46cb429983321054386414980aa0d7c1c383d70cc2052414c821316d10a660a4838700aa0d7c167804507ae198433c85f1042609845fa8bcd053245ac0b380cd10fa1ccc18342cf8cf21f242f8821317ea2f5c1378bde82930e1c3e4847b0292165c28b414980aa0e1c1af8679242e121c40e84bb08f61f2416740458cf2121c40e87c50f7e0f5c311836f02921d2c1688044859f19a434286b51242066443c82cf0ec2052225dc7c908f612ea18ec679090e20743e287bf0be20dbc3a588090f561b7c18e44bb8cd21ad41d4819919e9111e5dd820f180910ee33486b50752066467b438780aa20a41c3821318090e1e1af882900aa111c21d83871a42245c1b3842982a209b21b3c6690852486c4428da506ce32c221dc43b088f08645dd443b86de11ec21d826d0b2e350221dc669086f0ea469044298cd232240668d3287ef05bc386435f86be0fbe4178d9487b7224405d8cd686bf01541af838b84261ef21c4c82f195d0d7e02a80470cf2121c40e87b10f9219a41c4882f1a7e486c442887911220d7a1c4c389105e32bc1b784a1084a319a1c4c669105e131469f43878cd20ea21c1c46507350d9e43c813c86bf08645dc432d84262fc2183c8fd27f50be605c8b5e85bb2e044488c6c81831fdc14385290cb2) (ReplayFast.packedGroup 6 0x34645fe881d0cb219843c4810907ea027413a43e79df63cf40a18d19020e19643308788861b1964186430b861e0c2c36f84430fa90f6e335853687ab11fc3d986e6869b0ee410042d588ca0f6a13ac5ff2129042608493aa830f05b40e482d506cd0016631834d030e36c465580051aba0f5469c821904262ed45fe8e0f110a21e409e827487ab001421a8d5c830f061c631434d800a09246ae4187800a357410c8bb506e210d477682131a7210945fe81871a32369c1378c7107ad0c7620f83811fde1c6428f86fb06810b5618e886e857f00540048f2c855319840a14275922e3672002c0050ae2364212ec3e7236e17648fa423b84ba1cfc3a2823b07d21e64253425d8cba203c4fa83a10f3e1da416a4167915a49fa0a1c80b236e1b5c11b4107883a0aa2080c745074102be46986110f1d008e20b918f057d001677d800519562ff422c841d041a2ed4325889110f2235400f8ce3020e067c0c78367240a059a002cefb092a008c69280051a3234e40cc8cab08b2470448b8ce31b3a007c90288d7176a21cc13a81c880473bec0fb848d092a19f40578237103a1a7434f81791769001677d849503ee00141a6838f0a561fdc0a184910a2e2ed40c381d929261a3c12e8da700b21b5c3cb8e890046040212cc3e71039050e20b838f1956338c12c81d50a2e32fc0a1434d88e20d34325910b1e7a3bea1a6cefb069a524c5da434d846e2ed436b868e85cf2c6c173414399c632ac68c81431a710bfe4088c8a84bb524c0ad868e830f0eac12e81679b3a245c68c40af9916470411b8cab030e338c1a680af0aba1ccc20c81671a3108ce2c282fe846308c411988c8871b4b4469a428b8c9e170213dc6530261050e237840b06fa135c00f40e5a8c246e436b86530fee087c2418361059a3ac406580e5002208741d6874b051609940a1827b071a003442184c0873309fc06e43458fee1ab42d3430d901e3ca47c442dda88a0c320c2cec91f11052e08c834481df033402280cd174a0fc400b80cd059e0f0c077814b05ba1a041ea863905120e6438086831a5e2c6c35787d3033a1ddc0c288091a1e1d443ce8c5487e3005c0668d8e85bb0b746c78d0f07df19941d443e383360d9a0a5d39f01df005c16783c3042603345d28d8f029647045f8819b0c82061468789170cca03bc2048eed06e20fbc61940ef97e2190407783e2830b106c1b3414b802e03346c782cf0786084c5f8819b174a19042438683086a0fc4687891704da107c2ff836f06d210dc0a5938702e642f47e593b103860054004818521150fc60cd835706ce102460e83691dd90fbe5e183ab18a50f8e5ed8cbb07ee34aa1e1c0cd07dd0e1e20683678a7a239a18ec60910950b763fc888b0732107c144872f0f8e074406e81670db62dea167c0cd059d0afe20b8457093109668bb801f88b211bc00f40cd906a003c0668259057e0684043425984b2033431e8017173235642848c8c84b30afc066800f002e2e646ac8665010e0e7c32c8d5305ba096459f42dd9ab20e7c32c8d530b0a039c144870109262e640ed82ff19fa3a7c33f82390892042411b8809033e0f8c0db82cb903e0f0a15fc8a1019b003c1078017001e0e1c18e821306ce0a243d886810be2039c242863d019a2ec45d686650d0a247c165890b28e5033615f8665019a0b74232853e819b19945a980cd163d0afe31e8b55057e366a1b3c2130416199414487b10d0217c407384850c7a1a0c2898bad0d0a247c490890b12061b2c1b3818f033a2e340cf85170f3a0fc42cf45138426082c33286810be218f434185130d0a02dc15f83a91242344c43c879d125d144e34085f10d06084c1058b530b0a0bfc59a879d162d0c7600b831d0c7a1bb40ac83c90a13199428a431d870e003c109820b0cca18f4342891f124221e448183c911ce0c74262891710b113164148d20879320a45dd4387801e083c0078017070e0f24332863d071214542a343c9842607fa1c3c683002e003c10985c50cca18f4342892110f21a0c007821307921f5c3ce8914801f003c1c385090c622f9400783870a1218c4a49868f0dae19840ec8017098a1d4439487270ff235640cd867d1b72206431b846b0f62160c1d744c5801e0e1c28486310d0608a400783870a1218c400b8d590336524c34786d70d06033c10091ff046e06d46938395082a42f2217c47b238233321c3c00f0d0614241128017098a005c1c38513033619a431e86b5085e11ec29f91c1170d14fe31e8685124221e42b08ecb1122245c6534513802e0e1c334863d176214546544387870e13165fc8b690cca18f434283a9123e24845eb88791206245c26243878d060e1c289819b0cd210242b28569122e107c212853f110e21cc2bd816f18b91596243867d238217c440e8b870aca2eb22b4c56910ee21ec8ba8873066a15ec23d816d238232d22b4c19b090e18f4473867d238217c440e8cb51a2615963d8847b1dbd158e2f081b28a271a0c1c38bb10cd2102433e91c10be233846cd847b02de1c340cc8d37083e186443c89210a25142600780170a1216b22b0c63d0d0a248443c83a9112231f2284c5090f79151e4178bb88a13066c31e85090d6914fe90d833508f61c42284c47b02c747044aa400f801e142404380170a7e2fec31e8685123e45d400b8bfb05760cd490d847b1a82))))) (q (q (q (ReplayFast.packedGroup 6 0x127c341800b044606342b6809b2522120c32e880b0e7e04c411d804f00f6040400582bb019a040a03dc4e500f5040e0c781970d6900a60f08fcb0386422c0f783b325fa00a2080c2850f9647d2066c47f08ee350203dc5490fee08041d9832f08aa0b4c198807b01b103161c780010d06031411a8293128d03162b8868300160e3c00082290446120c06284a08193119466b90ec818b06343478549069902ae16981030a4a031405540c78d3a1a7c0804077859a031a03ac353182900a67e5904f00524092010cce50041002e005820f0d06083408b808680170e3c00091c1008e03bc1c7800107d6076c3fb865d1016002c2e48917040e2f62039c2511eae3862009d1450b964302005c00b0426004c00b829701dd004e005801303fe173c3764013802600be1c780730001004e1c780010cf6123c0ed8013195a19743fb85210aaa36dc31b876b0eca16341d087450041004e1c781190001003e2da85ea8017003c07785710015003e106800b871e00043418181002e08ac247859d01ae0434064817e8003003c01785c9023e002c066847b034e004c023819b0b9200043d883af0c121ad2000c26d083e0e04240881d02720d0403a862b076a0002009c91700ee0b3c32e818d03c61cfc0988013043210dc0b987090271004e32e818d0e7e04c440581e3122e1fdc240826d07021a0c0bb8373252209fc127826302e64ed416b81610402004c94c4077922e09b42e680ef00ee10ea0d3c00f023e002c01781a7008e0f0c2e480cd0362195c2b884870ff20f0c34192910cfa1484a3b87670ec20b9c40e41b1890e11ec17b83630dcd069e005800f0b9206d408f802f019a11ec19a88891162066c34189170bfe069c16787d104b243240d88571009d06c6163847b01e60d3c93f8323216e204c24f8d41079a42f20d3c5cd0c6203ba066c7bd019a173415d40cd819a2fc2068c19d0a2d00061de800105e60a446af402f914200bc0f18044805f2284043800b0d060894007800b03b2198406d868f29261e7c3cc802f091a30049da872b040213fc1dc825c805f172448b868f037606d40a8802f008b0334022402f84e203441dd85c90d0617fc0cd802f204a42a4170823c805f1a0c2ff90b6801f002c113802f0a561254007402f844e00bc2d68d8f0cba15f20bbc259009e0634163834f034e0f22017c25502ee089c08f800b005d03761a7927e805f09d4017801708f619a406e87a701e606c41a7856d064e0e9206ec0170d06088c32f929104ea00bc23d86690fee096402791b70d1e0b1c1a78d3501e61cfc06e888922ea22c448f927f06461d6413386770a4213942b6856b1cce289c2a4824f0d0a07d44b5819707720eec6ee94a084eb005c33c8567005e11ec33487d70712520469a80f3058e0d3c78e4255844e002c3de80170cba0f5c15d4227823e002c38581770d06089c06d88350d0608d4a498661005e08f40438b3f05be011439f886b026105de2b8801680c7018c727411f8016047c24a8177001e33620bbc9550b9a09a2005c00b02ee09a412a80cd19b10956340856712a905de005811f906a332a005c177023e1a04005883501de33f42b38253905e347a0bbc8350016047c10781a111b1047e00584c4816725c411b400b82ee002c10682130d0603bc33182348017047c0058177041e03bc34085670d061e744a340a984a6339a005c177023e1a0407382890ec2002c20f842504aa005c2b38946801705dc07387610512047c1078681092612841b9800b04aa005c2b387d702ee047c24984a106e60a240738761041e002c12a801703b61fe405986810ace0d2c3ac838905ee20bc2a38465292e21dc4578d3f08ea105493f8f352409002e07387610ff2076c1c0824f046e25c405482d704a6067c00583bf0f46207a12ac7010926076c25d411f823e05da08bc117046905de0bb8087041e0f220bbc25504ea084c0bb82ce84eb1a0c10985da84c718cc5a0425983c6056212ac2cf105209520a0c34f0281095602381e3031a1ccc0278159051e05020d3c733034d060e07781a1059d05de331808682830b1c0d340d583aa066426581f9062e0c54468408d8c9a16e2044c04b099100162b880890426318c04680050112322c48b8e9f0496083406a8493073e039c0848237111a201c1fc81b7070a0b2a044c08d01120014631836f0496109425091a91d8a110c3cc91910e96050474994648113022463140d59d3e0db412591b71012098c19c861b0c461e646de91db103a033e3808020811300140468183044a0db412580cf04020354a49868f02ee09543a0839501ba1464044828128c9060e04680050a96322c1548224820f188c315825912550236124808c801300240c1408d811a322ca358004818730ac16e408d9aba346417f8427082e001404681071df62ff41cf8659000a02743c482250d020a24073870104ea030c3df874b101205441854107a76e02361068bfd000a033c100816506aa3beca49868f0e82023443581071b4d0d56a49800505fe083406782010eea473c4198427082e3bec002820d06aa19dc3a383e90aea1814a5085ed09ca20fa1aac3550bfe42f217fc2ff210a0f9c6b08cc919f6353c24683f117c608340848b97031e192c1b343f199f6421423d82a9172e05b41c887c91aad0f9e1f390851df6123433e87c90286) (ReplayFast.packedGroup 6 0x1608d8b8d036204c469080330c16347c3ac864d238232d406e8c7d000a30b206ec0f308f6525460d80dc800b04c469081b1238232d4079847b090e0dac5be84a119ea10240cc81f9110e15cc4398e471a0d00060008004845f00042a6422b80020922114c001153d089e0008b56844b00046d74223800220da105c0011af1081e0008da683a700045fe41bb800235120d9c0011ab906c60008d18834f0004631419780022c520c6c001189506160008ce2830700046c8417780022ed20b1c0011a7105860008d7e82b300046d8415780022d1a0a2c00119a5050e0008c948263000408e811b171a3464098816502de344c0a18885110e23ec43988231a3e46e42b987331a0e05140428d1702ae066c24081cd082a33d20abc001023a04c40a18887121e21cc44288fb10f2046c5c6816f1a2605943378d19237215cc3998d07010a051468b819b0f6617440e68609081230b4a4a84a106d631f20a2c0011a3217d42b7825b1a1e12cc05b85328287000468c811b171a05bc689864f02ca19cc09b8f391c1e345c0c781bd19ea17d42c484f722c20f3c2df87cb0a8a49d46f28344826319bc08d8b8d026221dc8ba8e0f1a6a33d465a91671859050623283d08263000468c8e970ade343a08dc0011a3204c408d882b1a4104c610e8cfc8237000468c821d19fa046c34d8621196a33d4098813b88220664238835101e60fea098c21b1669047e2aa857e8237000468c821d19fa20c468f41178e521382077d13d03224382052c0ef0149043620d8186820f01b4275407980f21e1448d86c322b9040e0008b448203000461e40f18a0e2caa077c83110463592076cc6701b720c461f40a59b6a20ac6b140a380020292043c35108de2c344fb401b8002006c59340478002006a022c52125d9002e143829680030004022800b020100060058047000201145eb80870989000602284c5238200040238045023e028c0f18d0f0c7a0d62051c001008a047c3c1888510f2131402380a3292e18c45c640a3808a31f2000c04500022cd2023c253008b011434180470199013e37f8402808f011406d83c901de011406d83c9009e011c167865d10161e140f1815908be0634076836501462df4204871b06fa06cc44288bd074605942a4820081db01141ec40db809e011402382cf0cba202c3c2911510f60f6445f836504ae2df438d404f808a011c1678001009e09a406d83c901da03be10782ba81db01140238001009e0b3c06d83c903c605641a782c708be0634399878301e611ec4428889110e22a445e88b110e60bbc19180ad04ce0f6410081650cd2011402382cf0cba202c3c281e302b2117c20d83a3085a07241bd871b031e120421183fc81b701140c681e30e6605040ac40178816005a06cc0d90dc101c683793e0808b0114341823500e20684000822a80e31a0c0228001045101160228071010f173c0c14071a3820114107854700021f5c073875912aa021c03880ed0712036c10540ed88ea0df423081d3292e02d4163834f10ee21f42e188af115618543f987f501ba0c9417480e901da03c4117826b033e08fc0c78156810f0114107854700021f241f781fe808b01143188001273d01163de8045078619a41d4854716d6059421680711c22251a022c7bd0712058c00087d70f0603cc23d88891162398c06e401788ae3a0a000c001008a002c00b8253098a086407785670cf2345a00bc0450206005c02382cf0432197421a83c910161c6c230911502da1e141be840d1f19005e0228087020e0f5c32e8016820f01140818213086a0864083810d0ac6045a043c045090e0864043811b0a8e19e40389115103a21dc3d888c308660e2a081c3d9128e011410c81028237011c3e48086822f000469b410d80022ec2083c00117f1021e41780011b5501162b8804480031a0c0438001020e03341e483690906190425082130812002c15d83e30989041e8e08000820320d467e4001820e021c1e48001098a0404320826906ae084c15d4107810e040408181010002021c2a3895504a619041ab838a8207173407740db80e2151c32080da820320d400080870cca33f41d48b9881b706741c3408784321a0c06680870002040434786610b921a0c0d0814301b601140da8821084e066c13891ff2179040610c88a0810f470410c808681b31ecc3db8b9481af3a243b183d28187512c06140d38892061203dc62700f503463238eb8819b021c64540c783b61ae2000c38f000103160ed858e8157116c194407b8c3e0fb203bc4a3103100463fd8010805f2e14172902680570e0413b402985f22d945e5400b801600a44668044801700a4005838f00021a0c2418eb100560f0c23980ee80570b342418eb106c20a4c03b822301a6113c21f402980520f0c014838f00020b3c01583810922041c5d1811b01dd00ae01482cf002e0e3c00080ef023611e42664029805e19744058799031a1cfc09880c7018a002c1c780010d0600a40438229044a00ac11d87690156051409d84ff103613ec06c81b5163100a632e880b0f0a0e3c000818d0e7e04c448b87f7018a14ac005868309060da4149849f04464a4406b947d0ada1c7c302809b025a01ec298802907020a140b993b3210605947f4916d188d00a60f081b501a242f486290c11f9613d4014407b818a0e3c00083690526)) (q (ReplayFast.packedGroup 6 0x89c6ca41758306021c10b8d50829b021c6a88183029a063c10b8bf1033606646c78d2f0ce212041138d950ca651848db86d7047217d488987ab01ca05d43bb877b0be6101c26d84008473060c0438d51029a085c5f881991a5e08e42118c548473060c0438d51044e365408d814d042e2fc40cd8d8f033234bc20d82391e42047a11cc11b010e35440c1821d174a05b420d809d2129089e06e894c829b046c06e8d97010e35440c18217043e08745f880b3174a11fc3378f3902da11840a68885110e365443c88bd10e6194ca3091b71d9607943c28d89016a095c3cb8ca11a5e1d2c20d884d072235b46c784e30f9615fa0d0c41b072103760438d510306085c06e410d8ca2461a06ec183010e354410e8ba50eaa1ec40198d9517e2037408d904110ee230c2198d2f0f92363c336819b021903760c180871aa2037410f80b281bb08e45f881a101e6060c0438d510eaa1ec433a92170eb203741ef8d2e8343021c6a88487069612842128c5481bb060c0438d51043a2e940198d950c9a19d490b875901ba045e650826d06d63152043c183047a02cc1318ba5022e363c0d08cd908de10744158d9704222fc48528087110e10c422c845d118e133c6508d95012634ba0d0c227030612441334117844e045c3e48d2e822f098c5d2823d0166060c4188d951056365c34d81a119b204ec5f840f9888a194c2c488b501f2045c11042639056365c1318bf10926060c133c83107823652131c1e1047a09c212ec9171b2908f62bb81828473470466c42279056365a106c11b02e22eb20fac20d02ed061e00082248167089c03b8b0b042e2cfc0fa822700ee2c2c059823d16b502ce133807704c62c2a03bc0b316b6099c0c38b55033619b403b822704722d7410e875515fe1ec40864239830e2d540598b5b00ee11fc11c885d15fd08e610e8226830f089c0c38b3f04d608e459d819908ee061c59f80b316b601dc113864d02da16ec89a87b10cde1d545ae423981662d6c3e48276830f08e4059c18703ee088403b8187167e105c2388457044e02cc5a9817110562d7434d862104d22ca459d870d002e0df430880d48167061c59f81f504ba2d541138187167e01dc34d868f0c4222d459487971676005c059893a84bb061c59f8077044e429444388c70e7620ac59d862116b9061e03b822700662d74337825d16aa066c20d87b3043a061c57f425d844e09ac03b82270ca646dc399803316ba106c1cb8b3b04ba2d4c2fa811f0006127c790411fa8c21e5c2fa85890ce2194c8db87f70c6e025c3e5811f0bd90976240841b08c2089ca308653071e164c18992050b5652641bd818f004a10042118b1680ef089c08d807716ba19bc23f8275167609ec5ad94610f4209745a98aff02de0a6213dc07704ef208c5ae425d844e097410e8b3e84eb097459f807716ba046c1138823043a09b45ad8aff0696194ca3091b70f421ccc5a983d516aa09d458f813104f61cfc5a782d5162e0b1c128427586d62c5a12ec07703eb20ac5ae40b390d61d2a03bc0b30236089c12e8aff0caa087459f841d04d220c45ad83c10d36524c3d087990c4211045948b5316760eac03b8b55110e45d443988d30392073400f816500fa2c7c0fa8303060a1d2c1de871d243e10aa134c22703322cec310823884bb046c1348b3b04ea097459f427583c209c60fb932c84d309a408d40b3823609c40598b3e84e3089ca30823884d7087457f4269844e12341e08b5b0166099e4188b3e8167098c5858227043a2bfc0198b5b23822ca423d825d16761f241c0841f16aa19b40cd913502ca02ca12ec2631616089c10e848704ba221443c8b17084a12841b582c10ade2d3a131c217044d01de12e8b3f13522d5423b8227033207e40748077047320c45ad40778caa19d4347886b047201dc40c85df0c4909764d48b55044e00cc10e8b5b15fe11a40cc8415240a2d4c130864f0b1217d43d185c102ca1eb212ccb4919aa0d446a34255a1ea4504190907083fb40247ef83211f5d06a622d8770815f19bc23f8e3503f9005e0cc8017015e06a2015c4210055094e6578823196107b623281ed05dd006e1b28371003609461b2834b06d60dc4128825319d2182c4118cea84a72ca4639860b19d6085c5e8847f23721ccca3087850ca61fdc10e8b8704a63374323844b02de21dc372917519c2383c0754253843a2e1c05a91b90e6651843c28573122e335408d8085083605b48878871039d09461b2836b06e208745c3825319d600cc6748c731652127c4be888112d215bc6748c7316522e1c05a80e319b209443a990330fce2052129c365102249bc1b5882319d246e4393885484a331cc39a8cd882cf11ec079816713ed0926658832d1b2d05260a48bf0847f2dfc9f28ba484771f7c8dc82268463066c0ce8bde8363028c11341558002084c11a414f829e12b2075c47f0fe2075423280b50c8e05bc09e887710fa21ec8ba8231115623f445f890514263ce42c3859b02aa184c2c180eb0696048c001839b0a6a14b40228d2e81d702d423280c905da10f4366803901d6225c8b4824682630e041368481083e1f2c1ff82850de9046e0d8811b17ae04c408d8bd7036208ec68f882b1a4208f624983c0847706c408d8bd7106204c610b8cfc823704c4002811b10c104c62bb81b0800b06c4002821f1669) (q (ReplayFast.packedGroup 6 0x1bc39286a10d3a13dca1a8f410f9d02fe00b821f002e085c5f68017071e055c0af87c910f621cc43b9175017e02cc20d8b2119aa073c8b39182817f005c43d890510ee45d406e8b9f1aee2d3405f860d18a234d41288b7c82af005c3e4821f0ade05146c180011ad9051610b8bec8287087c00b413b802e087c0ff4101842e2fba07ac84302d1037606e80051a8d037610e8101000a08640dd40778b124522002c0170ade037403b8b9f000a005a06ec13b018301340594077809a02cc03b8d29018220c46c040c19056360c05dc621002d01de05d807719a902ee415845b08da104c1a8849911aa21e46e480dd1ae102e622d80f480ef47044158d82809b15dc00b400584222fb2000c0010cde04040c28097122e01dc0028c970a56039466a8d35110a21e4026409790463602026c1cb02b1000600b80011056087c6a340019046360416c804d0a56038c5cf80bb0002221479c818f026e383c6948d7b0c9e19c42c485f509ee1f2c3e191b928c2025c1f0404d800222140bf88110099000643c8891173e208c0b080010a5621e44488b9f1046058416c8187045e055c41580b90376106c1cb8d29018208047a2818d03ee08bc22f815711520b6423f87f103aa108c8b381450286499407982c719b60ba41c99046818311fc43c8891173e208c0b08187045e0e5c694841b02ca0e44105817d0fee002c06086770a5206bca1a930f0d1d061e43c8891173e08740c2c82b1a8d05864088161009b0874026417f80023ce40c78137052e19c42fa80c12869000610d800082ef087c597415581e611ec4fb81f903fe06640aa416ba8c23b6c06341639a0207a46b4415f843a143a0acc21d173d03d60ce84112409009e01380f4827720c441580471b02360c1e08491091a04ec66a41558f9234a209dc13b1a51040e2649231098d0406023815681df45f436e80910b4e148c26440d583d2467436340cd81fa046a051c103020102362338256802f005c051838f0455005e06681550366005c04681d2802f028c22b80c302c611b4206837d002e0d4406a80b30fde061a046c1b3011a0d44114408d836604fc061816308da028c0c3808d03e9028e08d8159034e028c059818706e21094250848701dd056608d80a3045105568e081848187011c0598001046a0554061811a82ab028c21480b281870894061815502ed030e20d838f0c9a03bc02387c90166084c0614155843204fe02380b2821f0b0ca3482b882131a8425540fd8f1a1e446d140ef90460562061c1d302360f8c103402785b2009c57e80b5173501ce3fb823880df0124364404b8de24d1a007c155001e012c102868d0481012e104800e8093114c0259160801f039c007403d823605b4106402784c62bf2007c1550ae6009c0d6800f08a211242b7867b03b601bc10b82030d161a342b5862503f614a4293817f00e600f402491e30096458404887090df60af490e80c2809300f42df8453072a01240e287091bb901ce01382030cf615ac294817f035a003c22881550d1a076c34581fb0e42149c108821700de15cc0c784490ade029440591b7004a48748c58751048a1c242548073167a102403e81cd17ba21c443c8ccb170e3b3c66e406f82aa009c0d6806f042e10aa062c64f27dd01be013800f00de05542bb81ad0cf6085c101868d06f215ac312855b0a52149c1a1406f82aa15cc38f85770136009c0d6800f08a211242b781db059a01bc10b82030d161a341bb81fb0e4231347f491e312b6415c22691cd176e2314587404d809a35244118d4a809b20c44158d84804f055407382112756043c08483eb042e003c22884490ade076c2e4868b0ae6154c34693ef0bde031407782d905a2013440591b7004a129490e82fb0dc61beca4c838f004e0964059811901fa354a08cc351105633aa07ec0870d662e62013c02701fa433c121888f24521354888404d82aa085c02640fda22e03f488840ef85ae1cac061d1b70149003e0aa867b001e18bc319856b0d1a080c59c405f80be1bbc37890f680bf453c37b90fa801f055410b800f009b039c052400f82aa19ec329800f02320d242b586250a4e1a342f487090049003e0aa815f001e0b640ed8ae51116194c22a856f0cf61724346857328c2245c8db8e9f01864d5c1d683b10e961d04371816b0ad618949d5852911be013409f8629004e03bc895805f224d03be3f580ee80bf473402f84dd11d223bc8ef88a5123243349a390e281df41e48a580ef00be12e20b5c2030bde18a40b582690fd64272134c1bf04cf1fac862416ba12a44ac86b9127224613bc0b5400f911605541e086530ade19ec3469461236e1e7c02c8751001e080c282415f82aa076c22a867b02be099c0aa86530ade51ea133c1550cf6057c32981db0023202c8db80110fb9057e2fa857f02be50d20aac04702a9098e05b80b916fd050e0a1834f028908a611a8001016506c600081b082ab055405941978452065a12ec7450a3908f65dc8831173108e63fc80a4844f10743f64183a1ee43f42e590b082eb1b749cd4117a7863d7c08b414d9062300a08bd463098e45f41db408782ea2fc40438d8f029a03746cb83d5104609746c44087844e060c0438d51029a03746cb87f70ca6085ca3091b7122e2fc410f821d0f0a1ccc6c4847f0cde02cc5d2816f053234bc0758116844f) (ReplayFast.packedGroup 6 0x2394493833300623f3c03286f703ae0f947d5855f1fad063638a852b009a16040c682b70daa1a347ea418d8a561c54026858101860a8415b86d50d9e00c444789270d1a074c7ef82e300ca0f940c682058abe40220fdc0652379030e00b87150da60adc15981fb0ab21a34061911083f71b5415981b105420adc36986cf0da21c5435d80170d1a3fac886802d030a07ec2ab911080971c54295804b0b0106367d78fdf1faa48cc7fe404b85421c54026818d056e1b5436786d10d76155c2ac868d016602147ef900720123ebc805804b1fa907ee0d8905f223a43ac88d804b2231074e0e9900683f3437c0c28fd883eb368c0f5c8311aa507a63c2816883ab00149609157229a061c80341d3830a453203ac0750de5068e0d1881c839b05bc0b88b6083672ebc0b680a99a2a05bc5c74021870202a40104197810a07320b5c647018d052e05a912081b714e42d440d38baa2c6a063c38d2929030e7f581852219028e88b910d02fe4442030c0c30366028c1a5816b00c2031c06d8c40818f194c063814b01a6203a0a5c14b018d05ae03081b303b6028c166816b070230040638c67104e31a20b5c0c3036608440cb8b730236105c06d816b18cd065e0d980a30696036c0cb8c3b1882018416680c7061a052e3a3814a832f030c06d80a300c2319c049882b18d1030e06180a383aa15cc051811d032e0b341a581d283ab10ac0ea41e58d1a07420eac1d50d2e1a3411380851fe907560ea811d0b01075608e834b0ade065c05182cd03a723ac71141d180063fea0e5d07120ea05fc83c41c7a07240d40bf9036837745740bf91448367216c61f40758f6e1ecc6a0406180ea30fa025c22d0de2012c391889d114a01849e741b1835e433a09cc6f7027103d60f780f4835f1a3400b412781e6049c0f588630c0e0c7a0d3c42116f500860e8802083434c5c0d040cf8eee033a0d1c35f23b5004e0099136834313b426c400189ea00020c6c4b70001061e2798000830b13c4000417f89de00020bec4d3000105de2688000827704ec8a541758e6608ea0b3c34f02cd03de21280f680f718d403d404b80ba012a0b4d4610361058e1e081b082c30174025889f12860c8437887230ebd008e22b802281570d4c05540898da60222004c0150011057e1da87a882af060401981fe82ab046c0f88c8c828b46dc0ff413ba18a172c8ae4085810a000209cc06510ad025e0208096826310740e6410397ca066c6ac40eb8836046a06ec41d187d02fe157871e812f4b040ba84c880db01b42a780c509d5009e3049494800b3fa40004003896a00060028d47002e085c00081430165000600b809728c200cc8dc802701d6037408e80030f2e00040f1874b026219c42fa84e50afe50d43e5928b0f52040c12d400181ba2e7c05f80eb002e025c8dc87330002325c23280b5292a1afc303831f114d000e00b8097004e02fc06e8b9f02be3a5c0a0800302c5000600b8097004e02fc06e8b9f0002057c0a081390007078c64881e918e9000608e8017012e00cc01380eb01ba2e7c001813902da342c0008d00827302fc00b80dd173e3a5c0a08cd101ca323a098c0dd173e360c23f80011a0235ac0b681a08007025c00b8033004e03ac05f80dd173e078c0018d8308fe04c40b68d06826303745cf814118ea06846494003802e078c8dc87330ca61fdc05f80dd173e19c42fa85890a8214ec2df81c702ca000c0a082511819025e05f80dd173e025c82088e70c9605646b74097804e005c0bb802701ba2e7c05f8d091c96056468040278286025c07580bf002e03745cf81390066009c5a68d7702de04f474b8c9b03c635c2013c47f0cde005ca308799237202fc06e8b9f1ae605bc09e81e707aa0a64694802703c609740988c92804f09b406e802706d6313209cc09701ba2e7c05f8139002e14345a18e4b0ade35a209cc0bf002e03745cf8b4b1aea05bc0a24097812e04e448b826d002e04ec05f80dd173e224464c836b189d025e09c8917083e0e0405f80dd173e3a440b28971046e025a09cc0dd173e02fc09c81651d22245c00b821f1696051674b813b8ade35ba09cc0eb1a5204e40a281b5122e04ec0d18d291b061eec3e88823082a42fc2128c4e828b04e400b91610f42025a09cc017027245843d1826082731d5432792ad0f361df442840eb802e087c00b80bf01ba2e7c0758bef08d22c1c0dc856f17d103ae05f80dd173e04e45e9891717d605bc09e8bc903c62fa474b80ea827302fc06e8b9f08c2239c0b6864b03ca2fa40f18bc9016a03ae0a18b06817f005c0a2801702aa51843c2803310f6241443b917501ba2e7c05f891701d635dc0b786470b36183490d8d2904da087c5a68c511a6a0942075c155017e21dc8ba8f39031e03ac7078d2881d7005c32994610f32245c3c291b90e6600cc3fb80dd173e0f1c0b98139043e1c2498d874b1ae6325c07580b2817f02fc08d415582022fb443b9175012e005c8e08cd5043e05540594097812e360a080c217002d03de1b5824b235102fe05f801710f621cc08080f70066360c10b8bed10ee45d409b8d7a820302fc00b80dd173e19346bd841b07c6051207bc01701ba2e7c6be80f70336040205fc01701ba2e7c43d88bf017e34a4137815702b315bc00b41579a5219c41c780dd173e095c3c2878d28c235d432785f50b12)))) (q (q (ReplayFast.packedGroup 6 0x4fe3298016824b44340008fea82471bf4071411d842a005a082c21b002d035e06b80a481fb05fc86140f58ae6005a002c51b000903c610e801681c71c7c007871681af124406b40e1980a208c60140d3810a0cda065ced504bd030ea3091b70e961ddc401408181e20d44674401d83be077400e404f80da013c38b406d8e3e003c8d140579ed64c52023c6bd001e1c7a021c49302c500ee0cd8fca806f0664396402f80ca0682016d3e109d1008e1be8022802b193c2fd85b30b4216c469e400f8d9e00bc00786d10daa00b400a8043027e1a343f3912c805f00dc36886d5005a0054021813f0ade1b3c4048715005e0d2c1b5801b02ea092410b81490cde00c6042833c805f04fc4048ec50d1a0874071802f04a5003e01b86d10daa00b400a8043027e15bc36788090062003c762821d01c624fc129400f806200dc36886d5005a0054021813f0ade1b3c40486d30e2a1a7c34e86a106960ad41b5801b06ca05d4124876f08fa00ec129804700ae083c00780e3047e1f3405a90451026410a02bc0e902ea0524337821d029608fa023c217029203cc83b805720e500ee34e80370d3e00541b2876f0da21b3c40486d5005a010c09f856f00620dac124817500361a842ac854f042e05240798e5f20fe397484385d710261f3484440318da21b540168015008604fc3678030806f1b4436a802d002a010c09f86cf007600c401d80150da21b540168043027e3d042b786cf0da61c543468809006e44bc15a91a91d8a106c27e404382a215dc08e403b802a51dc2af8f41005a1b543698715002e1f9c01d804700861a3489140478d1a449a021c68d008e41a486b82b50546440c08290f0807700b4367868d2259005636786d10e2a01cc00a80172736029402182b500761f9c036403b8ce6156401d406d802e1b44369868d006d015e0c28fb280871b3c36880172736029401686d30e2a1a7402188472382005c036890100ad01b600b87c90bfa015a021c6cf0da2005c9cd8577014a005401686d50e2a0a8c036848d008603aa036c6cf0da2005c9cd80a5238215dc00a802d00da125c2738d2705b2103c0aa406d802e1b443f3868d2239010e1e284ad09bd00ee2ab854f017a206458d834701a5005638a8073005a1b5436986cf0da21a7400b939b0aee02948e08015010244cc89290d900760ad4151910521e6139c16c81f112520334281806d20da48cc894403ba24a0204339912d1fee061401d9128802b1b3c368801727360294339871500e600b436a86d3019600540d88ebf21a60ad406190d70077155c2a785d7017a2c6c40c40158d9e1b4400b939b0ade15dc05980a5238219cc01686d50da61c5400a82b5053a0dd416c80851bb23fc47ed8191111e48a4043852f1f460bd401d90651b72068c2ab85c903f63fca01dcff902360e7407a8fba802b005c2b780cb0d9e1b449cd80a50aee19cc38a8073005a1b543699101220e3bdc05980851fca03840f88929280a046c01d93e11b72010c1ce80150aa2195484891030b4a0622070c0e11c0a40aa069c6730aae153c911881912561a2c2f24043871e1b4c3689101220e0e74848804301c24552021cef70daa1b3c49494051086010c6dc818b0aa216bc88140cb8d9e1b4400b939b014a47042bb80730daa0d2c27394051b7224742ab85510da21b3c01681f10236005c2bb86d5280a24a42b780cb0ce64e6c36987150d3a1a8402b82a327c201a43ed86550c6e0c2422483fd0fa6034c22980fd225d04768d4822a81c314bc04340c39fa2061486a40a78d1a3faa02bc68d008e1f9c01b404b876a4892023cff5224606148934037a28645440c2900a80631a348af402d8d9e0adc0618037005a030409180470d1a401a016c1af056e1b5402b80c1023a3f54061803700620a8415b86d10d760494171888f1126249c49e802d0d221ce434981d710023f8a016c031009600b202bc0370186048c0604037818200b42ac82b7006e011c3468fae806f1c540424031818600b42ac80170d1a1b4c15b80370182048c838402d802e00c415b86d3006e00b43469136806f1a347fd402d8d9e1b4c018802d0d1a44fa016c6d10d9e1b4c36a80c3006200dc37b939b05661aec34690db2286461401682e300a6015c657888f11261f641e38929124e25bc8a2814710be1c842838811044500de15081af21e900c60d787150062061415090f701861b5486e86cf056e074c092888f124e1d6c8a78893127a0b8c36891510d76200439b86930abe252c83a4031856e00c40d78ffc80630a8415b8031006e06bc7ef403180620adc36a888f014e06bc7ea40a781860adc36786bb007206440928247281a0b642618081200e0e3c7d38017008615dc2b78673014e03842d78c6e806f1c5415b80c30062249c37b81d700ca0f9491481fb0b9200dc30186010ce606347d88df31be2154c2d7418d8abe15446e18dc10b5d00de1028fae8063030c15082b70daa1b3c3688715031a00dc01881f920063f8c8078053020a22544478fb3124e0f942af9012831b3ef47db8fb51f82019401c8053020a223c7d4892707ca157c7e14031831a165401b80c305420adc36a86cf1fa63f747ff8031073a0b8c44789271282081c800855f1f5a075c34a88010f29081e39183190de21d720c6c595006e030c15082b70daa1aec0c684bd11ba) (q (ReplayFast.packedGroup 6 0x1614322866d0ba22434481918902ca2c22017cd5b1aaa10bc017401580621f9c3f5840901d6010c0aa841d002a06cc6b18b991cae354a00ac11d016603d40ed828d0f8e12340ba87f901c60614042801300be0cfc00a405f851a1f1c0ba87f922b63d8c02080ee809f199c0684031820210240a180330836046c0ff87e7035e05d405e826d0abe00cc0a180b3009e00c418e91cd238203cc61140318cda0d2c00d80f50061013e136834b18062f14708801b179a2594022c159010d00863b08020806b063c01c402f8dce2f9a012c415083a349c20d8415083a1f843f584090236029406e87f7027e074c0b48799006a1f2c035807b004a1d2c395888b046a06840ec81050c6e17941f9812b06ea139c2ea85e3222243ac88b805f005e084201ac38101ea00d40bd8105016602140d7915d042247ec806403581ea245c0b481d30dae04fc3fb8381022e013c8ae8f85006a451c2e980450185013e02781ad0469026e48b80a480c710746b240538916018c4ae4039821a0342006c04d0136004c9bc82b7054600e4114800d234e5222006c039002601b40ac800d0b22038c353822900a6013404d800f05460abc15b93790096399c73f80ff03062f7410c829481ff03f40a288f1234e2dda029c04d0136004c9bc8b7d00730134025809b0026003c15b804f009a060404d801305460abc9bc81b50376430c86090b7215242c40bb80390d9a03fc44e91df00a650340c890c7204a0b642a48e0481ff013442f81d706221c0a067c23900090286026812480e33d9c7a781871bc901767198130802706bc026800500ba06049e9805106962df43c3810101fa004c10b8223037e089c10e816d084a2f540cc8cf080d71c9c067405d809a001402e804b27a6004c10b822300d606fc10e8423037501ae026800500ba012c111819b0376053405d825080bb0144080804d000a01743c38223033a20f41f580b30232349a02ec101009a0564002815511e2024c0e3401380a201340098005262a019c0e581ef038e04840594013800a013498a8f6b0012245c00980a514660882009c051000a4f4c026931500d60174256834b020205cc21284a1090e004a02ec0fd03fe002448b8f6a80a3013412b81af000a01c40c0805d27a60a9c0268005129e08740a787eb000a4c5403381cb00d60144870914b227a431487c822d0d9a00e4492889d114646d48ef8191048e0b641c787750b2612f42958e05032a071c05086aa80bb01340388181035e001412b93d3129e0a9c14d821d04b6092402591fb040606dc0e583c700ba425c0bf909a80bb03fc89b90dd21ee04cc375805d13f503fe0bf86e902fa436c87a80ff04e5096e002914b21c244f484e90f9026606fc44790c5124e47ec96683c7036d01c60d7800504ae01344a7821d00e204040258249218a06fc84e4249849205fc84d81bf2185092686081bf212d01c60d7800504ae053c080804d262a253c10e93d306d60a6c078849d00e200247b581c7122e137c0ff824904cd09663bb81a284af06bc051425197ca20ac602414d829a2f92049c0870166098c05b8b99047a20ac0498bba846f021c11b811a8493066c0ce8447178e02d45b1413982724b32122c4691ac508ee0dd823a84874c44187423b8fa201d47e640cf8dae033a11cc06d0452290211bc64b065504ee39981d281fb041414b40658fca402a009c7d100ca04ec009830701f908d60268220843f063410f422f829218da112c46d1cb1082e106804d041e12b400241bd8b161ddc10541bb846234dc0cc8bf8836704740c040a981520e3c0b881b2824b0dd42738124830b0e042fe90831c9d027e326832a812b31840cd8bc4811301a40d7900680d302140604035806a06bc032c1bb22a500d60448065008206bc026809b012a4f2c034806b2102432487e8c45013e06144a782ab223e439499e8317113a09e48ef903f00a6150c01a88f103de42820c2d131037e4284a1587e522c902260d7822480cb06bc8ae400d809a454c006900d01360ad428882a3055e447c8a290fd21ca019437b8089111e249c0eb83e52102157c8b14089a1fe064481f82d91c0900368a98185045e4514898937d241a4a8c044800d03f608a481f90a122c606f4864920911c643f41419080845f06140e1914501124282113c227172105762c4815c845704fc01242298df2038a113c19d03322d9a112d00d22ba061c8a9421d843a449a092c125222d088e86190c102fe431210fc1a10312151210ed12b02fe448a10dd0f922b20c8483c42199f2e0f2c1e690c8842f426c84b817f2139085664680b51731084e81c87eb206101de0d0807681170684071806d011508362c4820c8423038c036885280ef062403b40c39aa6000c04340178186005a053c0a7002d005600a801683cb079400b420fa3aa005a106d397002d025e04b801684170a2c00b415782ae005a024c049002d01be0378016818b031400b411f823e005a07cc0f9002d039607280168413111400b42078d36005a102c4f7002d07ee2bf801683f30f0400b41f188a6005a0efd161002d0776a30801683a746e400b40938126005a0d8d113002d068e9568016806700cc00b41a18ce2005a0c6c5f5002d062e2fc80168313193c00b41758cea005a0aac211002d05462bc801682971a2400b41498d0e005a0a3c655002d) (ReplayFast.packedGroup 6 0x308a051c1af20090246041808500d2078438f81230452038c37f82650216039429480df049a0ae42048425046d0216042800501c623e40f987a5055a1c7a002c1af022e1564002408383c24f4c0a0836b01060214048824b049a04c4063804f023502460f0814101064f4c1b5830f11e61b5c0d78087016e0242042d1e30485020e9e9836b017e1e92000c0f500d200041ee891700eb005411b400181ea055c0348085006607840fb800700ea020c70881af0e3e0004611408383ee06d411d407583ee4f4c708806d80ea020a003c1d30e66001c3a3808503ba1fdc03680a301920312003c0690162001c1b5934e80db01a438f812500da038c1b5805f29321094125831b00ae043a051c1af000a4f4c0a7811d06d6072c07b80a2821b082409f85570a9e0434520415d906233a20abc1e102a707dc11a412f82021f24070400181ea004c2fe85570ab20002092c0b106ba001a062c4e5027e1fdc2aa8016807f051c0ac868f292600fc09286d723f61d4400b85ef0e020902060c06903120634097854f1bca06346f380c480e306342c485570aa22ce406380c5018201c20a7c141038d052e17581288183142c257404f809e0302049c3010181013602680928293065c0604057809a015a00dc04d0035012e026804a81b7052406d4145809a087a0a1c2150181005e0a48016805b013401640cb819603020a0c04d11e1011e0a4804680c30184060413d8d62030209cc04d02ad04de13180c082671afc0604131809a4f32040c04d0101002e026800a805300a40604111809a0442089c1130181045608a80c0825f01340a48544816302c406040ab81560302095c82d018104a60268180824f01340ff412582921412090cdc9018104760268e66823305240bc41179c620302086c14905b5042e0268e2e820f0cec06041059c960302081c1b9018103fe0a48778816b02d406040f986a60302079c0f3018103de09080c0816f02dc06040ef825e0302076c129018103960a4856a80ff01fc06040df809a037a06ec04d06e903661a780c081ab0364041406381a60554435804d02921fdc2c4818900c6088431b94930e520b22069c04d01f1031e063801280bf017c1024077831a01da064c14b23c1031e0c6820a801f003c41240a9827e0e7a046c18d041902160f180e4802304fc008405383be07c40c684bf09f21ea4029404f810a0e3c02780a90eae02743c881af213d02166d1804f809e021432680c723ae1e3462e808d1c2234c2063c4630f1a2012042cbad009f013c063879302e20e3c3ab809d0192428c04287528193013c063823f010b38445b9404f809a031c3c9817108c60e3c3ab809d01aa013c04381ff016e1cd43e4902304a6384413e8fc5010a062c84f40c7809a1e4c0b88463071e1d5c04e8101018e145c286804f10f6021c0ff89050d6e427c0c58002818f1e4c0b88463081a0df40c983a311822da443a819902a5030e2028012817b1fdc0d3888a81671ee42cd81e90235024681c87e52079020e0dd81b50fa206bc86440018436095400081fc80d73ebc7ef81612011009602680250165018e026835a80bf06242aa81fa80b7041c006405382ba2ce2020c45b048900e60c481aa806b36946b28ecf177500c6041892c804b32c41a98d648037010478a4015802a006c3e487e70fd6105420d8025004e0c442c887c528ee1f242e480f504723d043b081af22b6452c0488139000a38ac87c4027986e046c1498cc0804b105420e801500361f24693401b802a006c0138823004a00be0a180b3082a106c61b85171a7e046c080891705262f7c6988cc10cde05bc3238b21018e221401c8c86804f10546a0401b802a00940a18101016603c420d811b04da0d2c01380e116d22f140e989171c22006c3998bf500622f32013c41b023609b41a580f1028602cc20e802708fe19bc01a802f16e500d620d811b04da0d2c1c0840901e2050c059841d004e208c3f5803518ce0c743fb81d3122e1ccc62e816f0c8e014c6118eb1182a0afc05a813d021607b443b82c522ea093c79c81c11bd1014e059831116420dcc442803983c621e474b8086806b1074013866f08fe106c08d826d0696050c059802f803603cc07a80d2804f10246b2814302021204059841b180a03c4634811b17763844136838119620d2c00d82c7016a119407981271b52070c43b8140802b00540138020802b005401380a50fce1f84204841d00c603ac6ac866b122e05a46a98799005e0f54128402f9ab2055402980351731009e00a87e70fc2050c20a841b005e03c401340318c8e0b1c05a80c8804f046c059826d0202009c0ff8dad18c22ec45fc89170cde384400d8d9b02d632a2013c10104da00c4013891701c200e45dd8c691b6a384400d805b04a500e60cd882308fe04dc6338bb9075e2214708860910f2525412940279b4a2eb45fa8c5d08fe04dc0cd8e11110a0ebc6538879004d00c601883d50cda066c01c8bba80632da45e2804f1c2211945e6402f9a82046c69b8517104619ac69f8101122e08c401c8d30802b005401781430b2200cc12c81ff082a106ca3b8759023602cc61b80f70526321c660810102ce2f7a017c0150043107420a8d26802b03ac00a8031091a058c1c08175017a0a343e087e70fc2102420e80ed005e1f1c010402f829a00bc0f58d590206))) (q (ReplayFast.packedGroup 6 0x1642003c00b000a001c0a2800d00da164411c80119636030c007c15919e500369e98b7d0009001e00280f10002002c5fa93d300fa001402b80070ffe00cc5be800d180a2f7c017826f0736046c23284250636092c5e6400d80022da2003c00100162fd4000800b00fa2da46018469000d002e0808005801e055407a8005173200340078011002e00640348005047a02a45bf80f90016029a00cc493008e006c51980c726be101450e40178022003400280d30479004600781550021003e0008be500021074006800516d20534128891729261a3c0fc80bb040e046c399878508d6145c0958bd108ae007c24c837d02ca234c46a8201118622a405684cf026603f444d8bcc801b0004006814d001a00140aa823c801b0004006800f00020564043800d01f6005c0218bf501ea06bc016400d802e00140008b99001a010c5b44017802e006411a401f8002001412881f90176081c28b846b0256008a00cc1d902b204fc00c868f292652642d5815b0e96046407f8551148100660008251002f05540ac809d002202a4258803d010e04dc0d79020802300140068b98801f0554128400d90562eea005d1c101b9001e00a839a800b0014003800b001a07d420e81a91d9e003c0c7887911aa20c465780ab020e007c08d8d3f00560572005c00b000a354c0b7801501ea009a006c00b000e00140f0841d001a046c3ab809d019a00f441880271b4608cc84f818b02510036003800d001f20c4633400d800210740038041000a07d432381a91d9e0e6c0c7887b10f201f448288d5105620c46da8c03033e039c0068d3f1f2a02e411281290696020400780d6801b1f240a5400b800e0104002887110f23b2c0fa4007800a001c0068d53001621c443c809303c6021a005c00d000a354c005887b01260112005c001001a00146a9816f187e001c5f280a91aca191c482890f0022005c09480190042009c0e4818f0015006612581db09160e040d684df017a36f41cc401787b60bac693400b800200345f280051aa605bc32381db00161e140ee400b831624143fb813f0b36160c005822e8023000448288bf000a00346a9816f000e0b64075811b039e07242308313046609bc3c886b700fe0dfc1d381a510da0642006c007027e001420e80110236006432381a91d9e08cc3c8832b031e21ec094806910e624140c5800d002d00660008bf501520152008c001000e001441581e302d2074c04387850f32192c090874b10f621cc482800d17ea010c6d2400d883a06a40b7859b01a2063c01385830252062c2718b38800f00043fb813f000a078400a800717ca354c0a18c8d03b6191c0b781e708ca0e6c43d920500d224140c780b30b06161411781290316002e1788b3909c601ea003c015000a078422d882b000e369401a802519621b1443e80b5087222ac09d82ee800f005400281e1238203740898007013a00f4848842702b20134258901a800f07840218234800b03d40348005083a07840ac808700ea02dc090887d10f6219c43980ed029203a40c78235033e026a002c15901ea01a403a809b0002056404380b701ea01a403a8be50926470448b80470082358c08180cb10fa21ec1a58061022a219c439824b01da03a40cf818f0512052493d8020800703d40344001835e03d4005815302b2005400081f700d2000c0028de51fea379c5b98423000e00cc0e9873301aa162401c808b01824a2c0ea40078002002c034800516e6054c00a8ff5084610946f38de50006056400380770b12017c04580c11772460493a80c6800f07dc0da803b024d001600180690016054c0ac800103ee05049e98145009600149e981590066074c04b805b00b2384406a4005802a00040438127033600c485e902501d203cc14f8137026a2e1a001c0690016054c0ac8015000207dc00683dd000a001c0018086800f07740d89499000e016a002c15907ba07740e98de51fea127c24d8b73084a06c4008949905fa038c002400d80d2002c0a98159002a0004043804f0236000c7fa842516e5000e28093d3002a00040fb8293084a0474834912301e6000c5c1400b802a076407a800d035e03c403980690016029448b801901fa051402f803907ea3fd200cc069002a066c01b80af1ac9002e07a800d035e03c400a91c10032470411c881102b201a4078807303b203f4005806300ee16240a280710f92154c044808f00d500660348037006203cc665400d835e003407a80f102b2029400c808700d208e401f85010132017603280a2807f07d400181f7007e047483880f302ba332a01fc06903ca07d2006c0f503ee03c4a4981dd025a1b5c01f8239238206bc00680cf01421d04086400d828e0032016c069028e00b201fc0f102b201a40968147010e06bc02e802d83a20036016811100ce00fc006405d9aa601564158da4806f066c02e90a4804f01a40e74001800203d40ac8157010601a40f084b1010e01d405b802703a6302c02a4027871e02dc0348253112221f443d886710e603bc01b834b01b209b4013408380d207842588015010e192c05b832b023608e402ac1af04263e9421293d2800303d40ac800080334704052400182ae000400c834b06d60d840438c2318ce03cc09e40198002020c03481f7010a02b4048808700ea0064633810510fa21ec433887301da00dc0798c3700aa) (q (ReplayFast.packedGroup 4 0x4045fa800301ea06bc00281010012001c034800f00163efa001c1af000e00540018ff480171094005400d800a0034708800e801b0014006849f0002001408080f1000e06bc00a8ff500d20544258802920610036002800d0846003e000800502022f12006d38f0009002e000800501e20732004c00502020004005800d001202740038005001e057c008806d28ee04e407a806904724d7c5ef8013033a16cc7e5401181ea002c006800f02be06bc00a8069000e00147e58ff508460252007c0010016003404e8007000a063400780f500d2379408f812e801f002c006809d031a002400291cf041e464c38382a51e82002404e81c50e4201240f8805300de007406d400d81e20012005c0f5035e01a40038005002a3fd421283b90e3e0172003c0f5001600149e9800706d60ac414d82b5001a120400791f50806296c025814500221d5ca4c81d304ba06c2008c1af00f1003e0008011001a4f4c00382a7000a03c4005800f028a1f2c02b8489002e077407040178eae16ac115400f80224f4c00382b506960424202800f00a100460008005001a4f4c003829b01e2002c03e80330f92012c0b9811b002a2da404f8c02801b000400293d3000e002c15a800d028a2fd400a800127a60014003836b01e2002c03e8b6907062f32006c06d0022) (ReplayFast.packedGroup 1 0x10012000c04681df0dba06bc0028101001a056407a80c109924a2c1074003800206bc0028101001a00240368591037a068a000c001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38765 : (runProg 6 (evenMask 217) (s38765,get4 s38765 0) p38765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h44 h56 h60 h64 h76 h80 h94 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3169 64),Z6852,(R u1 Z3 1)⟩,⟨Z750,(R Z4276 u20 20),Z750,Z750⟩,⟨Z1409,Z5306,Z1409,Z1409⟩,⟨(R (R Z2292 u76 76) u124 124),Z6035,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩⟩,⟨⟨(R u12 Z150 12),Z3458,(R Z7156 u44 44),(R u12 Z150 12)⟩,⟨Z972,Z4527,Z972,Z972⟩,⟨(R u93 Z1580 93),Z5442,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2424 109),(R Z6208 u44 44),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3707,Z7633,(R Z325 u39 39)⟩,⟨Z1134,(R Z4768 u20 20),Z1134,Z1134⟩,⟨(R u104 Z1851 104),Z5608,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2612 113),Z6460,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z505,Z3998,Z505,Z505⟩,⟨(R u93 Z1281 93),Z5103,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u104 Z2082 104) u120 120),(R (R Z5784 u56 56) u120 120),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u113 Z2939 113),Z6662,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3263,(R Z6910 u44 44),(R u65 Z31 65)⟩,⟨(R u80 (R Z824 u76 76) 80),Z4326,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1441,(R Z5335 u20 20),Z1441,Z1441⟩,⟨(R u109 Z2316 109),(R Z6076 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3503,(R Z7276 u44 44),(R u1 Z195 1)⟩,⟨Z1024,(R (R Z4575 u56 56) u120 120),Z1024,Z1024⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5477 u56 56) u120 120),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u113 Z2508 113),Z6256,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z356,Z3759,Z7680,Z356⟩,⟨Z1167,Z4816,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5649 u56 56) u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6506 u44 44),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z525,Z4122,Z525,Z525⟩,⟨Z1329,Z5158,Z1329,Z1329⟩,⟨Z2164,Z5846,Z2164,Z2164⟩,⟨Z2991,Z6704,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,Z7029,(R u65 Z65 65)⟩,⟨Z901,Z4388,Z901,Z901⟩,⟨(R u93 Z1489 93),(R Z5371 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z6123,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z270,Z3569,(R Z7355 u44 44),Z270⟩,⟨Z1040,(R (R Z4660 u56 56) u120 120),Z1040,Z1040⟩,⟨Z1754,(R (R Z5528 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u49 Z2525 49),Z6362,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u80 Z390 80),Z3818,(R Z7750 u44 44),(R u80 Z390 80)⟩,⟨Z1196,Z4859,Z1196,Z1196⟩,⟨(R u104 Z1962 104),(R (R Z5704 u56 56) u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2769,Z6550,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z573 12),Z4170,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R Z1356 u94 94),(R Z5194 u20 20),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2185,Z5958,Z2185,Z2185⟩,⟨Z3038,Z6759,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3385,Z7112,(R u1 Z102 1)⟩,⟨Z932,Z4462,Z932,Z932⟩,⟨(R u29 Z1506 29),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),Z6164,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z296,Z3635,(R Z7546 u44 44),Z296⟩,⟨Z1107,Z4702,Z1107,Z1107⟩,⟨(R u103 Z1798 103),(R (R Z5573 u56 56) u120 120),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2558 113),Z6416,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3873,(R Z7825 u44 44),(R u65 Z447 65)⟩,⟨Z1229,Z5060,Z1229,Z1229⟩,⟨(R u103 Z2015 103),Z5746,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2827 103),Z6592,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z671,Z4228,Z671,Z671⟩,⟨Z1385,Z5257,Z1385,Z1385⟩,⟨Z2230,Z5994,Z2230,Z2230⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6812,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3206 u94 94) u128 128),(R Z6865 u44 44),(R u65 Z19 65)⟩,⟨(R u80 Z758 80),(R Z4295 u20 20),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1413,(R Z5313 u20 20),Z1413,Z1413⟩,⟨(R u45 Z2298 45),Z6048,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z173,Z3464,Z7170,Z173⟩,⟨Z984,Z4535,Z984,Z984⟩,⟨(R u93 Z1590 93),Z5453,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u104 Z2472 104),Z6218,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u103 Z335 103),Z3715,Z7641,(R u103 Z335 103)⟩,⟨(R Z1143 u94 94),Z4779,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u104 Z1856 104),Z5615,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2616 113),Z6472,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4009,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1293 93),Z5117,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),(R (R Z5798 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2950 60),Z6674,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 (R u60 Z3270 60) 64),Z6956,(R u1 Z36 1)⟩,⟨(R u80 (R Z828 u76 76) 80),Z4336,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5345 u20 20),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2320 109),Z6084,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3528,(R Z7313 u44 44),(R u65 Z232 65)⟩,⟨Z1028,Z4593,Z1028,Z1028⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5495 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6268 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3767,Z7700,(R (R Z375 u16 16) u40 40)⟩,⟨Z1172,(R (R Z4822 u56 56) u120 120),Z1172,Z1172⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5668 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2713 113),Z6514,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z554,Z4132,Z554,Z554⟩,⟨Z1335,Z5164,Z1335,Z1335⟩,⟨Z2171,Z5855,Z2171,Z2171⟩,⟨(R Z2995 u124 124),Z6731,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3337,Z7047,(R u65 Z69 65)⟩,⟨Z908,(R (R Z4406 u56 56) u120 120),Z908,Z908⟩,⟨(R u93 Z1493 93),(R Z5376 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z6132,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z282,Z3589,(R Z7381 u44 44),Z282⟩,⟨(R u29 Z1056 29),Z4670,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1761,Z5537,Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z6378,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u104 Z395 104),Z3825,Z7761,(R u104 Z395 104)⟩,⟨Z1200,(R (R Z4864 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u104 Z1966 104),Z5715,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2779,Z6558,Z2779,Z2779⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z4175 u56 56) u120 120),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1362,Z5212,Z1362,Z1362⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨Z3044,Z6770,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3399,(R Z7121 u44 44),(R u65 Z116 65)⟩,⟨Z953,Z4476,Z953,Z953⟩,⟨(R u29 Z1510 29),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),Z6182,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z300,Z3644,Z7567,Z300⟩,⟨Z1116,Z4707,Z1116,Z1116⟩,⟨(R u103 Z1810 103),(R (R Z5582 u56 56) u120 120),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2578 49),Z6428,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z465,Z3879,Z7844,Z465⟩,⟨Z1235,(R (R Z5069 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u103 Z2022 103),Z5754,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2831,(R Z6632 u44 44),Z2831,Z2831⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4240 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1393,Z5268,Z1393,Z1393⟩,⟨Z2236,Z6006,Z2236,Z2236⟩,⟨(R u60 Z3067 60),Z6820,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,Z6876,(R u65 Z23 65)⟩,⟨(R u80 Z807 80),(R Z4310 u20 20),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u12 Z1419 12),(R Z5320 u20 20),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2304 45),Z6055,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z186,Z3489,Z7227,Z186⟩,⟨Z1016,(R (R Z4540 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u93 Z1594 93),Z5466,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2491 49),Z6238,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3721,(R Z7653 u44 44),(R u103 Z342 103)⟩,⟨Z1148,(R Z4789 u20 20),Z1148,Z1148⟩,⟨Z1860,Z5633,Z1860,Z1860⟩,⟨(R (R Z2651 u20 20) u56 56),Z6482,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u12 Z513 12),Z4030,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1309,Z5132,Z1309,Z1309⟩,⟨Z2133,(R (R Z5807 u56 56) u120 120),Z2133,Z2133⟩,⟨(R u60 Z2962 60),Z6681,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 (R u60 Z3277 60) 64),(R Z6985 u44 44),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4354 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1469 29),(R Z5353 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),Z6094,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z256,Z3540,(R Z7325 u44 44),Z256⟩,⟨Z1032,(R (R Z4608 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5505 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6278,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3794,(R Z7716 u44 44),(R u80 Z381 80)⟩,⟨Z1177,Z4831,Z1177,Z1177⟩,⟨(R Z1946 u40 40),(R (R Z5689 u56 56) u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2731,Z6524,Z2731,Z2731⟩⟩,⟨⟨(R Z559 u76 76),Z4143,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1342,(R (R Z5179 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2176,(R (R Z5865 u56 56) u120 120),Z2176,Z2176⟩,⟨Z2999,Z6744,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z88,Z3353,Z7083,Z88⟩,⟨Z923,Z4422,Z923,Z923⟩,⟨(R u93 Z1497 93),(R Z5381 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),(R Z6144 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z288,Z3613,Z7509,Z288⟩,⟨(R u93 Z1077 93),(R (R Z4679 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1773,Z5542,Z1773,Z1773⟩,⟨(R u113 Z2550 113),Z6390,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z3855,(R Z7779 u44 44),(R u104 (R u80 Z399 80) 104)⟩,⟨Z1209,Z4875,Z1209,Z1209⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5721 u56 56) u120 120),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R Z2783 u120 120),(R Z6576 u44 44),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z618,Z4186,Z618,Z618⟩,⟨Z1374,(R (R Z5231 u56 56) u120 120),Z1374,Z1374⟩,⟨(R Z2212 u44 44),Z5978,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3048 u124 124),Z6795,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3433,(R Z7130 u44 44),(R u65 Z126 65)⟩,⟨(R Z959 u20 20),Z4495,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1556 29),Z5426,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z6188,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z306,Z3652,(R Z7581 u44 44),Z306⟩,⟨Z1121,(R (R Z4718 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1822,Z5592,Z1822,Z1822⟩,⟨(R u49 Z2588 49),Z6440,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3922,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1244,(R Z5083 u20 20),Z1244,Z1244⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5760,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2893,(R Z6640 u44 44),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z710 80),(R Z4254 u20 20),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1400,(R (R Z5281 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2240,Z6014,Z2240,Z2240⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6829,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3258 u128 128),Z6904,(R u65 Z27 65)⟩,⟨(R u80 Z817 80),Z4316,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u60 Z1426 60),(R Z5328 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2312 45),Z6062,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z191 u76 76),Z3496,Z7254,(R Z191 u76 76)⟩,⟨Z1020,Z4556,Z1020,Z1020⟩,⟨(R Z1627 u16 16),Z5471,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2498 49),Z6248,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3737,(R Z7668 u44 44),(R u103 Z346 103)⟩,⟨Z1155,Z4799,Z1155,Z1155⟩,⟨Z1864,(R (R Z5643 u56 56) u120 120),Z1864,Z1864⟩,⟨(R (R Z2676 u120 120) u124 124),Z6494,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4036 u56 56) u120 120),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1322,(R (R Z5144 u56 56) u120 120),Z1322,Z1322⟩,⟨(R Z2158 u44 44),Z5816,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2979,Z6690,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3317,(R Z7016 u44 44),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4370,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1474 29),(R Z5363 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,Z6114,Z2329,Z2329⟩⟩,⟨⟨Z263,Z3547,Z7340,Z263⟩,⟨Z1036,Z4655,Z1036,Z1036⟩,⟨Z1735,Z5522,Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z6350,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3810,Z7735,(R u104 Z386 104)⟩,⟨Z1184,Z4844,Z1184,Z1184⟩,⟨(R u104 Z1951 104),(R (R Z5698 u56 56) u120 120),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2757 u56 56),(R Z6542 u44 44),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z563 u76 76),Z4156,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1349,(R (R Z5188 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2180,Z5915,Z2180,Z2180⟩,⟨Z3011,Z6752,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3373,Z7107,(R u1 Z92 1)⟩,⟨Z927,Z4451,Z927,Z927⟩,⟨(R u29 Z1502 29),(R Z5389 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z6154,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z292,Z3617,Z7517,Z292⟩,⟨Z1095,(R (R Z4693 u56 56) u120 120),Z1095,Z1095⟩,⟨(R Z1788 u39 39),(R (R Z5555 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2554 113),Z6408,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R Z7819 u44 44),(R u65 Z434 65)⟩,⟨(R (R Z1224 u20 20) u56 56),Z4897,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z5739 u56 56) u120 120),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2787,Z6584,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4194,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1381,Z5248,Z1381,Z1381⟩,⟨Z2223,Z5986,Z2223,Z2223⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6803,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3452,(R Z7152 u44 44),(R u65 Z130 65)⟩,⟨Z968,Z4512,Z968,Z968⟩,⟨(R u29 Z1566 29),Z5436,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2420 109),Z6196,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z321,Z3671,(R Z7612 u44 44),Z321⟩,⟨Z1127,Z4731,Z1127,Z1127⟩,⟨(R u104 Z1845 104),Z5601,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2602 113),Z6452,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z492,(R Z3986 u20 20),Z492,Z492⟩,⟨(R Z1253 u120 120),Z5092,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u104 Z2067 104),Z5774,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u113 Z2927 113),Z6654,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4258 u20 20),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1404,(R (R Z5299 u56 56) u120 120),Z1404,Z1404⟩,⟨Z2273,Z6022,Z2273,Z2273⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6836,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3172 64),Z6853,(R u1 Z4 1)⟩,⟨(R u80 Z755 80),(R Z4278 u20 20),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1410,(R (R Z5308 u56 56) u120 120),Z1410,Z1410⟩,⟨(R (R Z2293 u76 76) u124 124),Z6036,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩⟩,⟨⟨(R u12 Z152 12),Z3460,Z7160,(R u12 Z152 12)⟩,⟨Z979,Z4530,Z979,Z979⟩,⟨(R u93 Z1581 93),Z5445,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z6210,Z2435,Z2435⟩⟩,⟨⟨Z329,Z3708,(R Z7636 u44 44),Z329⟩,⟨Z1137,Z4770,Z1137,Z1137⟩,⟨Z1852,Z5610,Z1852,Z1852⟩,⟨(R u113 Z2613 113),(R Z6466 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4002,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1286 93),Z5108,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,(R (R Z5785 u56 56) u120 120),Z2083,Z2083⟩,⟨Z2942,Z6664,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R u60 Z3265 60) 64),Z6914,(R u65 Z32 65)⟩,⟨(R u80 (R Z825 u76 76) 80),Z4332,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨Z1444,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1444,Z1444⟩,⟨(R u109 Z2317 109),Z6078,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3505,Z7284,(R u65 Z221 65)⟩,⟨Z1025,(R (R Z4576 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5479,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z6258,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z359,Z3761,(R Z7690 u44 44),Z359⟩,⟨Z1169,Z4817,Z1169,Z1169⟩,⟨(R u109 Z1905 109),Z5652,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),(R Z6508 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z531,Z4123,Z531,Z531⟩,⟨Z1330,Z5160,Z1330,Z1330⟩,⟨Z2165,(R (R Z5848 u56 56) u120 120),Z2165,Z2165⟩,⟨Z2992,Z6720,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,Z7031,(R u65 Z66 65)⟩,⟨(R Z904 u20 20),Z4394,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1490 93),(R Z5372 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6126,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z276,Z3572,(R Z7363 u44 44),Z276⟩,⟨Z1041,Z4666,Z1041,Z1041⟩,⟨Z1755,Z5530,Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z6366,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3821,(R Z7751 u44 44),(R u104 Z392 104)⟩,⟨Z1197,Z4861,Z1197,Z1197⟩,⟨(R u104 Z1963 104),Z5707,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2770,Z6552,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z579 12),Z4171,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1358 u94 94),(R Z5199 u20 20),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2186,Z5960,Z2186,Z2186⟩,⟨Z3041,Z6760,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3392,Z7113,(R u1 Z103 1)⟩,⟨Z933,Z4466,Z933,Z933⟩,⟨(R u29 Z1507 29),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,Z6170,Z2382,Z2382⟩⟩,⟨⟨Z297,Z3639,(R Z7548 u44 44),Z297⟩,⟨Z1108,Z4703,Z1108,Z1108⟩,⟨Z1799,(R (R Z5577 u56 56) u120 120),Z1799,Z1799⟩,⟨Z2575,(R Z6422 u44 44),Z2575,Z2575⟩⟩,⟨⟨Z455,Z3875,(R Z7828 u44 44),Z455⟩,⟨Z1230,Z5061,Z1230,Z1230⟩,⟨(R u103 Z2016 103),(R (R Z5748 u56 56) u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2828,Z6594,Z2828,Z2828⟩⟩,⟨⟨Z689,Z4235,Z689,Z689⟩,⟨Z1388,Z5263,Z1388,Z1388⟩,⟨Z2231,Z5996,Z2231,Z2231⟩,⟨(R u60 Z3061 60),Z6815,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3207 u94 94) u128 128),(R Z6866 u44 44),(R u65 Z20 65)⟩,⟨Z776,(R (R (R Z4298 u20 20) u56 56) u120 120),Z776,Z776⟩,⟨Z1414,(R Z5314 u20 20),Z1414,Z1414⟩,⟨(R u45 Z2299 45),Z6050,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z177,Z3465,(R Z7181 u44 44),Z177⟩,⟨Z985,Z4536,Z985,Z985⟩,⟨(R u93 Z1591 93),Z5459,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6222,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩⟩,⟨⟨(R u103 Z336 103),Z3716,Z7643,(R u103 Z336 103)⟩,⟨(R Z1145 u94 94),(R (R Z4780 u56 56) u120 120),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u104 Z1857 104),Z5616,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2617 113),Z6474,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z510,Z4015,Z510,Z510⟩,⟨(R u93 Z1299 93),Z5120,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2115 109),Z5800,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2958 60),Z6676,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 (R u60 Z3271 60) 64),Z6971,(R u1 Z37 1)⟩,⟨(R u80 (R Z829 u76 76) 80),Z4342,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5347 u20 20),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2321 109),Z6086,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z244,Z3531,Z7320,Z244⟩,⟨Z1029,Z4595,Z1029,Z1029⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5499 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z6270,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3773,(R Z7712 u44 44),(R (R Z377 u16 16) u40 40)⟩,⟨Z1173,Z4824,Z1173,Z1173⟩,⟨Z1924,Z5673,Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z6516,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z556,Z4136,Z556,Z556⟩,⟨Z1336,Z5173,Z1336,Z1336⟩,⟨Z2173,(R (R Z5858 u56 56) u120 120),Z2173,Z2173⟩,⟨(R Z2996 u124 124),Z6734,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3341,Z7056,(R u65 Z70 65)⟩,⟨Z920,(R (R Z4407 u56 56) u120 120),Z920,Z920⟩,⟨(R u93 Z1494 93),(R Z5377 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z6134,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z283,Z3591,Z7390,Z283⟩,⟨(R u29 Z1057 29),Z4671,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1762,(R (R Z5538 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u49 Z2531 49),Z6382,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u80 Z396 80),Z3830,(R Z7776 u44 44),(R u80 Z396 80)⟩,⟨Z1201,Z4866,Z1201,Z1201⟩,⟨Z1969,Z5716,Z1969,Z1969⟩,⟨Z2780,Z6560,Z2780,Z2780⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R (R Z4176 u56 56) u120 120),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨Z1368,Z5213,Z1368,Z1368⟩,⟨Z2209,Z5968,Z2209,Z2209⟩,⟨Z3045,(R Z6772 u44 44),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3401,Z7122,(R u65 Z117 65)⟩,⟨Z954,Z4486,Z954,Z954⟩,⟨Z1553,Z5418,Z1553,Z1553⟩,⟨(R u45 Z2394 45),Z6184,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z302,Z3645,(R Z7571 u44 44),Z302⟩,⟨Z1117,(R (R Z4714 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1815,(R (R Z5583 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2579 49),Z6430,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z466,Z3881,Z7846,Z466⟩,⟨Z1238,(R Z5073 u20 20),Z1238,Z1238⟩,⟨(R u103 Z2029 103),Z5755,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2832 103),(R Z6634 u44 44),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z695 u16 16),Z4246,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1394,Z5270,Z1394,Z1394⟩,⟨Z2237,Z6008,Z2237,Z2237⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z6822 u44 44),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3216 64),Z6878,(R u65 Z24 65)⟩,⟨(R u80 Z811 80),Z4313,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u60 Z1420 60),(R Z5322 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2306 45),Z6056,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z188 u76 76),Z3491,Z7235,(R Z188 u76 76)⟩,⟨Z1017,Z4546,Z1017,Z1017⟩,⟨(R u93 Z1595 93),Z5467,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2495 49),Z6242,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z343,Z3724,Z7654,Z343⟩,⟨Z1149,(R Z4793 u20 20),Z1149,Z1149⟩,⟨(R u104 Z1861 104),(R (R Z5634 u56 56) u120 120),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2664,Z6484,Z2664,Z2664⟩⟩,⟨⟨(R u12 Z515 12),Z4031,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1315,(R (R Z5134 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2136,Z5810,Z2136,Z2136⟩,⟨Z2965,Z6682,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3280 64),Z6987,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4356 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1470 29),(R Z5354 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z6102,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z257,Z3542,Z7330,Z257⟩,⟨Z1033,Z4615,Z1033,Z1033⟩,⟨Z1712,Z5512,Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z6280,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z382,Z3795,Z7724,Z382⟩,⟨Z1179,Z4833,Z1179,Z1179⟩,⟨(R Z1947 u40 40),Z5692,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2734,Z6528,Z2734,Z2734⟩⟩,⟨⟨(R Z560 u76 76),Z4146,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1343,Z5182,Z1343,Z1343⟩,⟨Z2177,Z5868,Z2177,Z2177⟩,⟨(R u60 Z3005 60),Z6745,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3357,Z7089,(R u1 Z89 1)⟩,⟨Z924,Z4426,Z924,Z924⟩,⟨(R u93 Z1498 93),(R Z5383 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),Z6146,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z289,Z3614,Z7512,Z289⟩,⟨(R u93 Z1082 93),Z4687,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1774,Z5546,Z1774,Z1774⟩,⟨(R u113 Z2551 113),Z6394,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3856,(R Z7780 u44 44),(R u1 Z408 1)⟩,⟨Z1215,(R (R Z4885 u56 56) u120 120),Z1215,Z1215⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z5734 u56 56) u120 120),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z2784 u120 120),Z6578,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4187,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1375,Z5237,Z1375,Z1375⟩,⟨Z2217,Z5980,Z2217,Z2217⟩,⟨(R Z3049 u124 124),Z6797,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3434,Z7134,(R u65 Z127 65)⟩,⟨(R Z960 u20 20),(R (R Z4498 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1557 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6190,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z308,Z3656,Z7583,Z308⟩,⟨Z1122,(R (R Z4719 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1828,Z5593,Z1828,Z1828⟩,⟨(R u49 Z2589 49),Z6442,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z476,Z3978,Z476,Z476⟩,⟨(R Z1250 u120 120),(R (R (R Z5084 u20 20) u56 56) u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z5770 u56 56) u120 120),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u49 Z2895 49),(R Z6642 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4255 u20 20),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1401,Z5284,Z1401,Z1401⟩,⟨Z2241,Z6016,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6830,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3259 u128 128),Z6905,(R u65 Z28 65)⟩,⟨(R u80 Z818 80),Z4318,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5330 u20 20),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2313 109),Z6066,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z192 u76 76),Z3498,(R Z7258 u44 44),(R Z192 u76 76)⟩,⟨Z1021,Z4568,Z1021,Z1021⟩,⟨(R u80 Z1638 80),Z5472,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2505 49),Z6251,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z347,Z3738,(R Z7669 u44 44),Z347⟩,⟨Z1158,Z4801,Z1158,Z1158⟩,⟨Z1868,Z5645,Z1868,Z1868⟩,⟨(R Z2677 u120 120),Z6496,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u12 Z519 12),Z4042,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1323,Z5148,Z1323,Z1323⟩,⟨(R Z2159 u44 44),(R (R Z5839 u56 56) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2982,Z6692,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3318,(R Z7017 u44 44),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4374,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1476 29),(R Z5366 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2330 45),Z6118,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z267,Z3563,Z7341,Z267⟩,⟨Z1037,Z4656,Z1037,Z1037⟩,⟨Z1736,Z5523,Z1736,Z1736⟩,⟨Z2522,Z6354,Z2522,Z2522⟩⟩,⟨⟨(R u80 Z387 80),Z3811,Z7738,(R u80 Z387 80)⟩,⟨Z1190,(R (R Z4845 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u104 Z1953 104),Z5700,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2758 u56 56),(R Z6544 u44 44),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z564,Z4162,Z564,Z564⟩,⟨Z1353,(R (R Z5189 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2182,Z5939,Z2182,Z2182⟩,⟨Z3018,Z6753,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3375,Z7108,(R u1 Z99 1)⟩,⟨Z929,Z4452,Z929,Z929⟩,⟨(R u29 Z1503 29),(R Z5398 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z6156,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z293,Z3620,(R Z7524 u44 44),Z293⟩,⟨Z1096,(R (R Z4694 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1789,Z5567,Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z6410,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R Z7820 u44 44),(R u65 Z440 65)⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z4899 u56 56) u120 120),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5741,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2805,Z6586,Z2805,Z2805⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4206,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1382,Z5249,Z1382,Z1382⟩,⟨Z2224,Z5988,Z2224,Z2224⟩,⟨(R u60 Z3054 60),Z6807,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨Z139,Z3454,(R Z7153 u44 44),Z139⟩,⟨Z969,Z4518,Z969,Z969⟩,⟨(R u29 Z1567 29),Z5438,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),Z6198,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z322 u39 39),Z3672,(R Z7614 u44 44),(R Z322 u39 39)⟩,⟨Z1128,Z4754,Z1128,Z1128⟩,⟨Z1846,Z5603,Z1846,Z1846⟩,⟨(R u113 Z2603 113),Z6454,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z502,Z3990,Z502,Z502⟩,⟨Z1254,Z5093,Z1254,Z1254⟩,⟨(R u104 Z2069 104),(R (R Z5775 u56 56) u120 120),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u113 Z2928 113),Z6656,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4260 u20 20),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1406,Z5302,Z1406,Z1406⟩,⟨Z2279,Z6024,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6841 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3183,(R Z6863 u44 44),(R u1 Z8 1)⟩,⟨(R u80 Z756 80),(R Z4285 u20 20),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1411,(R (R Z5309 u56 56) u120 120),Z1411,Z1411⟩,⟨(R (R Z2294 u76 76) u124 124),Z6038,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩⟩,⟨⟨(R u12 Z159 12),Z3462,Z7165,(R u12 Z159 12)⟩,⟨Z980,Z4531,Z980,Z980⟩,⟨(R u93 Z1582 93),Z5449,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6212,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨(R u103 Z330 103),Z3710,Z7638,(R u103 Z330 103)⟩,⟨Z1140,Z4772,Z1140,Z1140⟩,⟨Z1853,Z5612,Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R Z6468 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4003,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1287 93),Z5110,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),Z5788,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,Z6666,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3267 64),(R Z6925 u44 44),(R u65 Z34 65)⟩,⟨(R u80 (R Z826 u76 76) 80),Z4333,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1450,(R Z5339 u20 20),Z1450,Z1450⟩,⟨(R u109 Z2318 109),Z6080,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3506,Z7285,(R u65 Z226 65)⟩,⟨Z1026,Z4583,Z1026,Z1026⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5480,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6260,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z365,Z3763,Z7692,Z365⟩,⟨Z1170,Z4820,Z1170,Z1170⟩,⟨(R u109 Z1906 109),Z5658,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2687 49),Z6510,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z538,(R Z4126 u20 20),Z538,Z538⟩,⟨Z1332,(R (R Z5161 u56 56) u120 120),Z1332,Z1332⟩,⟨Z2166,(R (R Z5849 u56 56) u120 120),Z2166,Z2166⟩,⟨(R Z2993 u124 124),(R Z6724 u44 44),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,Z7034,(R u65 Z67 65)⟩,⟨(R Z906 u20 20),Z4402,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1491 93),(R Z5373 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),Z6128,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z277,Z3574,(R Z7377 u44 44),Z277⟩,⟨Z1042,Z4667,Z1042,Z1042⟩,⟨Z1759,Z5531,Z1759,Z1759⟩,⟨(R u49 Z2528 49),Z6368,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u80 Z393 80),Z3823,(R Z7752 u44 44),(R u80 Z393 80)⟩,⟨Z1198,Z4862,Z1198,Z1198⟩,⟨(R u104 Z1964 104),Z5712,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2777,Z6554,Z2777,Z2777⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4172,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R Z1359 u94 94),(R (R (R Z5204 u20 20) u56 56) u120 120),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2187,Z5962,Z2187,Z2187⟩,⟨Z3042,Z6761,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3393,Z7115,(R u1 Z104 1)⟩,⟨Z934,Z4470,Z934,Z934⟩,⟨(R u29 Z1508 29),(R Z5411 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z6172,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z298,Z3641,(R Z7550 u44 44),Z298⟩,⟨Z1111,Z4704,Z1111,Z1111⟩,⟨(R u103 Z1808 103),Z5579,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2576 49),(R Z6424 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z459,Z3877,(R Z7830 u44 44),Z459⟩,⟨Z1232,Z5064,Z1232,Z1232⟩,⟨(R u103 Z2019 103),(R (R Z5749 u56 56) u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2829 103),Z6596,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4238 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1391,(R (R Z5264 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2232,(R Z6002 u44 44),Z2232,Z2232⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6818,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3208 u94 94) u128 128),(R Z6867 u44 44),(R u65 Z21 65)⟩,⟨(R u80 Z805 80),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u12 Z1416 12),(R Z5317 u20 20),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2302 45),Z6052,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z179,Z3467,Z7203,Z179⟩,⟨Z986,(R (R Z4538 u56 56) u120 120),Z986,Z986⟩,⟨(R u93 Z1592 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z6224,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩⟩,⟨⟨Z340,Z3718,(R Z7645 u44 44),Z340⟩,⟨(R Z1146 u94 94),(R Z4784 u20 20),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1858,Z5618,Z1858,Z1858⟩,⟨Z2626,Z6476,Z2626,Z2626⟩⟩,⟨⟨(R Z511 u76 76),Z4016,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1304,(R (R Z5123 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z5801,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2959 60),Z6678,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3274 64),(R Z6975 u44 44),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4346,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R (R Z5348 u20 20) u56 56) u120 120),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2322 109),Z6088,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z247,Z3533,Z7321,Z247⟩,⟨Z1030,Z4603,Z1030,Z1030⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5502,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z6272,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3774,(R Z7713 u44 44),(R (R Z378 u16 16) u40 40)⟩,⟨Z1174,Z4825,Z1174,Z1174⟩,⟨Z1931,Z5675,Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z6518,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z557,Z4138,Z557,Z557⟩,⟨Z1337,(R (R Z5174 u56 56) u120 120),Z1337,Z1337⟩,⟨Z2174,(R (R Z5859 u56 56) u120 120),Z2174,Z2174⟩,⟨Z2997,Z6739,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3351,Z7057,(R u65 Z71 65)⟩,⟨Z921,(R (R Z4408 u56 56) u120 120),Z921,Z921⟩,⟨(R u93 Z1495 93),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),Z6136,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z285,Z3593,(R Z7494 u44 44),Z285⟩,⟨(R u93 Z1070 93),Z4675,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1763,Z5540,Z1763,Z1763⟩,⟨(R u49 Z2532 49),Z6384,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3847,(R Z7777 u44 44),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1203,Z4867,Z1203,Z1203⟩,⟨Z1975,Z5718,Z1975,Z1975⟩,⟨(R Z2781 u120 120),Z6564,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4182,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1369,(R (R Z5218 u56 56) u120 120),Z1369,Z1369⟩,⟨(R Z2210 u44 44),Z5974,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3046 u124 124),Z6777,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3422,Z7123,(R u65 Z118 65)⟩,⟨(R Z957 u20 20),Z4492,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1554 29),Z5419,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6186,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z303,Z3649,Z7575,Z303⟩,⟨Z1118,(R (R Z4715 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨(R u49 Z2586 49),Z6434,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3885,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1239,(R Z5074 u20 20),Z1239,Z1239⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5757 u56 56) u120 120),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u103 Z2833 103),(R Z6636 u44 44),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z696,Z4247,Z696,Z696⟩,⟨Z1395,(R (R Z5273 u56 56) u120 120),Z1395,Z1395⟩,⟨Z2238,Z6010,Z2238,Z2238⟩,⟨(R u60 (R Z3076 u44 44) 60),Z6823,(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3237,(R Z6894 u44 44),(R u65 Z25 65)⟩,⟨(R u80 Z812 80),Z4314,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2307 45),Z6058,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z189 u76 76),Z3493,(R Z7241 u44 44),(R Z189 u76 76)⟩,⟨Z1018,Z4547,Z1018,Z1018⟩,⟨Z1606,Z5468,Z1606,Z1606⟩,⟨(R u49 Z2496 49),Z6244,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3733,Z7657,(R u103 Z344 103)⟩,⟨Z1151,(R Z4794 u20 20),Z1151,Z1151⟩,⟨(R u104 Z1862 104),Z5636,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2670,Z6486,Z2670,Z2670⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4034 u56 56) u120 120),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1316,Z5137,Z1316,Z1316⟩,⟨Z2156,(R (R Z5812 u56 56) u120 120),Z2156,Z2156⟩,⟨Z2971,Z6683,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 (R u60 Z3283 60) 64),(R Z6994 u44 44),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4362,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1472 29),(R Z5358 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2326 109),Z6106,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z261,Z3545,Z7332,Z261⟩,⟨Z1034,Z4616,Z1034,Z1034⟩,⟨Z1723,(R (R Z5517 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2518 113),Z6284,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3799,Z7725,(R u104 Z383 104)⟩,⟨Z1180,(R (R Z4834 u56 56) u120 120),Z1180,Z1180⟩,⟨(R Z1948 u40 40),Z5693,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2754,Z6534,Z2754,Z2754⟩⟩,⟨⟨(R Z561 u76 76),Z4147,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1347,(R (R Z5183 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2178,(R (R Z5871 u56 56) u120 120),Z2178,Z2178⟩,⟨(R u60 Z3006 60),Z6750,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3359,Z7095,(R u1 Z90 1)⟩,⟨Z925,Z4442,Z925,Z925⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R (R Z5386 u20 20) u56 56) u120 120),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2359 109),Z6148,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z290,Z3615,Z7513,Z290⟩,⟨(R u93 Z1083 93),Z4690,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1786 u39 39),(R (R Z5547 u56 56) u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2552 113),Z6402,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3858,Z7789,(R u1 Z421 1)⟩,⟨(R Z1222 u20 20),(R (R Z4890 u56 56) u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5736,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2785,Z6580,Z2785,Z2785⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4188,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1377,Z5241,Z1377,Z1377⟩,⟨Z2218,Z5982,Z2218,Z2218⟩,⟨(R Z3050 u124 124),(R Z6799 u44 44),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3437,(R Z7138 u44 44),(R u65 Z128 65)⟩,⟨Z962,Z4506,Z962,Z962⟩,⟨(R u29 Z1564 29),Z5433,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),Z6192,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z314,Z3660,(R Z7590 u44 44),Z314⟩,⟨Z1124,(R (R Z4720 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1834,(R (R Z5594 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u49 Z2590 49),Z6444,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z478,Z3979,Z478,Z478⟩,⟨(R Z1251 u120 120),Z5088,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5772,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u49 Z2908 49),(R Z6644 u44 44),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4256 u20 20),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1402,(R (R Z5294 u56 56) u120 120),Z1402,Z1402⟩,⟨Z2269,Z6018,Z2269,Z2269⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6832 u44 44),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3260 u128 128),Z6906,(R u65 Z29 65)⟩,⟨(R u80 Z819 80),Z4319,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5331 u20 20),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2314 109),Z6068,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z193 u76 76),Z3500,(R Z7272 u44 44),(R Z193 u76 76)⟩,⟨Z1022,Z4571,Z1022,Z1022⟩,⟨(R u80 Z1640 80),Z5474,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2506 113),Z6252,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z353,Z3756,(R Z7670 u44 44),Z353⟩,⟨Z1160,Z4803,Z1160,Z1160⟩,⟨Z1871,Z5646,Z1871,Z1871⟩,⟨(R Z2678 u124 124),Z6498,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4043,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1327,Z5150,Z1327,Z1327⟩,⟨(R Z2160 u44 44),(R (R Z5843 u56 56) u120 120),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2989,Z6694,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3319,(R Z7019 u44 44),(R u65 Z63 65)⟩,⟨Z883,Z4378,Z883,Z883⟩,⟨(R u29 Z1477 29),(R Z5368 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z6120,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z268,Z3564,(R Z7346 u44 44),Z268⟩,⟨Z1038,(R (R Z4658 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1737,Z5526,Z1737,Z1737⟩,⟨(R u49 Z2523 49),Z6356,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3813,(R Z7748 u44 44),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1193,Z4849,Z1193,Z1193⟩,⟨(R u104 Z1954 104),Z5701,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2760 u56 56),Z6546,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u12 Z567 12),Z4163,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1354 u94 94),Z5192,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2183,Z5954,Z2183,Z2183⟩,⟨Z3025,Z6755,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3382,Z7109,(R u1 Z100 1)⟩,⟨Z930,(R (R Z4454 u56 56) u120 120),Z930,Z930⟩,⟨(R u29 Z1504 29),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),Z6158,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z294,Z3632,(R Z7532 u44 44),Z294⟩,⟨Z1101,(R (R Z4695 u56 56) u120 120),Z1101,Z1101⟩,⟨(R Z1791 u39 39),(R (R Z5568 u56 56) u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2556 113),Z6412,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3866,(R Z7821 u44 44),(R u65 Z441 65)⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z4900 u56 56) u120 120),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z5743 u56 56) u120 120),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6588,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4210,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1383,Z5253,Z1383,Z1383⟩,⟨Z2225,Z5990,Z2225,Z2225⟩,⟨(R u60 Z3056 60),Z6809,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z141,Z3455,(R Z7154 u44 44),Z141⟩,⟨Z970,Z4519,Z970,Z970⟩,⟨(R u29 Z1568 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6200,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3675,(R Z7616 u44 44),(R Z323 u39 39)⟩,⟨Z1131,Z4758,Z1131,Z1131⟩,⟨(R u104 Z1849 104),(R (R Z5604 u56 56) u120 120),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2604 113),Z6456,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z503,Z3992,Z503,Z503⟩,⟨(R u29 Z1255 29),Z5097,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z2071 104),Z5777,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u113 Z2933 113),Z6658,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4273 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1407,(R (R Z5303 u56 56) u120 120),Z1407,Z1407⟩,⟨(R Z2290 u76 76),Z6030,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6849 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3201,(R Z6864 u44 44),(R u1 Z18 1)⟩,⟨(R u80 Z757 80),(R Z4294 u20 20),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1412,Z5312,Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z6046,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3463,Z7167,(R Z164 u20 20)⟩,⟨Z983,Z4534,Z983,Z983⟩,⟨(R u93 Z1583 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6214,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩⟩,⟨⟨Z334,Z3713,Z7640,Z334⟩,⟨(R Z1142 u94 94),Z4774,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u104 Z1855 104),(R (R Z5613 u56 56) u120 120),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2615 113),Z6470,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z508 u76 76),Z4006,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1292 93),(R (R Z5111 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2090 45),Z5797,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z2949 60),Z6668,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3268 64),(R Z6952 u44 44),Z35⟩,⟨(R u80 Z827 80),Z4334,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5341 u20 20),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2319 109),Z6082,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3527,Z7309,(R u65 Z227 65)⟩,⟨Z1027,Z4588,Z1027,Z1027⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5490 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6266 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3765,(R Z7698 u44 44),(R Z374 u16 16)⟩,⟨Z1171,Z4821,Z1171,Z1171⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5659 u56 56) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2708 113),Z6512,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z551,Z4130,Z551,Z551⟩,⟨Z1333,Z5163,Z1333,Z1333⟩,⟨Z2170,(R (R Z5853 u56 56) u120 120),Z2170,Z2170⟩,⟨(R Z2994 u124 124),Z6726,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3333,Z7042,(R u65 Z68 65)⟩,⟨(R Z907 u20 20),Z4403,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1492 93),(R Z5375 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z6130,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z281,Z3575,(R Z7378 u44 44),Z281⟩,⟨(R u29 Z1044 29),Z4668,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1760,Z5533,Z1760,Z1760⟩,⟨(R u49 Z2529 49),(R Z6374 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3824,Z7757,(R u104 (R u80 Z394 80) 104)⟩,⟨Z1199,Z4863,Z1199,Z1199⟩,⟨(R u104 Z1965 104),(R (R Z5713 u56 56) u120 120),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2778,Z6556,Z2778,Z2778⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4174 u56 56) u120 120),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1360,Z5210,Z1360,Z1360⟩,⟨Z2188,Z5964,Z2188,Z2188⟩,⟨Z3043,Z6766,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3395,Z7116,(R u65 Z115 65)⟩,⟨Z936,Z4471,Z936,Z936⟩,⟨(R u29 Z1509 29),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2385 45),Z6178,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z299,Z3642,Z7559,Z299⟩,⟨Z1114,Z4706,Z1114,Z1114⟩,⟨(R u103 Z1809 103),Z5580,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2577 49),Z6426,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3878,Z7835,(R u12 Z460 12)⟩,⟨Z1233,Z5067,Z1233,Z1233⟩,⟨(R u103 Z2021 103),Z5752,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),(R Z6630 u44 44),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4239 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1392,Z5266,Z1392,Z1392⟩,⟨Z2235,(R Z6004 u44 44),Z2235,Z2235⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6819,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3209 u94 94),Z6875,(R u65 Z22 65)⟩,⟨(R u80 Z806 80),(R Z4306 u20 20),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u60 Z1417 60),(R Z5318 u20 20),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2303 45),Z6054,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z183,Z3488,Z7212,Z183⟩,⟨Z988,(R (R Z4539 u56 56) u120 120),Z988,Z988⟩,⟨(R u93 Z1593 93),Z5464,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),Z6228,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3719,Z7646,(R u103 Z341 103)⟩,⟨(R Z1147 u94 94),(R Z4785 u20 20),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1859,(R (R Z5621 u56 56) u120 120),Z1859,Z1859⟩,⟨Z2628,Z6478,Z2628,Z2628⟩⟩,⟨⟨Z512,Z4026,Z512,Z512⟩,⟨Z1307,Z5125,Z1307,Z1307⟩,⟨(R u109 Z2122 109),(R (R Z5803 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2961 60),Z6680,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 (R u60 Z3276 60) 64),Z6979,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4350,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1468 29),(R Z5352 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),Z6090,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z249,Z3536,Z7323,Z249⟩,⟨Z1031,(R (R Z4607 u56 56) u120 120),Z1031,Z1031⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5504 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6274,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3793,(R Z7715 u44 44),(R (R Z379 u16 16) u40 40)⟩,⟨Z1175,Z4828,Z1175,Z1175⟩,⟨Z1943,(R (R Z5676 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6520,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z558,Z4142,Z558,Z558⟩,⟨Z1341,Z5176,Z1341,Z1341⟩,⟨Z2175,(R (R Z5864 u56 56) u120 120),Z2175,Z2175⟩,⟨(R Z2998 u124 124),(R Z6741 u44 44),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3352,(R Z7061 u44 44),Z87⟩,⟨Z922,Z4418,Z922,Z922⟩,⟨(R u93 Z1496 93),(R Z5380 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),(R Z6142 u44 44),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z287,Z3595,(R Z7505 u44 44),Z287⟩,⟨(R u93 Z1076 93),(R (R Z4678 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,Z5541,Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z6386,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u104 Z398 104),Z3854,(R Z7778 u44 44),(R u104 Z398 104)⟩,⟨Z1204,(R (R Z4872 u56 56) u120 120),Z1204,Z1204⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5720,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R Z2782 u120 120),(R Z6574 u44 44),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4183,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1370,Z5224,Z1370,Z1370⟩,⟨(R Z2211 u44 44),Z5976,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3047 u124 124),Z6793,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3432,Z7125,(R u65 Z125 65)⟩,⟨(R Z958 u20 20),Z4494,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1555 29),Z5422,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z6187,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z305,Z3651,Z7576,Z305⟩,⟨Z1119,(R (R Z4716 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1821,Z5587,Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z6436,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3889,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1241,(R Z5081 u20 20),Z1241,Z1241⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5759,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R Z2835 u120 120),(R Z6638 u44 44),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u80 Z708 80),Z4250,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1396,Z5275,Z1396,Z1396⟩,⟨Z2239,Z6012,Z2239,Z2239⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6826,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3254,Z6903,(R u65 Z26 65)⟩,⟨(R u80 Z813 80),Z4315,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u12 Z1425 12),(R Z5326 u20 20),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2308 45),Z6060,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z190,Z3495,(R Z7250 u44 44),Z190⟩,⟨Z1019,Z4550,Z1019,Z1019⟩,⟨(R u64 Z1624 64),(R (R Z5469 u56 56) u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2497 49),Z6246,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3735,(R Z7667 u44 44),(R u103 Z345 103)⟩,⟨Z1154,(R (R (R Z4795 u20 20) u56 56) u120 120),Z1154,Z1154⟩,⟨(R u104 Z1863 104),(R (R Z5639 u56 56) u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6488,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4035 u56 56) u120 120),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1321,Z5143,Z1321,Z1321⟩,⟨(R Z2157 u44 44),(R (R Z5813 u56 56) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2978,Z6684,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 (R Z3288 u56 56) 64),(R Z7002 u44 44),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4366,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1473 29),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),Z6108,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z262,Z3546,(R Z7336 u44 44),Z262⟩,⟨Z1035,Z4654,Z1035,Z1035⟩,⟨Z1725,Z5521,Z1725,Z1725⟩,⟨(R u113 Z2519 113),Z6288,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3800,(R Z7734 u44 44),(R u80 Z384 80)⟩,⟨Z1181,Z4839,Z1181,Z1181⟩,⟨(R Z1950 u40 40),(R (R Z5694 u56 56) u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2756 u56 56),Z6536,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z562 u76 76),Z4155,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1348,Z5186,Z1348,Z1348⟩,⟨Z2179,Z5875,Z2179,Z2179⟩,⟨(R u60 Z3009 60),Z6751,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3372,(R Z7100 u44 44),(R u1 Z91 1)⟩,⟨Z926,Z4450,Z926,Z926⟩,⟨(R u29 Z1501 29),(R Z5388 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),Z6150,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z291,Z3616,(R Z7515 u44 44),Z291⟩,⟨Z1091,Z4691,Z1091,Z1091⟩,⟨(R Z1787 u39 39),Z5554,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2553 113),Z6404,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z429,Z3859,(R Z7818 u44 44),Z429⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z4894 u56 56) u120 120),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5738,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R Z2786 u120 120),Z6582,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4190 u20 20),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1380,(R (R Z5243 u56 56) u120 120),Z1380,Z1380⟩,⟨Z2220,Z5984,Z2220,Z2220⟩,⟨Z3051,Z6802,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3451,Z7142,(R u65 Z129 65)⟩,⟨Z967,Z4510,Z967,Z967⟩,⟨(R u29 Z1565 29),Z5434,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6194,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z317,Z3661,(R Z7598 u44 44),Z317⟩,⟨Z1125,Z4730,Z1125,Z1125⟩,⟨(R (R Z1840 u40 40) u44 44),Z5597,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2591 49),Z6450,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z491,Z3982,Z491,Z491⟩,⟨(R Z1252 u120 120),Z5089,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5773,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u113 Z2921 113),(R Z6648 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z724,(R Z4257 u20 20),Z724,Z724⟩,⟨Z1403,Z5298,Z1403,Z1403⟩,⟨Z2270,Z6020,Z2270,Z2270⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6834,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3261 u128 128),Z6908,(R u65 Z30 65)⟩,⟨(R u80 Z823 80),Z4322,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1440,(R Z5334 u20 20),Z1440,Z1440⟩,⟨(R u109 Z2315 109),(R Z6074 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z194,Z3501,(R Z7275 u44 44),Z194⟩,⟨Z1023,(R (R Z4574 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u80 Z1649 80),Z5476,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2507 113),Z6254,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z354,Z3758,(R Z7671 u44 44),Z354⟩,⟨Z1165,(R (R Z4809 u56 56) u120 120),Z1165,Z1165⟩,⟨(R Z1894 u39 39),(R (R Z5648 u56 56) u120 120),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6500,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z524,Z4046,Z524,Z524⟩,⟨Z1328,(R (R Z5153 u56 56) u120 120),Z1328,Z1328⟩,⟨(R Z2162 u44 44),Z5845,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2990,Z6696,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3320,(R Z7020 u44 44),(R u65 Z64 65)⟩,⟨Z900,Z4379,Z900,Z900⟩,⟨(R u29 Z1483 29),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2332 45),Z6122,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z269,Z3566,Z7351,Z269⟩,⟨Z1039,(R (R Z4659 u56 56) u120 120),Z1039,Z1039⟩,⟨Z1753,Z5527,Z1753,Z1753⟩,⟨(R u49 Z2524 49),Z6358,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u104 Z389 104),Z3816,(R Z7749 u44 44),(R u104 Z389 104)⟩,⟨Z1195,(R (R Z4855 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u104 Z1961 104),(R (R Z5703 u56 56) u120 120),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2768,Z6548,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z568 12),Z4164,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R Z1355 u94 94),(R Z5193 u20 20),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2184,Z5956,Z2184,Z2184⟩,⟨Z3037,(R Z6757 u44 44),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3384,(R Z7111 u44 44),(R u1 Z101 1)⟩,⟨Z931,(R (R Z4455 u56 56) u120 120),Z931,Z931⟩,⟨(R u29 Z1505 29),(R Z5403 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z6160,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z295,Z3633,Z7536,Z295⟩,⟨Z1106,(R (R Z4696 u56 56) u120 120),Z1106,Z1106⟩,⟨(R u103 Z1796 103),Z5572,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2557 113),Z6414,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R Z7824 u44 44),(R u65 Z446 65)⟩,⟨Z1228,Z5058,Z1228,Z1228⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5745,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z2813 u39 39),Z6590,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4213,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1384,(R (R Z5254 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2229,Z5992,Z2229,Z2229⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6811 u44 44),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3456,(R Z7155 u44 44),(R u12 Z146 12)⟩,⟨Z971,Z4526,Z971,Z971⟩,⟨(R u29 Z1569 29),Z5441,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6206 u44 44),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z324 u39 39),Z3679,Z7625,(R Z324 u39 39)⟩,⟨Z1133,(R (R Z4764 u56 56) u120 120),Z1133,Z1133⟩,⟨(R u104 Z1850 104),Z5606,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2605 113),Z6458,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z504,Z3994,Z504,Z504⟩,⟨(R u29 Z1260 29),(R (R Z5098 u56 56) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u104 Z2074 104),Z5781,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2934 113),Z6660,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4274 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1408,Z5305,Z1408,Z1408⟩,⟨(R (R Z2291 u76 76) u124 124),Z6034,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3158,Z6851,Z3158,Z3158⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38765 ok38765)
