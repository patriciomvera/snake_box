import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s36681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 135253218738246) (lf 57349)) (node (lf 8191210140077751713934) (lf 86871619387416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564843) (lf 105565330604086) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 1130522267014070342) (lf 1827031) (lf 1827031))) (node (node (lf 204809) (lf 3293509) (lf 8781532975879558823974) (lf 204809)) (node (lf 90068884478223274941366282) (lf 6715398554930970476572) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630403) (lf 1130484879457419272) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 7231871349203642138632) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161436819) (lf 3277173) (lf 14161436819) (lf 14161436819)) (node (lf 62125695688749) (lf 9371756724247253647390) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040648847) (lf 1130485979774369812) (lf 16040648847) (lf 16040648847)) (node (lf 17114718383) (lf 91268994875406) (lf 17114718383) (lf 17114718383))) (node (node (lf 7895918115861830975622) (lf 11677491246) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424767508503) (lf 6715425586424339398702) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191327264458147414166) (lf 792723704772952100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 114359276273686) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1597575) (lf 3424537) (lf 135256305746036) (lf 1597575)) (node (lf 125906229502117) (lf 810731500642664472) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094009373) (lf 131953610063926) (lf 4094009373) (lf 4094009373)) (node (lf 123709890961617) (lf 1130537662458789992) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1155085) (lf 3424597) (lf 8560118009296671146032) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 7822239228152575868956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15503909063) (lf 1130512367248523272) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266164902) (lf 7231952413996934955016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516071190675) (lf 3473791) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583834161) (lf 1144001175227007006) (lf 7583834161) (lf 7583834161)) (node (lf 14430150867) (lf 1130537656821645332) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074449) (lf 7969822180245194080270) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330428896601853558792) (lf 12885450816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135802102669463) (lf 105564793733166) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691760790363645214744) (lf 828753599156125734) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2023641) (lf 7969930271034297679894) (lf 2023641) (lf 2023641)))) (node (node (node (lf 9463472261) (lf 3375401) (lf 8560118002699601379364) (lf 9463472261)) (node (lf 1035923583015338118) (lf 105563317338136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4228243487) (lf 9371954901322555981888) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 6493893499862860808200) (lf 1892547) (lf 1892547))) (node (node (lf 2080497675) (lf 3375457) (lf 9002893914660080746552) (lf 2080497675)) (node (lf 8707709976289488437388) (lf 8265096193911231774748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120437257) (lf 10403020812) (lf 44535120437257) (lf 44535120437257)) (node (lf 1126030764565946538) (lf 7969930263337716285448) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 7822122132367603810436) (lf 819740898585133084) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16308936883) (lf 8264925065921484406828) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 1130537656955863062) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 6125057704176870785044) (lf 7986913395) (lf 7986913395))) (node (node (lf 7969822186296669536392) (lf 1080981571400237142) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825655833) (lf 131953073193006) (lf 3825655833) (lf 3825655833)) (node (lf 1007711) (lf 1130511270421233712) (lf 1007711) (lf 1007711)) (node (lf 1040507) (lf 114360350015526) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4764852231) (lf 3473719) (lf 7674638259462424887334) (lf 4764852231)) (node (lf 3825508361) (lf 6420178592157042720796) (lf 3825508361) (lf 3825508361)) (node (lf 11806208975238779568176) (lf 117661971955796) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 107598678076773038304034852) (lf 91268592222216) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 3288457225) (lf 3178861) (lf 7969885260326791331908) (lf 3288457225)) (node (lf 131403519221927) (lf 7822194193255813709854) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832771213) (lf 1107970729880502284) (lf 14832771213) (lf 14832771213)) (node (lf 69826572574767) (lf 101164465455116) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 100615582834835) (lf 13087522846) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322573477) (lf 8265006130714777223212) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 13959913552) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 9076590799171296296980) (lf 16443547829) (lf 16443547829))) (node (node (lf 846763051944411276) (lf 17047249022) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516157) (lf 1080962874132201524) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 1130534360702631992) (lf 6241820701) (lf 6241820701)) (node (lf 1843393) (lf 107764488110136) (lf 1843393) (lf 1843393))))) (node (node (node (node (lf 155659) (lf 3375377) (lf 130855843250256) (lf 155659)) (node (lf 417827) (lf 6715389545532692463640) (lf 417827) (lf 417827)) (node (lf 1466523) (lf 1008906378532159542) (lf 1466523) (lf 1466523)) (node (lf 1826975) (lf 1130534361642156102) (lf 1826975) (lf 1826975))) (node (node (lf 83572078723204) (lf 3227975) (lf 7969930279830390702118) (lf 83572078723204)) (node (lf 11745452171) (lf 8264925057125391384604) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115941660810297348) (lf 16845438984) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 8707610875103090622472) (lf 7986798631) (lf 7986798631))) (node (node (lf 46731190509587) (lf 3252619) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362477615) (lf 9371765731446508404766) (lf 4362477615) (lf 4362477615)) (node (lf 130856783577230) (lf 1130494775867523092) (lf 130856783577230) (lf 130856783577230)) (node (lf 62129856946225) (lf 118756785979406) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7896026205551422750854) (lf 12080144436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633159703) (lf 819750794525327406) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 882795697320525860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 9076536757075279380502) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1335443) (lf 3440925) (lf 7969741127546529169444) (lf 1335443)) (node (lf 1026919682631049378) (lf 9371756720948718764056) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12685058221) (lf 12885491776) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 1130537662727225452) (lf 942181) (lf 942181))) (node (node (lf 3020136461) (lf 3473751) (lf 7674728336952530599984) (lf 3020136461)) (node (lf 95119232770189) (lf 7822284264148849655836) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453701) (lf 1130522262853320712) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161893) (lf 8560117987306438590472) (lf 7584161893) (lf 7584161893))) (node (node (lf 117110136283283) (lf 702645109250031640) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607917) (lf 9371900839435329765406) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 1130494776001740822) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 7674521155976508391444) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330573028832560971784) (lf 117660831105096) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 7010591510958326464662) (lf 1080959575597318190) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272279) (lf 1130517866820010022) (lf 15101272279) (lf 15101272279)) (node (lf 16577667257) (lf 107763145932836) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 7969876235535350530084) (lf 10000375941)) (node (lf 3825524773) (lf 10201137176) (lf 3825524773) (lf 3825524773)) (node (lf 12953575599) (lf 1008922871206674504) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 6124985639985762959368) (lf 1925283) (lf 1925283))) (node (node (lf 9961448981879698046982) (lf 3490145) (lf 9076689898154307928120) (lf 9961448981879698046982)) (node (lf 61026184060967) (lf 8855401011470265925660) (lf 61026184060967) (lf 61026184060967)) (node (lf 57730333810761) (lf 792718755963994124) (lf 57730333810761) (lf 57730333810761)) (node (lf 1639370194860933164) (lf 9076770936559321677832) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7822230220957885309060) (lf 1080949679992627228) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 7084360466799689891884) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 16845668388) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 7969732111551181389844) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 237595) (lf 1144031961552699427) (lf 237595) (lf 237595)) (node (lf 4362543129) (lf 819754093060210740) (lf 4362543129) (lf 4362543129)) (node (lf 1810643) (lf 1130531061630828592) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 134151559610406) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9076590809066900946982) (lf 9597689991)) (node (lf 7046897713) (lf 7822131141761518780444) (lf 7046897713) (lf 7046897713)) (node (lf 1441187618913452080) (lf 9372026969911710318676) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638241445) (lf 108860778528776) (lf 15638241445) (lf 15638241445))) (node (node (lf 5435924489) (lf 3309933) (lf 8560262135479863541828) (lf 5435924489)) (node (lf 131403384971407) (lf 7084333437505344225310) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906414733) (lf 738675560569667598) (lf 15906414733) (lf 15906414733)) (node (lf 132507192090799) (lf 135249326424076) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118208171548823) (lf 864785697394393132) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025301) (lf 954857684640268332) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 14496522328) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 7969822183543728963604) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 6715317487938654404632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516147) (lf 116560312827956) (lf 516147) (lf 516147)) (node (lf 14832803997) (lf 1130512371275055172) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 127555697705016) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 129756868477016) (lf 1106053)) (node (lf 1466531) (lf 94568200896536) (lf 1466531) (lf 1466531)) (node (lf 2056347) (lf 116560447045686) (lf 2056347) (lf 2056347)) (node (lf 12986944728738600517712) (lf 1044953871208480856) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10201669766) (lf 3424585) (lf 8781623047872106397734) (lf 10201669766)) (node (lf 26941055131685) (lf 6715425576528734748700) (lf 26941055131685) (lf 26941055131685)) (node (lf 15369543813) (lf 1130494775062216712) (lf 15369543813) (lf 15369543813)) (node (lf 15638257863) (lf 6789194527430081380360) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004465157) (lf 3449251) (lf 29139004465157) (lf 29139004465157)) (node (lf 401453) (lf 8265006123018195828766) (lf 401453) (lf 401453)) (node (lf 6510223433) (lf 1130511268542185492) (lf 6510223433) (lf 6510223433)) (node (lf 62129722695729) (lf 7969732108252646506510) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 48929945346069) (lf 963870386754863158) (lf 48929945346069) (lf 48929945346069)) (node (lf 93696104703966975552176150) (lf 8855256906177794457646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106603545) (lf 1130531060825522212) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310421687) (lf 7969741119849947774998) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 872488965) (lf 3359007) (lf 9076545771971115532324) (lf 872488965)) (node (lf 1368103) (lf 7896026202248525037592) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 8855392024062220468288) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 5460866824533992112136) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10537246859) (lf 3277145) (lf 8560181059691454447664) (lf 10537246859)) (node (lf 130304007577765) (lf 9371810766343270563868) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852103) (lf 1071941932593037320) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175145191) (lf 9076626821371245559816) (lf 16175145191) (lf 16175145191))) (node (node (lf 99516071190661) (lf 83567716098072) (lf 99516071190661) (lf 99516071190661)) (node (lf 1080969475564880044) (lf 123155906297886) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 64327403610181) (lf 1130511268676403222) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175177937) (lf 101165002326036) (lf 16175177937) (lf 16175177937))) (node (node (lf 119307280507017) (lf 589891) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651826838) (lf 8855392014166615818286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622493337) (lf 1062940781927301158) (lf 123709622493337) (lf 123709622493337)) (node (lf 16443580633) (lf 127554355527716) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 8560262117887677497380) (lf 13221666949)) (node (lf 3288653833) (lf 9371900836136794882072) (lf 3288653833) (lf 3288653833)) (node (lf 12819292319) (lf 1008923970718318664) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 7674512142180183867400) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938911367) (lf 3195235) (lf 8781623057767711047736) (lf 96217938911367)) (node (lf 91277957943850287122169894) (lf 131951865233436) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 99135164195684672269221896) (lf 1130512367516958732) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175177957) (lf 7674485122781442850828) (lf 16175177957) (lf 16175177957))) (node (node (lf 47832447000599) (lf 878297595452440606) (lf 47832447000599) (lf 47832447000599)) (node (lf 64325255864357) (lf 98967589650476) (lf 64325255864357) (lf 64325255864357)) (node (lf 9002984002601856041108) (lf 11812167728) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1675403390463279156) (lf 6789149498030877360148) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1269907) (lf 15033172035) (lf 1269907) (lf 1269907)) (node (lf 106115288719513) (lf 100067638165556) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056415) (lf 1130537658700693552) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 108863462883376) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134610055) (lf 3473729) (lf 7969822193439333613606) (lf 10134610055)) (node (lf 10920940896786848202788) (lf 6420241642551826022428) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 12953559217) (lf 139652339056726) (lf 12953559217) (lf 12953559217)) (node (lf 16443547845) (lf 135249057988616) (lf 16443547845) (lf 16443547845))) (node (node (lf 1225023082331226124) (lf 3260783) (lf 8560262136579375169606) (lf 1225023082331226124)) (node (lf 8781505959783715651750) (lf 8855220868584682405918) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 129757137731724) (lf 882790748645785614) (lf 129757137731724) (lf 129757137731724)) (node (lf 140203907735727) (lf 7969786150348663422988) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985488019) (lf 1080971124496269356) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759972) (lf 8855392013067104190508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 15838961772) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975162423) (lf 9076626827968315326484) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10551960965571011592206) (lf 9371648634557661675544) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 417835) (lf 9371954894725486215220) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 1044942876092203076) (lf 8523620447) (lf 8523620447)) (node (lf 3260675) (lf 114362363281476) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 135255500439656) (lf 1597573)) (node (lf 55528894341157) (lf 8855220865286147522584) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575917) (lf 117659958689846) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457315920) (lf 1130537661385048152) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9597722763) (lf 3244363) (lf 9076870032243798425638) (lf 9597722763)) (node (lf 59926403915789) (lf 8264952078723155656732) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027736550504451858498) (lf 1130504670667014152) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911015) (lf 7969786148149640167432) (lf 16040911015) (lf 16040911015))) (node (node (lf 83418980840616371656237074) (lf 3359103) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 7583703085) (lf 954849988058873886) (lf 7583703085) (lf 7583703085)) (node (lf 1974481) (lf 1130531059751780372) (lf 1974481) (lf 1974481)) (node (lf 132507192107241) (lf 7969786151448175050766) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759285257) (lf 13087719478) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107957911) (lf 7822284274044454305838) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332425) (lf 1130537657895387172) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023669) (lf 9076590800270807924758) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 9076590807967389319204) (lf 4630618117)) (node (lf 127005875364007) (lf 7822284261949826400280) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523358271) (lf 117660629778496) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 7674476113383164837896) (lf 1876163) (lf 1876163))) (node (node (lf 11610988677) (lf 3440987) (lf 9076897059339120836656) (lf 11610988677)) (node (lf 8707709976289488486564) (lf 1080949679992668188) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166964745) (lf 1107970729612066824) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976939) (lf 8560172030501967134728) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670533) (lf 10201096216) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421747) (lf 6715398563727063498796) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 1130531059885998102) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175145137) (lf 118757188632596) (lf 16175145137) (lf 16175145137))) (node (node (lf 119309428007049) (lf 1080980466318344259) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655861) (lf 117659421818926) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 1130537658029604902) (lf 778333) (lf 778333)) (node (lf 1908921) (lf 96768163708966) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 9003083054849314373668) (lf 1006706695)) (node (lf 7046750217) (lf 123155503644696) (lf 7046750217) (lf 7046750217)) (node (lf 17114325151) (lf 1144037459110920264) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 82472499068936) (lf 7315693637) (lf 7315693637))) (node (node (lf 783713206178758790) (lf 3391845) (lf 9003083065844430651448) (lf 783713206178758790)) (node (lf 97318524510375) (lf 6641602572536254922782) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832771269) (lf 1044920335097200652) (lf 14832771269) (lf 14832771269)) (node (lf 1080994218402152620) (lf 8559955859918876213260) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 84023517546408279848181778) (lf 1080950779504255006) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 93091568025198314593337364) (lf 8855256905078282829868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 13154607172) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662549) (lf 9002758786880050085908) (lf 16443662549) (lf 16443662549))) (node (node (lf 10478164980977407000588) (lf 16107724912) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526453) (lf 9371810779537410097204) (lf 12953526453) (lf 12953526453)) (node (lf 1126021967398977690) (lf 1130522266074546232) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 2089153) (lf 129754184122416) (lf 2089153) (lf 2089153)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 9002839861568947552294) (lf 13355901063)) (node (lf 1400875) (lf 7822194192156302082076) (lf 1400875) (lf 1400875)) (node (lf 581699) (lf 698134917183275016) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 7969732104954111623176) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 3482023) (lf 9076897093423981297774) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 810734799177547806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027382927) (lf 1071941932995690510) (lf 14027382927) (lf 14027382927)) (node (lf 16040943791) (lf 9002839847275296391180) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532423) (lf 13087637548) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857885867424645268) (lf 8855446056262632734764) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164759) (lf 16510050422) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798732086116386258998) (lf 91269531746326) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 855771350710796430) (lf 7822131139562495524888) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548459) (lf 7822284278442500816950) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 1130537660042870852) (lf 8523603999) (lf 8523603999)) (node (lf 3326211) (lf 135253084520516) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 118761215164496) (lf 155653)) (node (lf 303139) (lf 9371657641756916432920) (lf 303139) (lf 303139)) (node (lf 1564827) (lf 9371810780636921724982) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 1044943975603830854) (lf 17114587351) (lf 17114587351))) (node (node (lf 4899151881) (lf 3342661) (lf 7969885243834116915238) (lf 4899151881)) (node (lf 11745468587) (lf 7084333436405832597532) (lf 11745468587) (lf 11745468587)) (node (lf 1728707) (lf 698140414741495816) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 7674593206973476683784) (lf 7986864231) (lf 7986864231))) (node (node (lf 7748434236364146507923) (lf 3309941) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477615) (lf 7084369466302363254814) (lf 4362477615) (lf 4362477615)) (node (lf 130856783577286) (lf 10403086356) (lf 130856783577286) (lf 130856783577286)) (node (lf 9372026984762366017710) (lf 96766553096206) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7896026205551489900690) (lf 13087653934) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 30239992635415) (lf 8264952088618760306734) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 1130500274499485732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 118757322850326) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1204363) (lf 3490073) (lf 6494001601647080685604) (lf 1204363)) (node (lf 125905692565637) (lf 7822230218754297856024) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559221) (lf 139650191573046) (lf 12953559221) (lf 12953559221)) (node (lf 15101305049) (lf 1108013062084804712) (lf 15101305049) (lf 15101305049))) (node (node (lf 1946263563) (lf 3359063) (lf 9002839867066505691184) (lf 1946263563)) (node (lf 97318390292645) (lf 8264961085922410414108) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430036103) (lf 936833943771676680) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 7305739390291907379208) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235091) (lf 3506559) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783085) (lf 7896161313535881281566) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309199059) (lf 1107970730417373204) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074417) (lf 9002839848374808018958) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10330573011789929414664) (lf 13087801408) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 100617327796375) (lf 9371810776238875213870) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210304249880) (lf 1130504672680280102) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2023609) (lf 91270471270436) (lf 2023609) (lf 2023609)))) (node (node (node (lf 10000343173) (lf 3457321) (lf 9002839860469435924516) (lf 10000343173)) (node (lf 1035927981061849222) (lf 954846689523990552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8523341871) (lf 131954281152576) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 7674485120582419595272) (lf 1892515) (lf 1892515))) (node (node (lf 2080497671) (lf 3408225) (lf 9076680890955053170744) (lf 2080497671)) (node (lf 1433647) (lf 8855392004271011168284) (lf 1433647) (lf 1433647)) (node (lf 57730333745221) (lf 738675560435449868) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 8560226073697495678984) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309074) (lf 85766739353628) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282388627) (lf 8855220876281263800364) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 1107970730551590934) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662547) (lf 6789140490831622602772) (lf 16443662547) (lf 16443662547))) (node (node (lf 972878684850667656) (lf 14362001443) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543157) (lf 9372026949020989390894) (lf 4362543157) (lf 4362543157)) (node (lf 778267) (lf 1130512369932877872) (lf 778267) (lf 778267)) (node (lf 2089211) (lf 118758396592166) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617434119) (lf 3359035) (lf 7969786164642314584102) (lf 2617434119)) (node (lf 7046897701) (lf 6641539521041959993372) (lf 7046897701) (lf 7046897701)) (node (lf 1441187619047702584) (lf 9371909876321398472788) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 96766150443016) (lf 15906709733) (lf 15906709733))) (node (node (lf 5435940873) (lf 3195245) (lf 8560181070686570725444) (lf 5435940873)) (node (lf 105015240155279) (lf 8855211861385427648542) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906513037) (lf 698139315632504846) (lf 15906513037) (lf 15906513037)) (node (lf 13503521126143666995246) (lf 114358605185036) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118207768879251) (lf 1144021518340046878) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447589) (lf 8855301941074556616748) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151174) (lf 16846028880) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443416757) (lf 7231952420594004721684) (lf 16443416757) (lf 16443416757))) (node (node (lf 990878240020267148) (lf 5829873772398985314328) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499755) (lf 12080185396) (lf 499755) (lf 499755)) (node (lf 1843421) (lf 1130537659237564472) (lf 1843421) (lf 1843421)) (node (lf 16175079617) (lf 108863999754296) (lf 16175079617) (lf 16175079617))))) (node (node (node (node (lf 286739) (lf 3408145) (lf 134154378182736) (lf 286739)) (node (lf 1351843) (lf 7084324427007554584600) (lf 1351843) (lf 1351843)) (node (lf 2056371) (lf 12214403126) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 1130537660177088582) (lf 17114587295) (lf 17114587295))) (node (node (lf 83572078723204) (lf 3260743) (lf 9076734924254977064998) (lf 83572078723204)) (node (lf 15772016811) (lf 8855220867485170778140) (lf 15772016811) (lf 15772016811)) (node (lf 11953940565910645915652) (lf 738675560167014408) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 8781397851398063046664) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004497941) (lf 3277175) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 864777994706092062) (lf 62126769446959) (lf 62126769446959)) (node (lf 130856783495310) (lf 1130500273425743892) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856913489) (lf 127552879132686) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1253401) (lf 13087703092) (lf 1253401) (lf 1253401)) (node (lf 93694038668630720082395158) (lf 7822239238048180518958) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 1130511269615927332) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 6494001593950499291158) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597587) (lf 3473693) (lf 8560036937906308562980) (lf 1597587)) (node (lf 1026915284114751620) (lf 7084369463003828371480) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12685058205) (lf 1144019866924679232) (lf 12685058205) (lf 12685058205)) (node (lf 942183) (lf 1130537662861443182) (lf 942183) (lf 942183))) (node (node (lf 24740957888517) (lf 3490135) (lf 7969876242132420296752) (lf 24740957888517)) (node (lf 130303739125925) (lf 8265006121918684200988) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933166964805) (lf 1044920334828765192) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258185) (lf 8707691939896383438856) (lf 7047258185) (lf 7047258185))) (node (node (lf 86321931657349) (lf 878297595049787416) (lf 86321931657349) (lf 86321931657349)) (node (lf 105564995961004) (lf 8265105202209998159902) (lf 105564995961004) (lf 105564995961004)) (node (lf 16309182611) (lf 1130500273559961622) (lf 16309182611) (lf 16309182611)) (node (lf 16175177961) (lf 90169885884436) (lf 16175177961) (lf 16175177961))) (node (node (lf 84122774184073) (lf 131948912115779) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 11677532206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509721) (lf 1130522264866586662) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007273) (lf 108862657576996) (lf 2007273) (lf 2007273)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 7969885242734605287460) (lf 11074117765)) (node (lf 2617548809) (lf 8265096191712208519192) (lf 2617548809) (lf 2617548809)) (node (lf 12953575583) (lf 1080980466318344264) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 6493920521460625080328) (lf 1990851) (lf 1990851))) (node (node (lf 96217938911371) (lf 3514795) (lf 7969930289725995352120) (lf 96217938911371)) (node (lf 61026184060943) (lf 117658213859356) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933703852041) (lf 1130500272888872972) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177963) (lf 9076897037348888281096) (lf 16175177963) (lf 16175177963))) (node (node (lf 1237015) (lf 10469531676) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 810742495758942252) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 11141341222) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 9002749779680795328532) (lf 2007157) (lf 2007157))) (node (node (lf 253979) (lf 1144031966183538774) (lf 253979) (lf 253979)) (node (lf 106115288719541) (lf 7896026217641687826484) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 1062946279485440048) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902529086) (lf 135251071254566) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 7231952430489609371686) (lf 10134560903)) (node (lf 7046832137) (lf 8855148809891132719132) (lf 7046832137) (lf 7046832137)) (node (lf 106115691389105) (lf 139652204838996) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443613413) (lf 114358336749576) (lf 16443613413) (lf 16443613413))) (node (node (lf 5436219405) (lf 3162479) (lf 9003083072441500418116) (lf 5436219405)) (node (lf 131403384938639) (lf 783713201413275678) (lf 131403384938639) (lf 131403384938639)) (node (lf 129757137731780) (lf 747682759824424974) (lf 129757137731780) (lf 129757137731780)) (node (lf 16175194343) (lf 6789149493632830849036) (lf 16175194343) (lf 16175194343))) (node (node (lf 100615582834823) (lf 107213927022636) (lf 100615582834823) (lf 100615582834823)) (node (lf 103915996881045) (lf 11543314476) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 16846094424) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975260759) (lf 8707691946493453205524) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302559) (lf 702645109585575960) (lf 1302559) (lf 1302559)) (node (lf 516139) (lf 9371900851529957670964) (lf 516139) (lf 516139)) (node (lf 1810589) (lf 1130517868833275972) (lf 1810589) (lf 1810589)) (node (lf 3195139) (lf 130854232637496) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 130856380121176) (lf 1138821)) (node (lf 1351717) (lf 7084333434206809341976) (lf 1351717) (lf 1351717)) (node (lf 9224227824150015983770) (lf 9371900852629469298742) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12986944728738600517712) (lf 1130531064315183192) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10201669764) (lf 3457353) (lf 9002983976757023670310) (lf 10201669764)) (node (lf 26941055082509) (lf 7084360458003596869660) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377182341) (lf 792718755695558664) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257831) (lf 7231916385199915925512) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583703085) (lf 8855301933377975222302) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 1130512368053829652) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488510795824) (lf 6789149494732342476814) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 31337759301641) (lf 963877534855512118) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730989123407757334) (lf 100067235512366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348809) (lf 1062939682415673380) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310323383) (lf 9076545764274534137878) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 6789194542823244169252) (lf 1409359877)) (node (lf 3691372583) (lf 8264961083723387158552) (lf 3691372583) (lf 3691372583)) (node (lf 4362592311) (lf 116561118134336) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 76974940848136) (lf 1892581) (lf 1892581))) (node (node (lf 11610988683) (lf 3293529) (lf 7969930285327948841008) (lf 11610988683)) (node (lf 130304007577741) (lf 954848888547246108) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874311) (lf 1130534357481406472) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145189) (lf 7305793433487435923464) (lf 16175145189) (lf 16175145189))) (node (node (lf 117108257235077) (lf 1080947480969371672) (lf 117108257235077) (lf 117108257235077)) (node (lf 131954281685166) (lf 9371954882630858309662) (lf 131954281685166) (lf 131954281685166)) (node (lf 48933972254741) (lf 972862741730230294) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175177905) (lf 107762072190996) (lf 16175177905) (lf 16175177905))) (node (node (lf 119309428007063) (lf 1597512) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653868811560468630) (lf 116559910174766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 1130533259983028262) (lf 14564368537) (lf 14564368537)) (node (lf 16443580601) (lf 129753378816036) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13221798021) (lf 3408175) (lf 8781623046772594769956) (lf 13221798021)) (node (lf 7046832167) (lf 8265105198911463276568) (lf 7046832167) (lf 7046832167)) (node (lf 17114325175) (lf 1080981565829988424) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 7969660047360073564168) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671480967) (lf 3228003) (lf 9002983986652628320312) (lf 10671480967)) (node (lf 91277957880799342247591950) (lf 9372026939125384740892) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 99135754527523827993837576) (lf 936833944040112140) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132507057823917) (lf 7969633027961332547596) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 30238650327059) (lf 864777994370547742) (lf 30238650327059) (lf 30238650327059)) (node (lf 64325255864341) (lf 9371756731943835041836) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 16845766704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1675403390463148084) (lf 7231871355800711905300) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 1269899) (lf 15033983072) (lf 1269899) (lf 1269899)) (node (lf 12953526455) (lf 8265006135112823734324) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 1130511270958104632) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 114361021104176) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 8560118003799113007142) (lf 11208351879)) (node (lf 10920940892388130586632) (lf 6641602571436743295004) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 12953526449) (lf 131956428636256) (lf 12953526449) (lf 12953526449)) (node (lf 16443547813) (lf 6125057697579801018376) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225023082331226120) (lf 3285391) (lf 8560262142076933308496) (lf 1225023082331226120)) (node (lf 8781442908838841073806) (lf 95668115193886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 129757137633420) (lf 1130512367651176462) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194287) (lf 7231952416195958210572) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171532435) (lf 11543085091) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 116559775957036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 16846258284) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975031351) (lf 9076680871163843870740) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960982613777399830) (lf 6715326495137909162008) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124558540946620442) (lf 131953475846196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338079) (lf 1130531062973005892) (lf 6510338079) (lf 6510338079)) (node (lf 3285391) (lf 118760409858116) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 135255768875116) (lf 1138823)) (node (lf 55528357404677) (lf 95667712540696) (lf 55528357404677) (lf 55528357404677)) (node (lf 4362575901) (lf 9371909859828724056118) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401323098192) (lf 1130538760896692312) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11476770955) (lf 3293515) (lf 9076897053841562697766) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 98966515908636) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12027736542807803314182) (lf 882790748243132424) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 8560081958509419560968) (lf 16577781959) (lf 16577781959))) (node (node (lf 83418980840614172431630340) (lf 3383707) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 532529) (lf 963857187447832606) (lf 532529) (lf 532529)) (node (lf 16175079633) (lf 1130533258775068692) (lf 16175079633) (lf 16175079633)) (node (lf 16175194349) (lf 8560081961807954444302) (lf 16175194349) (lf 16175194349))) (node (node (lf 48929945329673) (lf 105557948653632) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091751) (lf 7896071250339426730030) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 792724804284579878) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577896681) (lf 7674674279463350894614) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 7231952429390097743908) (lf 2483200005)) (node (lf 127005338427527) (lf 7896071238244798824472) (lf 127005338427527) (lf 127005338427527)) (node (lf 4228309039) (lf 9371909865326282195008) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 7969624018563054534664) (lf 1876131) (lf 1876131))) (node (node (lf 11611119757) (lf 3490139) (lf 7305793459875714990136) (lf 11611119757)) (node (lf 8707655931444491223180) (lf 10469572636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259986953) (lf 1130538755527983112) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960523) (lf 7674737322161552801800) (lf 7449960523) (lf 7449960523))) (node (node (lf 117110136348821) (lf 13087473688) (lf 117110136348821) (lf 117110136348821)) (node (lf 92487031301390908245950482) (lf 7084333445201925619756) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762089264516544363790356) (lf 1130533258909286422) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132506789224625) (lf 130851816718356) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 828746454143238280) (lf 14227767363) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772813337) (lf 8855446057362144362542) (lf 31339772813337) (lf 31339772813337)) (node (lf 761939) (lf 1130538757541249062) (lf 761939) (lf 761939)) (node (lf 1777849) (lf 101166210285606) (lf 1777849) (lf 1777849)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 9076897052742051069988) (lf 2617319431)) (node (lf 3825606693) (lf 131951596797976) (lf 3825606693) (lf 3825606693)) (node (lf 9371810785588483047582) (lf 16107044936) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564549) (lf 6493929528659879837704) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739465) (lf 3178857) (lf 9076870042139403075640) (lf 1006739465)) (node (lf 97318524510351) (lf 6715389548831227346974) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906513093) (lf 1130531059214909452) (lf 15906513093) (lf 15906513093)) (node (lf 1957999) (lf 90169349013516) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 1080971123556745246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 100067101294636) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 16845930564) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662517) (lf 9076545763175022510100) (lf 16443662517) (lf 16443662517))) (node (node (lf 10478164998020038606868) (lf 1144046259834699888) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12416622745) (lf 954862082686779444) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 1044936279022436408) (lf 1810525) (lf 1810525)) (node (lf 17114734785) (lf 130853695766576) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 9076626837863919976486) (lf 13356032135)) (node (lf 3154485291) (lf 8855211860285916020764) (lf 3154485291) (lf 3154485291)) (node (lf 614467) (lf 1130480481410842632) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 8560027915313891016712) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161191059) (lf 3178869) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 7822230222052832739358) (lf 1450033) (lf 1450033)) (node (lf 14966988943) (lf 1130534357884059662) (lf 14966988943) (lf 14966988943)) (node (lf 17114718439) (lf 81373390077966) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782210711) (lf 963877534318641198) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 123156845821996) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 16846340214) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798700558169410289718) (lf 96767089967126) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 999886538786652302) (lf 7895918115857467949080) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548443) (lf 7896071254737473241142) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 1107993270875504708) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 114362497499206) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 127557308317776) (lf 155655)) (node (lf 319523) (lf 6420241640352802766872) (lf 319523) (lf 319523)) (node (lf 2056383) (lf 954863182198407222) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 1130531063107223622) (lf 14967038111) (lf 14967038111))) (node (node (lf 598025) (lf 3162439) (lf 9002902911963730853926) (lf 598025)) (node (lf 11611234443) (lf 7822203199355556839452) (lf 11611234443) (lf 11611234443)) (node (lf 1613893) (lf 1130485978969063432) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 7969741112153366380552) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 3342709) (lf 1220629) (lf 1220629)) (node (lf 401455) (lf 8264961087021922041886) (lf 401455) (lf 401455)) (node (lf 122059750949006) (lf 16845537300) (lf 122059750949006) (lf 122059750949006)) (node (lf 1974385) (lf 101164599672846) (lf 1974385) (lf 1974385))) (node (node (lf 7896026202252887867526) (lf 954862087988478004) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424633258023) (lf 98967723868206) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076770979996205891734) (lf 828752501791981604) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 127553416003606) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335435) (lf 3375389) (lf 6789149506826970382372) (lf 1335435)) (node (lf 125906229436549) (lf 8264952076524132401176) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559213) (lf 954868679756546112) (lf 12953559213) (lf 12953559213)) (node (lf 15101272273) (lf 1130538761970434152) (lf 15101272273) (lf 15101272273))) (node (node (lf 24740957888523) (lf 3408215) (lf 9076626843361478115376) (lf 24740957888523)) (node (lf 97318390292621) (lf 100066027552796) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503777927) (lf 1130517864806744072) (lf 15503777927) (lf 15503777927)) (node (lf 7584161895) (lf 7674674271766769500168) (lf 7584161895) (lf 7584161895))) (node (node (lf 99516339626131) (lf 3539327) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 8855392005370522796062) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 10403102742) (lf 14295916691) (lf 14295916691)) (node (lf 16175194321) (lf 9076897040647423164430) (lf 16175194321) (lf 16175194321))) (node (node (lf 10330573028832560988180) (lf 116553870278723) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015642742935) (lf 954858784151896110) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 1130511269750145062) (lf 14564384981) (lf 14564384981)) (node (lf 16577798361) (lf 96768029491236) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 11074084997) (lf 3195179) (lf 9076626836764408348708) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 1008889885857742872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341855) (lf 139650862661696) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 7969633025762309292040) (lf 1990891) (lf 1990891))) (node (node (lf 3154370575) (lf 3440993) (lf 8560181064089500958776) (lf 3154370575)) (node (lf 61026184060971) (lf 116558702215196) (lf 61026184060971) (lf 61026184060971)) (node (lf 48933166948361) (lf 747682759690207244) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722662957) (lf 8560262102494514708488) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7822230218758660702340) (lf 954870333855924252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16308953267) (lf 95669054717996) (lf 16308953267) (lf 16308953267)) (node (lf 119311307415701) (lf 1130538756467507222) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880275) (lf 7231862348601457147924) (lf 16577880275) (lf 16577880275))) (node (node (lf 972878684850651272) (lf 14362001475) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953542169) (lf 139649654702126) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608356753915930) (lf 1130522265537675312) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 127554489745446) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764917767) (lf 3391803) (lf 8560081975002093977638) (lf 4764917767)) (node (lf 7046733833) (lf 7084261378811794538524) (lf 7046733833) (lf 7046733833)) (node (lf 1441187619047702576) (lf 123159530176596) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443580645) (lf 101164197019656) (lf 16443580645) (lf 16443580645))) (node (node (lf 5436219407) (lf 3244397) (lf 7969930296323065118788) (lf 5436219407)) (node (lf 131403519221903) (lf 94568603549726) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906611397) (lf 1130485979371716622) (lf 15906611397) (lf 15906611397)) (node (lf 13503584176538450182190) (lf 118756651761676) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 87421443301511) (lf 783720904101576748) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973625493) (lf 105564659515436) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 14496235547) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134705544077493) (lf 7305739396888977145876) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 990895282651873428) (lf 6420169582758764707864) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499739) (lf 1144013269854912564) (lf 499739) (lf 499739)) (node (lf 15101304989) (lf 1130538758749208632) (lf 15101304989) (lf 15101304989)) (node (lf 139654084690112) (lf 114361557975096) (lf 139654084690112) (lf 139654084690112))))) (node (node (node (node (lf 548883) (lf 3440913) (lf 135253889826896) (lf 548883)) (node (lf 1368227) (lf 7822194189957278826520) (lf 1368227) (lf 1368227)) (node (lf 1400987) (lf 1144014369366540342) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 1130538759688732742) (lf 1843297) (lf 1843297))) (node (node (lf 9195012228) (lf 3293511) (lf 8560262118987189125158) (lf 9195012228)) (node (lf 8633859947400709554314) (lf 95667980976156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15369674949) (lf 1130493675550572552) (lf 15369674949) (lf 15369674949)) (node (lf 16040927463) (lf 9002758780282980319240) (lf 16040927463) (lf 16040927463))) (node (node (lf 46731190542357) (lf 3309943) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583703087) (lf 7822284265248361283614) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 1130504671472320532) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 135249460641806) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13745439023113) (lf 864791188510081078) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407855654) (lf 7896026214343152943150) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 1130522264732368932) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 6789149499130388987926) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 8781397866791225835556) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 819738699897421848) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12684992669) (lf 7896161332227578953792) (lf 12684992669) (lf 12684992669)) (node (lf 876611) (lf 1130538762373087342) (lf 876611) (lf 876611))) (node (node (lf 9887652997285959254020) (lf 3539287) (lf 8560172052492199690288) (lf 9887652997285959254020)) (node (lf 103915728511141) (lf 8855301932278463594524) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259987013) (lf 1130531058946473992) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 8781478916191355863048) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516339658901) (lf 819738698689306648) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080969475564880044) (lf 117658348077086) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8929188018558074372242) (lf 1130504671606538262) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856721) (lf 91269397528596) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715094462613) (lf 131954482479176) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 1144009971320029230) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384921) (lf 1044926383417786406) (lf 14564384921) (lf 14564384921)) (node (lf 2007257) (lf 114360215797796) (lf 2007257) (lf 2007257)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 9002902910864219226148) (lf 13221601413)) (node (lf 7046750245) (lf 8855392002071987912728) (lf 7046750245) (lf 7046750245)) (node (lf 17114341567) (lf 14227767368) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 6789068426640514777096) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671480971) (lf 3539297) (lf 9076734934150581715000) (lf 10671480971)) (node (lf 61026049777679) (lf 123155772080156) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 828747552983023628) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873069) (lf 78074720927756) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 30238650343447) (lf 13087506460) (lf 30238650343447) (lf 30238650343447)) (node (lf 64324987412517) (lf 8264952087519248678956) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117540287063797563540) (lf 16845684774) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 64328208916533) (lf 9076536755975767752724) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1286299) (lf 15033172003) (lf 1286299) (lf 1286299)) (node (lf 101717107974297) (lf 8264961099116549947444) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810587) (lf 1130533260654116912) (lf 1810587) (lf 1810587)) (node (lf 14093884496544902398014) (lf 101166881374256) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 7305739406784581795878) (lf 11208302727)) (node (lf 7046897673) (lf 86871887822876) (lf 7046897673) (lf 7046897673)) (node (lf 12953575601) (lf 123159664394326) (lf 12953575601) (lf 12953575601)) (node (lf 15906676933) (lf 118756383326216) (lf 15906676933) (lf 15906676933))) (node (node (lf 5436219401) (lf 3211631) (lf 7969930297422576746566) (lf 5436219401)) (node (lf 131404458745999) (lf 7822203200455068467230) (lf 131404458745999) (lf 131404458745999)) (node (lf 120960239304844) (lf 792718756098211854) (lf 120960239304844) (lf 120960239304844)) (node (lf 132507192058031) (lf 7969741114352389636108) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118207768879239) (lf 963864884028997667) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702322458773) (lf 1144008871808401452) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 15570526312) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975260727) (lf 8781478922788425629716) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 34636696838159) (lf 8264843990133075312664) (lf 34636696838159) (lf 34636696838159)) (node (lf 516123) (lf 117659824472116) (lf 516123) (lf 516123)) (node (lf 1826911) (lf 972885282054144068) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 135252279214136) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 134154915053656) (lf 1204357)) (node (lf 3557138469) (lf 783709902878392344) (lf 3557138469) (lf 3557138469)) (node (lf 1548349) (lf 8265105215404137693238) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348696) (lf 1130533263338471512) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1006739467) (lf 3162443) (lf 9076770953051996094502) (lf 1006739467)) (node (lf 59926672416805) (lf 810733699665920028) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026937276495052932) (lf 1130500272620437512) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 7305703361494888349704) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801122309) (lf 3219847) (lf 46732801122309) (lf 46732801122309)) (node (lf 4362477613) (lf 105563719991326) (lf 4362477613) (lf 4362477613)) (node (lf 7584096337) (lf 1130522263658627092) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488242360368) (lf 6789194530728616263694) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 48929945346057) (lf 12215148598) (lf 48929945346057) (lf 48929945346057)) (node (lf 93696104730988573316399126) (lf 9371765740242601426990) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348761) (lf 1130533259848810532) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310192311) (lf 6789194535126662774806) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 7969786163542802956324) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 100065759117336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 9371900858127027437632) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 6124949611188743929864) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049477) (lf 3359067) (lf 9076770958549554233392) (lf 95118293049477)) (node (lf 130303739076749) (lf 963856087936204828) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453641) (lf 1098963530357309448) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957033582820) (lf 7674728314962298044424) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 117110136316053) (lf 1080971123154092056) (lf 117110136316053) (lf 117110136316053)) (node (lf 131954281685164) (lf 131951999451166) (lf 131954281685164) (lf 131954281685164)) (node (lf 64327403610133) (lf 1130522263792844822) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057660081) (lf 108861583835156) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101715094446217) (lf 963886874261880867) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515577) (lf 9371900848231422787630) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 1071947981182058534) (lf 15101272217) (lf 15101272217)) (node (lf 16443449529) (lf 134151425392676) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 7231862348606289805445) (lf 3457327) (lf 9002983975657512042532) (lf 7231862348606289805445)) (node (lf 3825524745) (lf 117657945423896) (lf 3825524745) (lf 3825524745)) (node (lf 12819226783) (lf 14362001480) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 9002677715489687502856) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745222791) (lf 3260771) (lf 9076770962947600744504) (lf 11745222791)) (node (lf 91277957943850287122169870) (lf 139648446742556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 99135754527527676485877768) (lf 972862741059141644) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175177901) (lf 81373255860236) (lf 16175177901) (lf 16175177901))) (node (node (lf 47830836371475) (lf 954849988058832926) (lf 47830836371475) (lf 47830836371475)) (node (lf 64324987297813) (lf 7084369473998944649260) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834291348) (lf 12349300792) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13724904574675183108148) (lf 7305658332095684329492) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1286173) (lf 16107462768) (lf 1286173) (lf 1286173)) (node (lf 12416639129) (lf 8855301945472603127860) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 1130512370469748792) (lf 2056403) (lf 2056403)) (node (lf 2089201) (lf 118759067680816) (lf 2089201) (lf 2089201)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 8707691956389057855526) (lf 13355835527)) (node (lf 10920940896786848202760) (lf 6715389547731715719196) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 869299194305118384) (lf 139653010145376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 6493992579054663139336) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225023082331209736) (lf 3375473) (lf 9076770976141740277840) (lf 1225023082331209736)) (node (lf 8781505959783715651726) (lf 9371729702649489375262) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966988999) (lf 972862741193359374) (lf 14966988999) (lf 14966988999)) (node (lf 17114718443) (lf 7674674273965792755724) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782145171) (lf 11544059948) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002839869819446395028) (lf 9371900847131911159852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164807) (lf 16846274670) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798732086116386390102) (lf 9076897043945958047764) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10551960982613777399822) (lf 7084261376612771282968) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564861) (lf 9372026952319524274228) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 1130533261996294212) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 127556503011396) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 134156391448686) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 6715425574329711493144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074925) (lf 123157516910646) (lf 4094074925) (lf 4094074925)) (node (lf 123710025179345) (lf 1130533264412213352) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11476787339) (lf 3342667) (lf 7231952435987167510576) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 9371756723147742019612) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821732469624815622) (lf 1130511267736879112) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 9002803816279254106120) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980840616371656237060) (lf 3408255) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7583834161) (lf 1080950779504295966) (lf 7583834161) (lf 7583834161)) (node (lf 1728595) (lf 1130534358286712852) (lf 1728595) (lf 1728595)) (node (lf 132507192107217) (lf 7231952417295469838350) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 48932092846101) (lf 12885426211) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107859607) (lf 8265006131814288850990) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972287513) (lf 1130500274633703462) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577896633) (lf 7969822184643240591382) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 7305739405685070168100) (lf 4630683653)) (node (lf 819750800901554310) (lf 8265006119719660945432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4228309023) (lf 8855446067257749012544) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 5534662808028219293704) (lf 1925351) (lf 1925351))) (node (node (lf 774704907278172292) (lf 3539291) (lf 7969876246530466807864) (lf 774704907278172292)) (node (lf 8707709976289488486540) (lf 1144000075715379228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933703852101) (lf 698139315498287116) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960235) (lf 7969885227341442498568) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283269) (lf 711654507528044572) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 7822203208151649861676) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 1130534358420930582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16174948529) (lf 134150351650836) (lf 16174948529) (lf 16174948529))) (node (node (lf 972861642219094152) (lf 14228676692) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362543159) (lf 123156980039726) (lf 4362543159) (lf 4362543159)) (node (lf 1007709) (lf 828759098861748272) (lf 1007709) (lf 1007709)) (node (lf 15638143161) (lf 107763280150566) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 6789194543922755797030) (lf 4764803079)) (node (lf 3288637449) (lf 9372026936926361485336) (lf 3288637449) (lf 3288637449)) (node (lf 1581121) (lf 1144046255204073544) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 7674521149379438624776) (lf 7852564517) (lf 7852564517))) (node (node (lf 3288457229) (lf 3211625) (lf 9076897063737167347768) (lf 3288457229)) (node (lf 105015240155303) (lf 7084324430306089467934) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027366541) (lf 1062934733606715404) (lf 14027366541) (lf 14027366541)) (node (lf 69826572574827) (lf 91268860657676) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 84023517546408279848181766) (lf 10940039198) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716973740197) (lf 7822284272944942678060) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254295) (lf 13288824902) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706483601589) (lf 6789194534027151147028) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478164998020038606860) (lf 17046986878) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953526425) (lf 963869282075738164) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 1130531062167699512) (lf 6510321749) (lf 6510321749)) (node (lf 1974497) (lf 134152230699056) (lf 1974497) (lf 1974497)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 7305793449980110340134) (lf 7305658333200028598407)) (node (lf 7181017131) (lf 94568469331996) (lf 7181017131) (lf 7181017131)) (node (lf 680003) (lf 698136016694919176) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 6494001586253917896712) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013723795) (lf 3195253) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 8264952079822667284510) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730767) (lf 1098963530759962638) (lf 16040730767) (lf 16040730767)) (node (lf 140203773452463) (lf 82472901722126) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782145159) (lf 1080971124630487086) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772698647) (lf 131952938975276) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 747687708499165220) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086115580952630) (lf 101165136543766) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 999903581552459926) (lf 8264852997332330070040) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056381) (lf 8265006136212335362102) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 1130538759554515012) (lf 17114603743) (lf 17114603743)) (node (lf 3449251) (lf 118760544075846) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548871) (lf 3244303) (lf 129756331606096) (lf 548871)) (node (lf 352291) (lf 6641602569237720039448) (lf 352291) (lf 352291)) (node (lf 1466539) (lf 963870381587365942) (lf 1466539) (lf 1466539)) (node (lf 2089183) (lf 1130533262130511942) (lf 2089183) (lf 2089183))) (node (node (lf 4899151881) (lf 3211591) (lf 9076689888258703278118) (lf 4899151881)) (node (lf 15772000427) (lf 7895990175650529263644) (lf 15772000427) (lf 15772000427)) (node (lf 11953940559313576148996) (lf 10402988040) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798663) (lf 8560036922513145774088) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004465171) (lf 3228023) (lf 29139004465171) (lf 29139004465171)) (node (lf 7583703087) (lf 100066161770526) (lf 7583703087) (lf 7583703087)) (node (lf 130855843971214) (lf 1130493676355878932) (lf 130855843971214) (lf 130855843971214)) (node (lf 62129856946281) (lf 114358739402766) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7896026205551489900678) (lf 12080930868) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424633258007) (lf 7084369475098456277038) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061472918) (lf 1130504672546062372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 135249997512726) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597579) (lf 3391773) (lf 7231871364596804927524) (lf 1597579)) (node (lf 810742502000967812) (lf 98966247473176) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953559197) (lf 1080969471201968192) (lf 12953559197) (lf 12953559197)) (node (lf 1013431976714764496) (lf 1130534364192292972) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3020005381) (lf 3424599) (lf 7305793455477668479024) (lf 3020005381)) (node (lf 130304007577771) (lf 9371765730346996776988) (lf 130304007577771) (lf 130304007577771)) (node (lf 1035945575395639430) (lf 972862740790706184) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274569) (lf 7969822176946659196936) (lf 7047274569) (lf 7047274569))) (node (node (lf 117108525670547) (lf 131954482479139) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 116558836432926) (lf 132504104607919) (lf 132504104607919)) (node (lf 16309215443) (lf 16845553686) (lf 16309215443) (lf 16309215443)) (node (lf 16175194289) (lf 82473304375316) (lf 16175194289) (lf 16175194289))) (node (node (lf 10330573028832560988168) (lf 116561319460936) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 135801968320663) (lf 963865983540854830) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441764505) (lf 1130512369261789222) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577798329) (lf 101166076067876) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13221568645) (lf 3309867) (lf 7305793448880598712356) (lf 13221568645)) (node (lf 3288653861) (lf 1080947480969412632) (lf 3288653861) (lf 3288653861)) (node (lf 12953575607) (lf 963886874261880904) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 81372987424776) (lf 1925315) (lf 1925315))) (node (node (lf 25840603750411) (lf 3473761) (lf 9002902921859335503928) (lf 25840603750411)) (node (lf 26941189316623) (lf 9371900838335818137628) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 1130494775330652172) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429734148749317144620) (lf 9002983960264349253640) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7822230220957683957892) (lf 963856087935901724) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8929043885775664726162) (lf 6715425585324827770924) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 11007123492) (lf 121510330671253) (lf 121510330671253)) (node (lf 16309182643) (lf 7305649324896429572116) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269787) (lf 14362894422) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 7084369478396991160372) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 1044931880975925296) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 130853024677926) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 9002803832771928522790) (lf 4765048839)) (node (lf 3825606665) (lf 711654507863588892) (lf 3825606665) (lf 3825606665)) (node (lf 1441187619047669808) (lf 131955623329876) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241477) (lf 107761266884616) (lf 15638241477) (lf 15638241477))) (node (node (lf 3288440841) (lf 3260781) (lf 8560226106682844512324) (lf 3288440841)) (node (lf 96218744414351) (lf 9371720695450234617886) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832672909) (lf 10403037198) (lf 14832672909) (lf 14832672909)) (node (lf 16175194347) (lf 127552744914956) (lf 16175194347) (lf 16175194347))) (node (node (lf 100615985504407) (lf 878297596391964716) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025317) (lf 9371810775139363586092) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 14496784472) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1103514964915290292) (lf 7674674278363839266836) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 990895282651873420) (lf 6641530511643681980440) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1007677) (lf 8265096207105371308084) (lf 1007677) (lf 1007677)) (node (lf 1810645) (lf 891820488761327684) (lf 1810645) (lf 1810645)) (node (lf 3162371) (lf 118759604551736) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 127557845188696) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 8855211858086892765208) (lf 1400995) (lf 1400995)) (node (lf 2056363) (lf 8265096208204882935862) (lf 2056363) (lf 2056363)) (node (lf 53332555800657) (lf 1044949473161969744) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 83572078723204) (lf 3342663) (lf 8707836071577133973542) (lf 83572078723204)) (node (lf 1417261) (lf 9371729701549977747484) (lf 1417261) (lf 1417261)) (node (lf 14295801989) (lf 747682759421771784) (lf 14295801989) (lf 14295801989)) (node (lf 16577798375) (lf 9076545756577952743432) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801155093) (lf 3342711) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362477613) (lf 7896071241543333707806) (lf 4362477613) (lf 4362477613)) (node (lf 62128917192777) (lf 882790749048438804) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 6493992582353198022670) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31337759301653) (lf 954863182198366262) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104730989123407855638) (lf 8264961095818015064110) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 1044925283906158628) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577650871) (lf 7305658333195195957270) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1089541) (lf 3522845) (lf 9002758795676143108132) (lf 1089541)) (node (lf 8412526040113556504708) (lf 7822239225953552613400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 864795044384964764) (lf 8265096213702441074752) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 942147) (lf 5239505895649074839560) (lf 942147) (lf 942147))) (node (node (lf 95118293049483) (lf 3211609) (lf 7969885249331675054128) (lf 95118293049483)) (node (lf 97318390243469) (lf 105563585773596) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 1130533257969762312) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 9002839845076273135624) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108525703317) (lf 83567715835928) (lf 117108525703317) (lf 117108525703317)) (node (lf 131953275027628) (lf 9371909846634584522782) (lf 131953275027628) (lf 131953275027628)) (node (lf 1744981) (lf 882790749182656534) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 96766955749396) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 101715094462601) (lf 1335368) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 8265096203806836424750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 1130531060959739942) (lf 15101272277) (lf 15101272277)) (node (lf 2007225) (lf 118758262374436) (lf 2007225) (lf 2007225)))) (node (node (node (lf 11074183301) (lf 3506477) (lf 9076689887159191650340) (lf 11074183301)) (node (lf 3825606695) (lf 116558433779736) (lf 3825606695) (lf 3825606695)) (node (lf 12819292335) (lf 1144030862041055304) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 7231790284410349322248) (lf 7315726437) (lf 7315726437))) (node (node (lf 11745222795) (lf 3162467) (lf 8707836081472738623544) (lf 11745222795)) (node (lf 91276186993368266130636814) (lf 9371954881531346681884) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57730333745161) (lf 882790748511567884) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726061) (lf 6493893502061884063756) (lf 15906726061) (lf 15906726061))) (node (node (lf 47830836387863) (lf 1144021518205829148) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638464533) (lf 8855247897879028072492) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 11812429872) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1675403390463279188) (lf 6494001592850987663380) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1302683) (lf 15033720928) (lf 1302683) (lf 1302683)) (node (lf 12416639157) (lf 8855256909476329340980) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 1071953478740197424) (lf 1827027) (lf 1827027)) (node (lf 14093884496544365527102) (lf 107763951239216) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 7674674288259443916838) (lf 13355786375)) (node (lf 10920724719606016802824) (lf 9371657643955939688476) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 12953559225) (lf 131955757547606) (lf 12953559225) (lf 12953559225)) (node (lf 15906676901) (lf 127552476479496) (lf 15906676901) (lf 15906676901))) (node (node (lf 1225005487863463944) (lf 3244399) (lf 8560226107782356140102) (lf 1225005487863463944)) (node (lf 7010555477762724118670) (lf 8264925058224903012382) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 129756332327052) (lf 828747553117241358) (lf 129756332327052) (lf 129756332327052)) (node (lf 17114734831) (lf 7674638245168773726220) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782161559) (lf 1080958479508570156) (lf 118209782161559) (lf 118209782161559)) (node (lf 6936804533563976614036) (lf 8265096202707324796972) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881943) (lf 16846225512) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826975162455) (lf 9002839851673342902292) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10551816850382935736334) (lf 85772107743256) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1007679) (lf 123157382692916) (lf 1007679) (lf 1007679)) (node (lf 6510338135) (lf 1130522266879852612) (lf 6510338135) (lf 6510338135)) (node (lf 3227907) (lf 108864805060676) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 135254426697816) (lf 1335429)) (node (lf 29140078338053) (lf 7822203197156533583896) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575925) (lf 8855401025763917086774) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348688) (lf 1130534362850115672) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 5033517067) (lf 3195211) (lf 9003083055948826001446) (lf 5033517067)) (node (lf 59926672416781) (lf 7822230220953321111580) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630279) (lf 828747552714588168) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 7674638242969750470664) (lf 16040911047) (lf 16040911047))) (node (node (lf 83418980732527781374738436) (lf 3416479) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446957) (lf 9371810767442782191646) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843409) (lf 1044920335634071572) (lf 1843409) (lf 1843409)) (node (lf 13577312604388730732592) (lf 7674638246268285353998) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 48932092846103) (lf 12214362166) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107957927) (lf 864786790799114286) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106505241) (lf 1130534359360454692) (lf 48934106505241) (lf 48934106505241)) (node (lf 9372058511608756486326) (lf 7969786155846221561878) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 8560081973902582349860) (lf 1409392645)) (node (lf 100617059360903) (lf 864774696171208728) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592287) (lf 8265105220901695832128) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 6493884492663606050824) (lf 1990885) (lf 1990885))) (node (node (lf 10537246853) (lf 3391835) (lf 9003083061446384140336) (lf 10537246853)) (node (lf 6936768500368374268044) (lf 1008892084880998428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745223) (lf 1130537656016338952) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 7969876220142187741192) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626117) (lf 10200834072) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 139648580960286) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1044920335768289302) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175145169) (lf 114359142055956) (lf 16175145169) (lf 16175145169))) (node (node (lf 119307280490633) (lf 963886881576763476) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558581) (lf 8855401021365870575662) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008925627905638552) (lf 1130534359494672422) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1908953) (lf 135250937036836) (lf 1908953) (lf 1908953)))) (node (node (node (lf 1105927) (lf 3277107) (lf 9076770951952484466724) (lf 1105927)) (node (lf 7046897703) (lf 8855446045267516456984) (lf 7046897703) (lf 7046897703)) (node (lf 17114325167) (lf 15033172040) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 9076464691784659927048) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745353871) (lf 3309923) (lf 9003074058645175894072) (lf 11745353871)) (node (lf 91277957943850287122137102) (lf 6420241643651337650206) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1486246156182241290) (lf 1130522263121756172) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 15906676909) (lf 6789068428839538032652) (lf 15906676909) (lf 15906676909))) (node (node (lf 47832447049751) (lf 963857187447529502) (lf 47832447049751) (lf 47832447049751)) (node (lf 93089501971846011145191444) (lf 7896026213243641315372) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 16845832248) (lf 1761367) (lf 1761367)) (node (lf 1675403389523623988) (lf 7969741118750436147220) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 10478020865789331144716) (lf 16107044931) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288703129) (lf 105565196386356) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 936849887965347896) (lf 1728667) (lf 1728667)) (node (lf 2089185) (lf 127555160834096) (lf 2089185) (lf 2089185)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 8781478932684030279718) (lf 11208417415)) (node (lf 10920940896786848186376) (lf 7084324429206577840156) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 565315) (lf 139654083887216) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 6789140484234552836104) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1543675923) (lf 3457393) (lf 9076897081329353392216) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 6715425577628246376478) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730823) (lf 1044920335231418382) (lf 16040730823) (lf 16040730823)) (node (lf 140203773485231) (lf 7969822179145682452492) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488007) (lf 11543273516) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002857884217955877012) (lf 117659287601196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 16846323828) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798732086116386390070) (lf 90170020102166) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 105014031999119) (lf 711652308840333336) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548467) (lf 139650057355316) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 1130534361507938372) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 134153572876356) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3326231) (lf 135255903092846) (lf 1335431)) (node (lf 99517413499013) (lf 7084360455804573614104) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094074909) (lf 9371954895824997842998) (lf 4094074909) (lf 4094074909)) (node (lf 15101321433) (lf 1130534363923857512) (lf 15101321433) (lf 15101321433))) (node (node (lf 765696608578928779) (lf 3391829) (lf 7969822198936891752496) (lf 765696608578928779)) (node (lf 90673421184014633310388236) (lf 7084369465202851627036) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12027736550504384708614) (lf 891797947497889800) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 9076590792574226530312) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321931657363) (lf 3441023) (lf 86321931657363) (lf 86321931657363)) (node (lf 925745) (lf 10603790366) (lf 925745) (lf 925745)) (node (lf 5839167571) (lf 1098963531162615828) (lf 5839167571) (lf 5839167571)) (node (lf 16175194345) (lf 7674674275065304383502) (lf 16175194345) (lf 16175194345))) (node (node (lf 48932092846089) (lf 12886237248) (lf 48932092846089) (lf 48932092846089)) (node (lf 135802102669479) (lf 8855301942174068244526) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287234073) (lf 828753601303609382) (lf 53332287234073) (lf 53332287234073)) (node (lf 2023657) (lf 9076626829067826954262) (lf 2023657) (lf 2023657)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 7969822192339821985828) (lf 4630814725)) (node (lf 1035927981531652258) (lf 8855301930079440338968) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8523341879) (lf 123158187999296) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 78074452492296) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 3318163) (lf 8560172056890246201400) (lf 1171471)) (node (lf 8707709974640019669132) (lf 7896161312436369653788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 1130484879725854732) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 8560181037701221892104) (lf 16040943787) (lf 16040943787))) (node (node (lf 6641530511650192507012) (lf 878288799225069596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 7895990184446622285868) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 1098963531296833558) (lf 119311307530437) (lf 119311307530437)) (node (lf 8892402629997261095088) (lf 135249863294996) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 972878684850667668) (lf 1080981565829988419) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953558553) (lf 9371954891426951331886) (lf 35737953558553) (lf 35737953558553)) (node (lf 761883) (lf 1130504673351368752) (lf 761883) (lf 761883)) (node (lf 1108019664322756792) (lf 108862791794726) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1543626759) (lf 3424567) (lf 7231916401692590342182) (lf 1543626759)) (node (lf 7046832165) (lf 139648178307096) (lf 7046832165) (lf 7046832165)) (node (lf 11806208975238779568176) (lf 17046683720) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 90169080578056) (lf 6778560549) (lf 6778560549))) (node (node (lf 5435940877) (lf 3309929) (lf 7674737355146901635140) (lf 5435940877)) (node (lf 97318524477583) (lf 774706002158518302) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906611409) (lf 1098963530625744908) (lf 15906611409) (lf 15906611409)) (node (lf 62129856929839) (lf 96766418878476) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 87421443301523) (lf 10603749406) (lf 87421443301523) (lf 87421443301523)) (node (lf 99517816152213) (lf 7896071249239915102252) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426781003799) (lf 16845946950) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443547861) (lf 7969786154746709934100) (lf 16443547861) (lf 16443547861))) (node (node (lf 103914386137229) (lf 17046683715) (lf 103914386137229) (lf 103914386137229)) (node (lf 864792845495992472) (lf 1008905279020531764) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321693) (lf 1130533261190987832) (lf 6510321693) (lf 6510321693)) (node (lf 1974465) (lf 135251742343216) (lf 1974465) (lf 1974465)))) (node (node (node (lf 1122313) (lf 3260741) (lf 7969876236634862157862) (lf 1122313)) (node (lf 7181033515) (lf 9371720694350722990108) (lf 7181033515) (lf 7181033515)) (node (lf 1614019) (lf 698139315229851656) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 6789149491433807593480) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161207443) (lf 3228021) (lf 14161207443) (lf 14161207443)) (node (lf 3288719405) (lf 98966650126366) (lf 3288719405) (lf 3288719405)) (node (lf 14966907023) (lf 698140415546802196) (lf 14966907023) (lf 14966907023)) (node (lf 16040911023) (lf 90169483231246) (lf 16040911023) (lf 16040911023))) (node (node (lf 6715326495144419672198) (lf 11678277678) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424767508519) (lf 139649520484396) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571270) (lf 1130494776941264932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783987) (lf 108861718052886) (lf 17114783987) (lf 17114783987))) (node (node (lf 999903581552459918) (lf 8855148807692109463576) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564851) (lf 8855301946572114755638) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 972886381565771846) (lf 15101321375) (lf 15101321375)) (node (lf 3482023) (lf 127556637229126) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p36681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x496634991aea4af0834121525588f21a1c2ac849ca4a706e4048525188b2182c8e0524f8a8a0502926d165110d1fa63f488788c8b1914381456f8ade15ac2ec524ba3be236a41ec4770cb614c42444587890220f22c2c5850b9e161a924c5a7248f14842c152458a661222921c6710a864782890c47f224149063438561093948fe0d891da87631a6c03784a6875f0ebc1ff83b0900f242440351918c9618fc8c8523d802a00440bf523b8022060240ec8f310390de63c3878903050dd61bc83f706e948e60e587c10be211143e6910f03e5458e03d9162a46f05a43028582a46b04bc2f4854ea4672f5c0c3c41708322d420c1c187003a060a918d23124663ec41308fe8a46709941368fa6a46339bc73282631cbd48be105804b044d48b621b85f3239548ae1e383b9078628aa914d2291e723f9c0c78f82a45348a479881971e4d48a60ce81911ef9489e07c813ea24f008c0589126909b23e4426522584f60b52911c675045d15062a085d8a443026405e521f819a00b290ec6db0a05486e22783a8a43303e40c046358c6618d4381511f85aa1f0488f5217839e473c0fe521581f20512909c09901b1484630085d8a26f073c89b85d8a40f049c9034245841a1a7412251bf889246fa907c5c70a0507f630481fc90cf24941f9887710cd483629486050afd482e1c79209923e217e488885ea40f17a423441ff88aa07fa0f3c1cd03cd48162ff8626a407148c3a45201a3fa221a8ffc8dd23fb245447e51fb841e0a140164885889211d23f4c7e9110a126a8fcc01f0c9947de345849b88f2126a8fac47900ce1272480c8f3120147ce19e8412a3e306c43f651ef841a1a6432651ed81fe15ac29651eb8d3201b4120453f8a7e47828f4c28305dd479e6f1834f1a41479603485049143244445051e38e02036428251e188fe20f60238494843b19343e287450bb1080e101883d0439118621a8460890f11dc243449988f212628efc913110947768ee91df1f8a091c7d851df84be094c7d151dd9f4a3f5c1268fb8a3b701ac04551d980f614123a1c7c50e85475e1538412a3ab17ec31347438e8617628e9c283013a03628e8d1d101d6037478351d19d9a039477151cf81f205028e6c1690c0a0802891c4512245472e8e28614a393072c21e814d03e5471e30b91c588ca470e46488cb10e547060e781fca37f0a0c19182f48c2317742cc8610a37b159c0a4c7fd1069050e0a180150291024e10580450ce60d9c11640918126004404847ed80d602423f5c00f0fda1faa8ddc6170f9e455e88688c0a29b0c8c8a64821918a001e48888208003001c0009156a373115c3e951b78cd21ad28dac20d048146be10691aea36712048c851b1841a1a7c12051af873a090a8d6c3ad0b060cf42908146a35708343498240a353027417380d8a34f0d1420951a58bce13c28d1c7630f7d46862408691094d467e19e83aa916301440a247f38fe622c42d0519d81f206123e9c7c30fa508f6106823ca33711fc24a519988fe082c029802ca2ab14842ec4cfb8bce1762481c0050002455240ac915102923ae48988ea8fef1fdc48144f589ea15dc2ec4cf999f633e42ec5197917e22028cac73b0665455608d91550b41464e2ab85a0a32315cc25348198a66290a3fdc7fb1031027e0e9809e85b30b7416c8412a2af16848ab8488a31f23cc458518d8bc6145c276517d89f213dc17a48039076185c40188cc906345f4418518b8db60bd28c4c7c3048a1a6434e87d2a30f1a741215185841a091207ec0fd02fd460e07c817ea303035c17a517f885a07928bec91b118145ee09c8127005945e60918133005907962f481e4a2ef179c2a651759fa63c0c27c8fd083ff18240e780d703fd457e0e6915ea2e7083434f8244a2e31f5c8b7c7d9187d20164848804a2db194c32c8716a2bb07348ae516b823645a643f881791e6205a472c90911c9459e2f184eca2ab455440a5165922a21ea8b1c69f04854586472890910f9228e48d88a29157209c461484b922e212a453c8cb11551ff63fe88a6a2bf17ac8aec42703cd20f644088bf1079456e2129140a2b316848abc87b22ab245445751058bd644128a9c87b122a237247ac8f50e25454614182f0a29f08547d349198e2a23d648c891b11e923de09e848f0aa91ffe3ff88f6a29b109423a514b87ae442a8a4c3b3228f101c17c5145816e079a8a1c20f0422104a8a0c283057944fe1268fb6a24b10cc892513d8ffe203c078513b90da209e48b8826a27310645b5513781fe07f242cc91710b144d624185d8a267147c2b35131867a44b2897c41b157544b61418429082544ae215812d08d144a621483330579449e0f381e308560512892c339071d448e0e7816703f94486338849490eb200c43a48cf8fd2233c318511f8f9e4476490885591f22152428c91b10a1446e07c802ca233073c0ff51178a42153a88ac1cb064210dc23281f5222721ac888c91b1061443e4918839919620e2886c91b1231442e2118474a2131194883c919123621aa882c1cd017610b40f3482d886a106c0e482fd08ca02a443981dd100320044165103839202a40ee80f12203209c48b880a83cb073409781e488d307340f2446788d20f8423350ff8392177c20d81da8c37072c2f9843703e5186630d85b90c3143f61df843308cd43ee360840d0bb1) (ReplayFast.packedGroup 6 0x23649668b1b018a4b645d38c510de6145462952eb88a207e258dd2d916354b5e0dc92d6a5d30cfc08152e7a5824b960378fa9808202322a4cfad0a923ea2971c06d01194b861a18102922f245c820902504a640ca96fc5eb03c53ea696f8fab09523ea296fc06f23423ea425f8fb08fd319fc3f451eb85c247aa96ec3d5075d4b6e46d86aea5b33eac7d7855b1eed4b5e7d18fa704ae3ec296ac66d09e14b4e03792d0a20701bc8d04549808e1524333919b0b664b4403791031f594b46023808ca59f182c10052418cce449639185068a933eb42a4806f224915267d69125008e47fc7d684a7076218cc8cd8549037249028a4c44f229115262d981bf0a921efa966c60903f53e261be837f1f114b2e33187190d6947fe8ff804125833eb477f80df1db54ae64358462a52b1a5c25351ffa3fe01ac9608fa6a4833ec42648faea3ff01ac7d6808f247e06ac8ff91a10a0e4ae488191890d1a4904922c71f0d6949067958faf076a199c3328fa90a9a0dd47da853306a62f6a8ffcfb12482141c8ff891504d23e92920c8f31f6247fe12b8fa2a313173c2825145a3fe1d52892cfb109663eaa881cfaf09623eaa196c727065924464888a46a1f717fc88c491b8bca078a48bc917206e093c815491784ae09a4811491585c2244e34c91b492231f7c51b490b8c12116488c490988a223e6304911891ef23bc37148f38d3e129a46cc5fb0a09206e0c8881a8a8f44d42a348d78842440a46ac20d2311234e3e390fa9197010404447238d1a1c8a464c709252922fe23c9240917b179c47b41db8392076a0f7c1cb03dd07d60e581f4917717ac8a241dd839207720ebc1c903ad07660e481d8891711dc24548b9876e44920f9c1cb03e507c60e581f0846b081411a449d88f212723e5c7c10f951f463e087d08f9b1f043e6449f88f2127a3e7c7c10f9d21de2619244907721dc41d482f90ee20ba408c8771021225e465889690d3232c46448239196208a3fcc8690ff1211645f88448feb22fc3fa488d917e2232449c8f91125210e47c8842901f23e440748919222224242dc91110b5198648b8660912b245c44a43f3922e0fca44cc91b1131217648d885c867723cc19d48b791e6242a432c90910c9215e48a88568fe324543f848479226211a3f3c9130fcd198646c86608c63235c31848b591aa18c244ec8d30c61171645e85c4913722e42e24899916a171244bc8bb0b89225645b85c489af227426b48659132135a42bc89709ad211e44a84d6908b226c26b43f390ca0fca19dc85706750a0642382808fe32114140400f8fe2003a3f7c7ef001d1f9e3f3800e8feb1fd400747f98ff2003a93cc1cd24f149ae030926aa40b1794902519180f246421d8c481076149a625c9268a447082c91151eb841a47aa901c7c5240547b624191eca3ef019c8fb51cd839e47328a6c449229946be03b91aea36701e48d951b78d2646da8d4c0732351040e0e881028e931f143a4428d841e0a3211fc20d047d07860e681e083c707340f141e9839a07a2117c20b045d08b6105822c8453082c114422b841608aa360c7c70d81129e24084a6868f08441a3452d890614b2113c20b044d07ee0e781fa8403073c10041f9839e07e21d3c077074d49f6303927ca5371a6c94d525980ee4962939c07324e545ce03d9172a593101c20083aa848300b43208240a58f14842bf52c582be00b295bc06b256d4b0e03592c1835e023a3f6c1af0fd90b06036820d05be090215dc2bb07f20b0295fc6f30e7d4af638386aea48b00f492252bb827e008c05e52b98b8e1412898c44f22614ade023808ea56b1c3435752b380da498241fc869107d4ac60db8043230d4abe1cb8412a55b036419592130666027439982bea4cb180c8dc481fa4ca207a8c3c06d011d0e9e10683a7230d4aae3f58886a5530e042b08c06873f08341cf869d047d4a9e3048502848708341218241072e0b62893c5eb224d49861069260a54b230c44fc917113d491623b865324894a7e89d845e8e8711e494f45478e86176407f852c8a83151c2a0448988ee1222951c67f0935458e1069162a543033c016529f8ab612728b1c39d22c5498634e9260a4fb1c048dc526d836a49f22bdc57b24d94a7627f85d8a537120403c857d094d23f648a88fd0e9d4a662f3854ea37717c48dd47238e461ad2471c91511c54a5e32d85370ea923be48488eea52b0a5c32c9274a527199c94752918c0e44d2947c5450929218e48d886307e54a3607b8191251714cc01e811aa513066c29a85a0a50f21a440f52858e82220243dc477033a21ea941c1b724f94a061069162916716b40df48af8f1e0eba2aac1ab011d15462a885c90aa921ee299803d0b4222bc4598915117e21ec48684890c521dea93fc7f70ea949f6021808ea4f71e3c2c252798bd2078a931c87b122a019c931481b807a14cc07b848902b621e4489881a91032234440877aa4ef0b0c37152758d721b1a0fec1fd242549ce16f91aaa4e31904937c6430059139e27385d8a4db15d42ec526b8d0a126a3bfc77f0c9949a602e9254a4cf22344408776a4cb21a448748d1922a23443184881917e24323fbc7f71101498e44391f6a4c30e7c121525f88ee00d4244519d835a467224ac47f0929497641388328efb0a2c20947798efa18ac3bc525b806a20f224ac0510929)) (q (ReplayFast.packedGroup 6 0xda409f4cf983a2073c2b9818099db1cb4675c6630d6933760e881d324e133262e9868d0d22140a651c1d1080610240e78181031206cc1d542938526353a390c0eb19450a4e1498cc90e42321a664c0e71981331612e8d8e92e323a48cb84868e431734390496792ce014c0238c8a92cf326c0228d8892cb17cc9f14721808e13ca14bc57107590a4e1fd840d057a505c39083fb081a0af40e8840303a6259c149829705e208344bc802c852f0a4c14b4241841a090214bc96512de07442e981d312e2083401684810a150a4e149941319b90a4e14982971b2525c64b882cb058e36d24b8c5d30b9a175c67582c919f125be0e981cf01b1259e39083fb081a0af40e884030b9a074c0e78dcb1992373c6c0829909e611fc016820d05e2366c4b282cd01b233b2390c1d10b9a074c39089671b0213c4279847f005a08346cd86430c7609349b58dc692cf0fec20682bd282d1c861fd840d057a36c4a0d840312ce0bbc4b381d10b9a074c662829712ca0c1ca0b941112e200b44b7872109e125c62e9848112e21c84282541783a2074ca0b541b8b9a506627e84f0998b3314123825319864cb466c54178456082c31c802ca82b10dc2315411a822097c1298d7ca823363c1238dac9b63259c0e881d31b625044016820b282950461fd840d057a259c6d89411282b091c6c9496783a217340e9820d005a11fc279496583a2074c4b389650059504e14a8cc2a82318e411547f38ab21fcc92a535d8d3e01ec9ae540f86ce08a2a06c6cb0da21932a05c6050f1e05ec2c1540990be21baa03c3fd03cd50162ef9380a80705cc0bc802ca80317c43e081c90bbe22529ffc47f09d54ff6188808101e94fee228860502f6470261dc5ef0be230ea9fcc5df27b54fde228816703f14fd6302816903f54fce302816923814fc6228817703f14fbe2ef93db115618529f6c5df27b622ac30b53eb906218629f4c61901e2204640888cca7cf0c4404280f4a7cb02dc0f453e383ea0a864188614853f0a841f1829ea79f169c9e753e1a21a444422293bd03ea1b6c05f850aa7bf180428553dd8a3214229edc4210152077258bc5f10be62c5a9ecd0e71d8612bc877453d8a3e164429e53d7825a0dd217bc6010946142a179c2f708020bca9eac60102c616b42c153d3825e49e29ddc42b27754f463c3927ca77f1e549df53cf825e15329e6c5e522554f2e34e823ea79314a408153c7894614129e2c04301194f0e039823ca7834a0428353bf82de0eb29dec4450bf21f3a9ddc12d03c14ee6337822a8c8b18fc32247458e8a14b28c5c0bf23154ede431884905394ed63378228a76708dc90d53b18da61b3432653af88721f3297ec3c308c1229e22392fc8acf229c2b353ad8dc21f3a9d5c33d06e519b6336919aa7531da40a583aea74f0e3c9d2d2090f994e8e09a854ea743217c41a539f8d3208fa9ced10d0f9d4e6e2928102a733092c832539787ba11d29cac66f04594e4e0968372a72314842c0538f84660e329c6c5ab23a94e2e09a8372a71304141b9538780e600b247ac6e111ea1f3a9c2c5ff2245219e3e087730672219a9c1c443088a2baa9c0c10b03b54dfe1bb937d880e0ae29bdc13b08d1225e44b892290cf219c3e853798ee61f32453c8a71245442e22383cb22154dde0278226a6eb052c3b483aca6e719a41145371901e20da2d1c5330b46463c01e887f265545660ce8533007a4564244536f8cd20114115511b80e2446a9b6c6bf082546160399184963714dc58d491380e6244a9b5c7210d6900ce01984c526554da6025822aa6cf21ac23253658ce608a29b1c6670d694d8633a9352a69f013c9a7535f8c0a44629aec67500a64c92452c04f0ce60db41164563914a158a35fc6bf05194d6e16f832ea6b303e41b28144a6af15cc479535586ce08b29a9c0532335454e8a984868adb15b42b485d8a6a3014c993534f8cd24d361b2822ca697197c24353498d221ad29a3c33d07594d169a182430c6608b4115835d05460b64209839b04794d0e1568363044d4656151841288d70b8c2359194a68306e4047533f808a48fa99ec8a111354cee339822ca6730cf422783aca66f171c2c153358c6608aa999c42922814cc60b18102a65f01140369326a65b19a411552118a424842995c53309114ca6035808ca64f1a4c3349325a4ae46d4116913104554c8e33a822ca6431cec35a531f8cea08aa98ec2af04554c6e0c893198e86156c3f9c7f311154aae07b8095006e11e49558742a62f011411353158ff2223c24f53138c021422988c06f01194c3e30491c0a61b01a4044530b825a4c2621585eb08d14c1e36a873ea60b483c276518585d61a648c2491385d6244a981c02d02e20362980c45107591d0e0328742a5ff1d0441e877b116e21fa97ec3d108e94bee30a889511854be619e836ea5ef1a748da52f585161932979c5cf0a114bc63cc871b0ced4bbe46e86ae81371afc04d828ca5db454c35752e78ec6152a96cc5eb18a54b5e161832ea583114c20951ff904e43fa1b4c3690a953ed630687e49eef182c88c4f2b8bc613aa5eec12902052c6e32d84888a93024458d81b9036e4b9c2a492c123fe4b5c7d587b106ea3ddc7958fb517ba0d4c7d34bdd97ba15843d28fb6a5af010497192d698a7109c2344c51889607e258dceff25ce15248ff8fad0a0e) (q (ReplayFast.packedGroup 6 0x3614a1e8053009e154401780110096084c17d80630ba6100c2eb8d8919d2498448a87d30b06204c4a3805919ee33d46718cfd19e237b40e3925a928f34dc6978cff1a66350c69f8653006614cc3a0927e83db24043aa405980b2036c66a405980b215747118dfb1a46194c01981c7a2d24a3202cc1c7039a073c02c8207041225b44a38957139210840f687c1276d016602c80db19c1016602c8551039e26d468b8d1f1a1e32f46f6867d24b614c497f8477012a220c59181530ff126d606d8cd919be333c6f6925b0e821fda409c5d30bae160c0178967194e31fc63c8c8318fa32e423b928d0a6603dc04a805f0aba204c4da87e699a7334ca244ce980e63562669c0631b1e33bc6cf801100e633a406d8cd319b1367e0318d8f19de356467480db01c633642718e0e9b1307442e985d7039e01dc1d38d8899df09946a34ccd80c633346778dad1bb533be64b9425195533360318d9f287a0ac40258e110e6a4d6c6438cef199a036c66c4ccd84da036c6664e119b3e004448a942a9b0b018c1fd8409285247646c2866f287a0ac4027822906e61ec46cf8e112865367e6cf8cab191e095c64b5433a8523614a1e80110ba650ca677ccf704da33ba6becd7d1916323c1248c96a3b350a4031944b0f7a4762a25c5cd287a012c02984eca3b3174c6c78e112866174c8ec8d8e99a707340e98cd2a857174c70885089b6b01446da4d8f9b1e50ac65547f78fee4a5a6c2cd85289133a667b826519d151260318c86a8830ac436c542980c6321c39a8d850cde50f4158804f04520cd41ec83fb08120dcc3d894139aaa09b46b64d9fa85251026c2d4130f7a1c746becd8504c209546be4d859b3e092c6c254139a8e09946b64ddb9bb609946c24dad84da504a6c7d4491b5a092c6c7544984b209946be54419bb609646cf542b991e0934645542984da09546d6542584c609b46455413995609846c74dcf82de06fa38ec72f0e3935660e981cf05be0362669c2b301790ad633782b504551c763498cea80c7356438e8d4b0d26018c4c9c72f19d5018e38e8d4b00da018c6a7829319a650aa38ec0631aaa093c124871c932307440e98991132600b26acc0631aaa35b413182690e3b351ca238d4e80c7174c2eb8091031606d40dc81af2882018c10692612852160c6e788f30e3a34946ae8d671a0635646bc80652849373e34983d524ad018e04881af0372174c2eb80631b9e504c88140639b9e510404887a7035e06e40da818b25a234946a58d5d1ace340c6ac8d7900c612aca12544180d201b403794491b9f373ca2094471a8d51262e9944899a70ad466954499992142aa23c04528795116397866326911c660e881d30e31510e0e881d30c8e192401654419a9609346b6543f8c7a1b62a1ec2b127714d563399354a8771ef41b954398cd24c82a1bc7230a15126e257849aa86b0be41975433922a1422a17c5d303a6073c06c82e50a0550460e685cd03a602f402684ea9c230b7c03989151c21493e1b2854ea36317e40fa4e118ba637c42814e039ada09646a54dffa226118a6f6c4c7099e37b26f8c07b2361379e436845e9baf21344384dcf9a9e35b41298d4a9b6b07440e6924e99cf339c6cd826b1b59339e12882591b8d33761338d9e9993007c010868d1b9d330e3c3857e99830a4c6a78cc101ba039c6738069190d1c76661871d095a130c6ff4cc39bce37c425b8dec8e3b330c70147198c7218ec01642938526353c38c820b041a504238cc71d1992011438c942f1a9d332638c8d4f03a6074401686390e3a094c12f8269011e33746a38d4b1aaa08b41e69256998712ac70847199ada0a4e38c8293081a174c20186630e5a1ad434686930d220bc44b7850a8e330a4c6648db51986375c38c8e0e9baf1c746648cc31b6a1a646a7829324ae50cc3378045045a09a41e78dd6a867330ca198d4e9987353c0758cc2a85f097c6a347199226174c38c4cc3999236d414985d31226330c66c87198e321412661cd4f199236d4489871d041a07442e981d319860114016942d89021412661c25f198536d6a16871d199208346a781d103a650bc7078db5090200b4022943384be3eb2a17c71d199208340e885d303a650bc0229432a85f353ca16942ea86700b4a18c4810a0550be0758cc304be3362a16c71d1992174c34992570a06100c204910301220f540b78720a857351c12d8d54a84f010c0df4cc99a9e0a4ca1394110cc6332439586b4a85307440e9847f008e00b2a13c1d303a246642e684eca82f103420181d3039e036428082f099a70114a0b47198e321a7c2e6936309d91c863c783ac8e3b1c746a78cd30e41504e3d385828e431c8463c4dcf8cc610242eb86bd0c9a1ecc3d387488e3b373c6b694130e3a174ca1386910a15509e6768292a8270fec2069413056e0a4c396871d080646dc178896ea84b14cc3f954239ab212bc6ae542187f6100c23a541f8ba6142aa0ec25d04ce3612a09c2930cc61cb436c863d0d6949c61e783728e3b0a4c35e871d24e2504c33186d8a837506c25c84af1bd9506e6f384c51bfd504e6e78d6ca4e3373c6b6868d05261c741fd840d056e19bc35a4dcf9a9e09ac6434dcb8b4e129a669c0ed01ce334a6dac5d30a0536c60289226893b017424e4d938d7a47ba6c4c39d0312458c2bf436983a207342e685d70282) (ReplayFast.packedGroup 6 0x47468e88edf1fa6037c78153b788662e3a9d6c0e91dbd4e8e1a08412a72703140fa53879c1e0dda006c00d02354d6e214935aa703088415d537d9bfe47229bdd11308bd4de6214835d23294dc67318fb926c701b411e535b85724d5e1ae8412a697182c22c87d2a6571d5448088b4a63f04ec0f45301a3724bc637e864c8f231e443264d0f8bd2343a975c2870d814b563c4927ca59f21d423152cb8bee07d295ec43703e94a5e3d1927ca4ff10b405d82bca4e303140a681eea4b71bdc360522390ea11928fcc451082547660a581bea37b012c98e4d438856350a8ddc1570bee07ca8c9c429027602ec0f45169826a15428aac3251f990e36137821306ea0dc4082833703520e342c587690f7d449e36d82d09c470f242334e118c9a1e3411c83aa9c1f101c15f478d8f061e343264e038dce1bac3264dfb867a4c026f6c42b08d11bb6214832504420a0c15c46e98dd21bb43264ddb8f3e4bc2518c7c1237500ee01d8a309393133c4e441ad898a06b26e3c013224d33f63b18cfc9b7b110c9d64cd98bd23362649c5ef192526d633d89b48937017424d4dad88a64efa6cfc52927a9366e29093ce9b1f10ac9c94d89883e4e026c2c6672641360601e932a8677082419d4281840e0a023f8c2070fe1219623d886490af11ec42b44d788f6135a422c47b1089211e23d884699ef17e467b4cf5887e33d2678c5fb19e1323e2d98c8e98f3178c63c4d7d807e4d2a67cc07919f135c634893629ab3131492d4b1b807a2c6a6a1c5e926f534fe334822c9a6f01e49ab48bf80ca22fa45dc1cd117534ce21381e499c318246704d2f80a64c7a479c07b11e5348e02992229a2f1114888910d1a2d347e22593f29a2f17e467b81f30ed2052c2c14d0f88d2079c04c917a99ff04e40f44cfd867a04ec9384cf7888a1f3267ac5f526f133c628b850899df106418a845e99cf17849ed4ce38bf2444488681f307021f32670c45501ae080266fc69b0aea129a66ec5f10c29336609d87630a9d335e96a84ec99ab0cfc63f4cd388a20cf40b383cd199f1e241d64ccd8bde177c30a4cc999ae33542ec4cc582f64baa3e5d1bd03e50e1688687cf0f96170c1c28862997b0ef42334cb983ea4dc40794cb588560792658c5f7029e07ca655c5950c31329e18c88d6994717cc3e086172376230436d9111237e327e05f81f49937185464bd1570f99324e2c69132991f171c2e78c8b8ec64e8a641c16708a20ea263fc2f105ea02649c34c7d88524df41b84c798a2e13c2591cb230a11306e02885410cd92e3628c84f09647484c03a85028eff1e143bf44e588b24b3a26cc5d909b214221c9c4e50bb10e461c983e9072128c629a83550235272632992ed24b526d632792bc9327440c30086670b0e26462f3915492db179c908406383a2074c031481980f24a6c40c49678dba1dd24abc079103315cc65146cd80ea505a35bc02123f106b60cd881880c7082c025802c80b335c402c806328921adc15a829319ce01cc0d646b78d6e371c1328d808d6f09ac66241ada892018c0d6826b01c233da0d6c0631b8e09946c082b51981018e35b868f259606b415a829300c6321c4ab86cd00e601eca0f49578f4e1ade35b8063035a0ad4643829300ee1b34664829300f2174c038850a928f0f3c1ed81828d6f1adc0318c870d261ee436646b7835a0ad41498011265a198c1168021041610242eb894706ce1ada4a3c663035a0ad41498011045a00840318c870416103420184090bae0eb43668073047e0bd435e864d0eb61d22366c6cd19ba366a366c25104aa36f235bc7490c9a1b3467542b580960ad20d6c063035a324c645806304b61ee464b41ad835a36043dc941c835b098412e87b91b7901666b88059035a1c7435b8d470496352a35bc66305621cbca1f8992835b1c740d6436991de1b920e3c53117d106b60318d85194e100c2e684090bae323c0d68c83038e31fc0c88369192e35f41d481c104920df4a1e881312ce15342998a2e86d3320c63f8ca70322323c2e984030812175c3d38583076632e41c4855d037a28c20e3c063035a320c6478d85194e1cbc20685d3080610242eb83691afa1e9c2c183b319721a241c4855d182e071c4c88cc919621f4c60d86e1171a035417c41c780c61e9c65c8d85194e00bc0288c9b038e25b20d6c063191e1adc0d68d7d06d3013ca1e41ad80c6361465381d1039e1e9c9a781ad1972322c344894706f6255c64d8369038e00fc00881810aae25b63d992ff1969255e0e881cd00a20f3c09f49478ba6175c0e79183030601e42bf46b780c6361465383fb0b9a10242eb8c7f0d6e204c6be8c8b0f660ddc65a854f0a6a0d545f4481380a650f235bc06318fe36146538c9b038e1adc3d98d7d287a00443cd8c97191e07442018409039e0eac65c818906fe1a242ab887a8d6f071c0318d85194e31fc01e8477191e08143978663196a196c41e887910fe240440987a719721a243a09297119e0d5435b94411915204e03183fb081235f41b983a185624dca0e3c0631b0a329c2559445193d01666b88d8500c607440e78ccd19a6084c337943d0562013ca078011005e08a41a480591c06259c6558ca718fe32d432984c3265614cc43f8817231e2404946929719061d0465c83a102fe06240c5919280b335c4669866f056208a41a48ccd281e)))) (q (q (ReplayFast.packedGroup 6 0x2040428a44a37331d49db929718ea4edc3e1845729620cf489894910ba61e248dc82e1075552c69db883703fe507ca58886b222252de52c8b3119624f4463653b7906e5344a5b83b5079e119c19993b710d644443f28bbd183a49c446a93bea96f534441b94b6a4e329645de8b3124e23072a5bc3331f9a0f2452c54b188ce119420d94b0a96b0efc60e54b193da0efc551548fa96e3072980c7950fa5460637991809c1f1da467b4d8f87fe0cfc66ad21f223122ce36d94b4906f20dc21c89cf13a622cc0e6842b025a523c5bd8419062a533c1ed8cd5067a363c1b787610eb6084c7078bbd089e38443e3863d25e9383e13d8e0f10920a6a8c2d1850a05335660e88371166523c5bd842b025a533c1ed8439077a33bc4359111221a307467a8c6d0b5a4c0459885f919ee07cc3b4814b071216140e0928100de3352a47d4cd1165522e19e9131089e1f1c70854578b5a4c060b481be91672b344598b7b062a106c41b843926025174894543f8c0223ca980c8b316f60c54566841b106e10e4a2e8b7b07b6339c632925b8ec616cca2b4e0fa22221449c9948f166136b63b1813506e9213e6738c64900302a40e488010536084c1b78375066e1d8c4318c65104a339a400c1c91092213c4318801066e339c1b9876318c922ce41b87c9116636b43f28325063652426d6cc1d063622cc41b87c90fca0c941ed943e916710a41ed8acd0836274c4e7883708722ef418488b3067a521ca458b3128b24e4a459c8b318392dbe2148e0f06dd22ce5de830907b62b3420d883708721f243f2846510d621b44389111221a209c421939319ea44a45988c6d28fe05a42d686d5038201fc45987630f32319491b85850bc217242c394bf09e522ce1ba8213296e0ef41374837906e31d496a8b6f116631d441b83db0faa0cd4a584b6f906e22cc4e789d318ea0f6c096947f0e0249f43cc877f29624f5c15894c491673074219883718ea2b3420d88b316f60c54a4f8b7b0152274c4e783db104e212c5b78ce727b631942ed8763191e16cc2a8854f06ea19d42918213053e0a6c361827924b61dfc98048b3959a307421988370506106c4e989cf18ea0f6c3ea8c73064211944368827225251fc93e877f0d9e496a3c9c6fd0dee1e4a41bc3db11660cf463a8bbd08a636b43c48309086a31b41d683ab02ce08c459880c5259620dc888885510d60b3c1f1846491674c2c45954d18faa31d2a67c0a103c15336096842b2901532e0af921e91674edc63a8acd177a22cc5bd827b01520c2420d83db08ca20b443685e1104e212c6328b6f05361d8ca5048b3983a4edc459549b877a117a459cbbd06122b3420d83db0faa1194639886b10da21c488888270ffe44a445980a103ba178463287630b66154462b84dd293544a6082813503b6178463248b3977a0f6c8948b31018a4b2c0f78c6d029622ca894c3db28fe31cc4e989cf22521b0c367877f26961b6c38994c98a26315a894d47f0852274c4e79129080e0a1c1b9877f0eb64d2c37d864ca98f4d8427954c585161b02a61c21306e12dbe082813503b6075c2f080a916dd53063b4927ca97f02840ee48d588b2182c46a54bd86663f32a5dc7c318e952e630393dca96f08cc5de54b5817e4f72a59c06900e206f2a58c4570e0249f43cc87851b1e101ca12549b8a26526a775d2cf124933567d48eea823b4a042c2411987fe101c66a4003823a000c08c54af99ee52b688781f2a95733dc9ba81f2a93b1824379949ca9534d84a53c5c909e552964138315293d528e09a833f273552861098374a93f21b4232549d81ae4f72a4dc3bd1fc95266108942aa3174ef48c591b0a92f05a467054919aa65242a4ac78902960eb2a49c5c709e150ce3809432a923353c898548f88a2320c0b38231059e02fc0fc548d8bb644aaa45c1cf08a2059c1d6878d29131f1c1438412a90f10a4110876106e10e0e0e5911110a20e0c43154858c024f729c9c5f927250e161c282d0a58b0594962548380d20232a40c0bb03c151fe110876106e951f63c4934aa27b44f441b539b82be4e6a90fc0d3243d51ee0ab85f708be444c0f954798b4e148491a5477888207d2950c0d5254151d60e8833f22595136068944ca8e7087c0988374a7cb04dc9f254719e2a4f0c82e52cb818a11049654f059e0a4f0c7dd546f84663eeaa36c84d105551ae03781c0a8d31d043fb5467857e1ccc15b546588521b4c11082bea8c701dc8da54618c16448a8b0d1610d8d517e09281370059517689d8464a8b7059c6705459a2261192a2bc3751a5e1542a2ad11303e93dde21a843715dd235646a80731eed2eee18483211775514e13c8412a8a308cc1de905c94a7101c1fc840d25e927f6529815713f9513e20383f906e15136065802ca897470489b8184982b28cc60a814f160951261a087488fef1fdc58d544586e20dcca20c04f045550fe1de8fcc9047208c439543388ae4d2c14180d719c20e9c17c52658f0e4992a15c33f00591e4e214912d22860d043264383859e0e0c0f747918f261e42a14c1250059509617893d505e93c2e2e6941109e13c068028fad049a3f0277fcf011dfe093478552f5a2864bd4209541f886e10cc582541d86120c545a0541780964cb2a07c04b24414ede21a93b6a4c301cc93053d580e6495a9e7d13b08cd4efe11983051f71) (ReplayFast.packedGroup 6 0x1f6c5988f15159a09ec22080c5015231cca36911110a249c40f782cf029608c4a825535977a0624a9d8f152a6a2b3417f80a914b22cc404080c501dd54f621d8443183d5326304912291f302fc47c546d9012532407853bfa97608c41674b79861a0bfc5bc4f1ba8da0a6a78ac27f16f5062613f87df065e0624225914a831309fc3ef832f221609fc3ef8bbd03120cbc9e193bf18393c3e1319064831309fc3ef832f03122d045de87ab1662031478a8f0f04c63c6aa9dc44108862ccaa9ccb7b01522b32a9bce7f1ce6098c743553590124444a58d4b118e9062613f84230ce608ac1b68015002201140c484750fbe0cbaa6fd4df1fd23c1412c8e64aa6717542e5854c8313111c2258188aa63537c7328fbb04b23fa20c4c1c5037616b40c44b41860a0c445a0552f877e3f32a96c60b226953ce34694f2aa4f44ec23147cb8bee1f2a9ccc5e12a4d40de940850a82cb05949664e759cea40dc9cc8e9aa04714a42c44e759cea09641329022aa571a3c93e55298bc2106ca93c10d03b554961268fbaaa4701a403682eeaa431bfc92b82eeaa3f05ac9d9551d86360c145ce42ab88520d741554e759cea093473e551b8d321c0aa8cd39f1fd552be2fc8445067a0eaca828769029652baa8bc26704d609448395515849e3a02a89d21f2599544629387810eb65122a87d3b12a1b1b0432654ad888a17e4a5693bcaa1716b42c25509895a3aea1c6c4450719541e2808584aa0b0cf41d442ab8556104aa81c6092a0347040389118a9ff10a409b80b503c153f604488cb0086078278bcfb91e060b347ed41fd839e07f40fc4ecfa43e07e2720ce411d9e03a478b54fba9ee32641348caca9f3171c28554f7992a36fc1368dc89c6f390471b80df1d2d53d66df8d9d04aa3252a79c68f0fa553c68e99213057953be1368fd6a9db180428151938bd2464aa75c69d00e646d2a73c06929ce0222a74c069011a539e00980d8a3b70f040a68f7d1cca48f48ed54e58bee111467a81572959538e22083f0a9c3538413082551f45538673082491cbd537ea6f825704aa39baa6fcfc504da3982a6ec35f0825536e28980f2a9b316b49db54cb8c124704a659118a9af098c7d154bd8852087c09b836ea9770cf43c483aaa92316b40e149cd8a26246213fc27f187e0f644e6439190be0e42887c041056d2736887827f187e442c13f8c3f139a2cc41918329177a31cc22083f128a71f6463a518180e2474a887c9cd166209fc61f914d221d0e3614182ef22a202fc36d838d236144761108c7ca21f307421e8bbd0fb21f7c63a8f1987e231ca4e6c27f139a30fc214844b08e9273621481cf04fe30fc22589cd067a52244e989cf05f60c8c19493fb177a31cc6368f1918ea110c37085f5290e1e346de83ad075624840bb8231122a21541688d7528a53c6613f9170939b09fc61f844b0852273423a4ef180da495a4e6cc1d187e112c17d83230652523c8b889cd047a4f0c03b81f8939b31cc5de8c750dc210ec2258fbb078229643048d1f223231b405f8cf5223a0b5a3a8cef11d32036c78c46a580da09121f8c6e127260e3688793bc84ff11741c694bb07e22ef421a845d106e29641e48c730642119c4358871222221444218333177a29640408c7313a227341a483cf291e49c413782750d4a19543f288d50f461ebc834934b20ce1d0436d875105a223ec13f88ce87e3117441b8a5907920e34639832108ce21bc003886b221a4444a5d808107e20f3c60e918119ea52fc6368b3119c2052c0d3858b292231942ce8c56a3031174a5d83cf183a10cc41b8a5907920e34639832108ce21bc003886b222202044e989cf23020fc2a5dc45d106e29641e4838d18e60c8423394bd29aa11744e989cf07e207348dc8c1d086621bc003886b222220dc52c83c90102460621494bb18ea115ca5b9475230252023c9c4570f2546060828137034251348c054bd94b20f2422e94bca9ab1f243f2535b8bea36f28c0c14b09c945562c587be871b274c4e7883714b20e341f881cd06360f249ad8a5901020c9460e91550dda2cc4731814d1ef648f496146ed864a0a0c8c046d38da61bb29adc3cf2371460622a9180a267052c2c89132871b20dc52c83c901022ef421a830907e210a4233886b10e221bc888910d10ba210c00387d518ea4e4c598838d067a33f422883cf18ca4d6c63693758f1e05ec1d6535b8bea16443e69375034d0e365de8a59291e307413a8cf50d4631b462b809126b639fc1c687ad276d534e0a6838ea99f052c8e0531f8bd24c7a9add35b04e952fe2fc91c8a5b7233c96d54b5a73e45cc9e193dea6b71eec9db935b0e7a39f2a48c52119b1522e05d85eb09e10e36119838ca79746242c053b7a79645cc11e80770b094d6e74184c91d0946e619e948722621f14a4543f1863646e43e487e5106e0fc414183251aa6353ca488a59183a0efc7e686d501024ccc9ad8e63017211549618b31029a3dea1f8d3b7079e0fc2a58d39316610fc69db83b5237210e441b842914b2273c4e98acd177a307420d845f10d621c4888885d101e210c93886d5291e02041378213296a31b430283f108020afc05080b3017203bca0194b0a96b05443b98390a96302fc0fd43f190ba214488c91c1017e052c16783f107154ede41b8a59079202040488e64a52f52d41de8a32948b)) (q (ReplayFast.packedGroup 6 0x1b842fa886685a308c4168520b887e1dcc9058cf48ff3041c08887f8aabb08dc177555b87460bbaaacc7592405555e022822c85af444488694ab080e462a169c2d707d60b4aaaad111259554e63c7816f115e37c4a8555258cd20aeaa61c16f0c024922a5bc6d5298552be45c940908bd4f9620f85e10226076a9d0c43308c5462e222918aa713010c09f51bb887a46ea9b4c15f068d4bc641381daa3b7014c991438f82ae17dc1c793a103e546c600a801d011144a63af864ca217012c99d4f1faa4a3fa23abc04b00920dba3a9c0e31cc518a63ab86290ea53bd677a8ea501b63c7a14ec41905391bde37b92f0a06f0dcc027837099c7009c00c80bc948b17e422281f2909f1114671483780824b8a13fc445236106260c481ff04fd1c862f384f284ff09fc1e78a4484ff062452292d503122914227833d109e30fc41b8a59166210dc13f8b7b0e4221ac1e48cee8e4331d42fc8c3f086e444465881f30e4231b2522c84f187e20dc52c8b31086e09fc5bd83150832062460e83bf08be21ac88894bf296e31d2427c45d22e2108c0c48449206e0f2c885833d166231d4a5794ab046e20948948a45109e0734a7e9554909f09fc5bd9539159a108442781d70ec64e22894d03708460f2c19e8b3104fe2dec9f29369159940de1ec8189089211748b89129206e31d2894cc1d1662296452291daa06f40dc9858acca06f307459894e518da18043e0843d039609fc5bd8189084244a44129111221a46c41c393bd017e218c36d8279206d555664482d88e43052c3905369825a4da49dd555388c6444ca5f5297a52e2ff41e08a3ca06f40dc17c55518de64f72aa7c60b01ae3384380927d2a9b4a6c285554b851202c404f53cb8c024f2aaa4c151029a2caaaa3c6db017e0bca9e0d3c105e555160038834826f04dc11283749dd73bac3e755438512027aa9dc20f041a0bc2a97c52902fd54869d0838aa9a30dbc9df822aa96319bc36c47d18ee61f42a4ac33d0ec21d6c708477d8f8e1df29f2c33d031211243ec8c752956209489453a38df21bfc326525b9c824882894c42104fe213c894925aa6e305dc0b8802c9ddf035c6708b4100ee0bba773c5e7222d0e1e21f85f919ee0e1c0f94edd8f8a4e8a720c04900960dd25a0d52105e906260c483cf168133567378e61049a397a35fcedd1dce0964719409d813a1afa5a0ce4104fe2d0466a832b148a523c9b84e4187b2062271bce371c82036c0718eeea4e317ac21593e4a24f209c9ed4cd587b606225bcc5290bb12486304913519a9215620c8464831309fc0c48855177a2de4490833116f630fc13d8837086a10642328a5910d62144938860b08b2449ca978c1ca24f1e24a5d87d30462449a938c27f10aa2ef45bc8b7b124230fc20c843508ca21ac888883703122cc493880c503de0cf42299494a85320d478cc00703493c566a1842b039a17ac98588bb1b8e50a2490c7d9031121563ea8189977a062478c94b10fca112c215847505f63c5413d86092382446405f80cd139e274c63a8c7308861b8416a885512424d6c63688bb280550a6a148deca9633c640c4842b039a273c4e986090fbe30fc41b8d430bd6146445d8dc71bda52c4092921f005a01e4282537588a24dd278dc7630bd23c6a9b4d3bf26d20dbaa58c125243e07ea78cd4b1177a54ec63a8f19166152c613f87df100253447bb8b7b08321194435911129622ef2a9fc0bf0db65212a68c7df187d52ae2fc844522224434a55541d8e4e2c8a9dfc36f0ce60dca6c7c6091b1d4c0e03c8184a3f30cf48fc4801a83a20045ce4f1b8276445a6a8c3710cde51120d0c835000e0682424c08101e5200618482ff16c106260c48acc870b110c42883848313062413f81c91002117441b841b283a2ef421a8b7b2a72296413d884910a24c0c1988d511f9a218c1df8337183a3c6c1fa87e52a8a4efa981c18904fe54e4400941d177a117441b84350836534413f8b7b04f6212488889d3139e07243e0939310c62cc419b81cf0c123c6c1fa83fd223254048e080bf019a54fc9ed884f03ae176c4b681050a32512c1ba91372606466402584eca98714648d24801900230faa16c07102fd212621088251092075ca16829a9e3710841b883730426041478d54a1810206a2a29c12906e520065de8423031209fc3ef8b7910020cf41b88373042604145bd953908425282400c27f177a1f7c5bc842303123c5413d8c1d087620043e09452900302a421081c9100204140eb88251056218c426833729860a6a88bc5a5222d528613d8f1b9e36075aa16c10529410626566818904fe550ca16954706622ef45bc8fcd2a8a3c0c5bd80a91dbe488402480411e5e398c0cc8a58aa8f1f54a165545817e03144858b30a85b062413f8b7b177a5514a1687e4aa8b31d405484212a7e1d8c427553f888609ec17f882510562144407884d059e03bc125829aa85b02fc0c49543177a0314598860922320fd41ff92cd0ec650b41058017239e0dbaa16c0bf177a031459886090a3250b4a9f5543906e30faaa0c44b223106260c4845d22e151b62f384ea91f3144c07a4189959a09fc5de87df16f23c5413d80a918ea31cc22186e103120b54428946c831323e40c4553f8c1254fc9ee48f9889623e2a9fc7610eb6380aa9ac60927b906260c48423177a54d4226847505f6) (q (ReplayFast.packedGroup 6 0x398c7ed8fdf1fba3f547e68fd909961a0c32b8741033e1ae44888931148624bc45a83bd0b1a22dc3bd562f8fbe146438283cf0f461ebc3dc87bb0e7e3e5cb17928124c258cc18d8a3aac67400cb18c0ed1cd958be9d682b523b93e5e7ea8f9709d24eb2b12c5190c12035c28196252c5b1f7caf78df11f9a398c12a8fb8ac4b1464304850301ae1f7c38287a30f5e1ee43dd95ef1be258947cb936123b958ae19595e985be54c2a86cfe504ce39aa998ce631fae09647dc518ba6c24d5c6ba8d6f1912356c8c58d769f2f398c7ed8fdf1fba3f5c7e7868313913d7e35886b30f561caca228211080e5432516cf5f1f2e57a485a9063071228b2541c6c300b129de294933094e32a0c53b830914e12a0e18a82ff150558a634f940ca9df3f34a778e62aa5f19943348370a4c318040399261296a15fc2c280d72a5d589e7978e63035a3f3ab12cfd51f86094c80755fb8e5613ac333919aa74b17746194395887e4e941ca4c2da226215251dca3b147216546164a3b8b36163451d5517aa2e293c2ca8c60aa2f166c2c68a54a70f297c2cd8c6a9f3b3e7486a838920e114ae0299386805310a40669499290e0dcc0a0852b242e050420080292a1d326e2f88c9aa75b57ec9d64e87aa2e3a1c12982691cfd3a1ea8b8e87049e3aa2b11c7af06ed5886215949906e60dc4105945eac3f17ac275561d8866472aaf3c1dd0842579a0f8c5f3100607c25eec33f17b949be2f3896d09da4a74253848f0a4a49ba998c33f2661586e3a980e101ca39aa78fcf1f1f4d5866697854d06da152ab0bc01300220362b0ac31b060a2e5ab09c6072696116494d91c0ac2310a41b9560f82c606fa6a8c3f51aa158362ef85dd1589582e8078e6d04b23f0a9bfc42926fd38ce07080dd1c65582620d841914f95806b0096091dc6036c735560981be038c719560780de5816022808cac0720c40f956019e0e3b340748e3e8ea73c0c3a98fd2854317cc15081f2abff0114a41535786c64d5a960c7c3067a4b02afec5ef0c294ab69568429065554de79c90150fee3fca820c1bd06ca070a815d02b2be2410412682652a6d57c6815826d04ae54da820ce7704b24092815d02b208209241309536a08341cc1258ea8a057410481582551cf542360988121243d4146828908d049a0994742508d9cf209648145051a0a23b14125908ca70f10a40268051270d5796af295f0abf757ec77180e71cd557ee07580ed1c6557e68cd84eea75b3f4c9d68e62a0cb57e482e906504da39f2afcd5f91d36095c74855f984b2095485055f78c9a54ec904550580e201cca8255f584923e92af7c31b2bdd57ce7e18fe704ae403aa15c42b039a450e8a1942b08250b1e16582c71f8d57c656e82ff15d157be1828311167557b636a8519291557ae0388069038157a68598e99098242aaaf3cb6b0b3e2842af2c31506122b5aaf1c5f3086e578630b883103e9577e1888adcabbb39b47ea826b201d576e2208964abb310d442a8ae4a71f10ec9c755d7862a119a9f1c5f3086e4f8a7afcf971d3206347af55d590d21862ae9d09f1d22066c7ae4f218b3e020c28884d09def3c8475380db1ded574600e8011028d44a63ac9128ab9f10e421b8b32ab9b110465855cb82863cbaae4c5b322f20712ae3c3392b3155260b58237075d3056917937703c127f64fe8c14a9a710f4a694d9b8bd2366a904c02524121932a16d5bf285927f6aa489fca6db008c1a1936cab8b17a42a655c3816a04ac0f054af886652baae0cedf1cc6036c78155bf8046007406c52098d6e009c06c46718ce21d9a1c7c339087a0e3a0aec43f0ee60574904938eab7b02fc9fb55a98bd604acad454cf8c12533aaddc7632715219e13d8866ab73055c90555b782da01a40e155b5808206eaa40c42d290133fe2f4842d016a33faad9c07701f956c6225930eab5f031465c539388864e4a560c10b158151be1dc946ea76b181492342d7889e0b5a390d3b5245e348c39041a1834207ca770cee1245e3e9a641cc8305be4fda1acc41706b156b602782b6ab57180468b55a9816e078a5a6c41708322d32ad3c1ff166156960bd8ce085670acc198557baaf62fbaacdc7812b35568e29385d8ab431e04293857eab3f1e043c593b0ab3b17a4908559b8f1650320b2d21f02ca00b210ec69b0439534e41a885f29a5566613d841d07e549fe36a927ea9a70ce41dd94d2ab2f004c0118144aac702fcab149218c1207348a185eb117644dc4905595878a4f3c6c45593876e4dea0d8c1b12381564624884eea95f0edca57558f8dde4d2a012c025003e0362ac6c4530c0e561c37a87d2aad71e1cab5558b80fe06f2ac4c7890fa5561e303864d0f221bec3e942d384621b6c1695585a6e20eb2ac1c7470a520d1aaa9c4452aa556061a283aaaaff171c2844eeb88723baa295c52b0e9155f63d087ad0e91462e33d89c88fa34444886918a82bb17d43e8415982ba00140ac48fd91fa2372560c10f158155ee1db8c1caaf30f14a938d88aaef1464983557589fa07e29cbc44b272d55ce40480f4aae3050c0868f30aadf0544905556d86860eb2ab5c5a5248d22e63b988b8aad31e5493e55678b660702ab2c0410381558e0a587690db64522980c45326015586348864caabf0fdc1d652bb86960a6a78ccf1910510ba602492ba813b0ba404e48678876) (ReplayFast.packedGroup 6 0x403c7369015202e0d9469784cd0e8254da77fccd501c63bfa1b0c50725024f041b04f07874e15fa3a9c7532c3638fc0768f06a1633a842568ea2a15b42b425790b0a17f42fc25790c4a49726d4925849aa60b1d841108676a5ef1934143950ea4df244491052618be2471a92dc41b238d488675b93051d893a6e74d8e93095a3a5271dc0dd01c238ea90bc42103b5480e0ff832aa317325c30b5145a73a2302804c3ff07ea0dc2442d39f27e246d23aed5ef273e4cc238dc085149107de30c91c308cd0096012871b0e3e1bcc37586e70e4e221421481f7201253c40398e870eba1c9438d87a328da123490483412405402644280250e4e07dc06980cd0e3e244c74387630e361c9c2148a2d0e4a1e8c3dd85e728da123445e93ff1c0652649014f978ec6154a0fbc7df03ed39d607d81409b1f091c12e8e8283ef009439381f70e3e244c7434a2d8416503a0fbc885004a1c9c37987250e3e1c6c1ed83cf0f461ebc3dd8913220a07dcadf9617285a0504516937e83ef10a46c7840103ee0ae41b28a2da6c228b26c7c52b242e4dfc9b08d8f2c1528b65168d8fab36589a516d0032c6228b23aec7650eba4822442c0250e4e1bcc38f87df12260d86af79330854b39d49ab8dc9192a09646ce4119887228c2012c519004900a6a7d94f6804b00a444282a5004a1b543698283064a1d8c99992bf18fa02e4358879f0416179c9ff950f0232480a012c8850daa0092154d4eb1d0d009601482a5110a009439c85e7171a0abc9184025910a00a43b18361054a0094214873f29e231f435886b30f3e008403a920f171a2c8c15485cf2892543a4a3c481125f174428148858a320a9449788850e7257a2497c7df0656221615280290ec6350c8c546cb8846221222dc5df15750d8615280290c12035c069876308b613fc32094310e6e0d8227fc42909fe0dc41ba8211027a363a27fc42901a60334105821f243e5264a29445b8a3200a43b182a51a86496c06980cd0c12073ca1885e709da335c281848f24de52641fe944486ef10ac98f42a58fbe14643dd87b90f460f3c3ea802906ee1b2c399892f08520c949e1845b0bce51b4278848d16460a942e984ff0d823b743509208925f1d8c6a185e7117a488427846cb8f724c1c3dc873f0f761e8c1e783db00521d8c1bb8d430e0a179c45e86d10d9648849dc84ed1f2e11fcaf791dd041a24bc9509261128e2f762928bdc86ef146406b80290fbe1eec3dc87a30ec6034c0668609039e50c497b8733065610a42f3946d117a13c4a4c82af06ee15046b78c8904ca3522803d007201239ac802900d2016195c26789b50e82451297bc7050e7e4c1caf78f96a55b020c0d351f9898e4392307c1cf23f100a630780290e661ce439e92ad208248c2956c60f00520c9439e87390e661f7c1ed83cf0f764f0c97b9041255a414403a95f6a5ef183c0148325079e4f0c3dd87af0f460f6c39e87390e6610a430480cd01a650c4a45852b293241041bb91cf028203ec2c1951720a141069b082af09dd14ae05c852b09dd00a628c860f0052410498383db08521cdc3d5872b0f6e51cc63e81c3038a082c038812129e24a84240920f27fd410601483db0c1e033482086092246035c97b50418c120f6c39b87ab0e561edca18904118f900a628c860f260e00a4af3860f08521cdc35886b30f3e1eac3958c7d0416087ca1582832bf617242e394492862543a014d5e70fbe183406b80290e6e53bcb0a95df2bba16dca6fd3fb25ef4f0ca984361a36a54c2014c0d3019a035c30495e70c1e02fc306943100520d842db93fb2786537a1b0d2f70f3248c4105821f06c254c49e184512b094bde3df92f72a6100a606980cd0d621e7c3d5872b18fa087cb108028abcf183c3dc9576abbf167c2cc8305142d566eb0a859f0b320c6c51c54fba9f6099c1358ddca857146498386d52c2e53c4afd8075241d4196a2f84689d0f3a1c83250418416087c9629040a1e3106c0ee4911922243a425790f0a81f083c15c53d792223adc982c4ad1d79244625d84c721c1183e3ef860f12221ce41ed962a922314644884fd98636577a488c60f07b62444395930b1fb21eb48c5d25b27593f6698583db038a070c098866d24424c141b6d29b0f7e0db49184d518bba26f2488c3db0e7e354435987ab27ae0dd492d81312bf1183e3ef87050a32244439987390c1e58aa6a8d3612c3e503c277460f9e160bec3d187af0f760cac06b80d5019e0b8c16d82df298a582c8c5860f241e140c27584f127fe1744026942b24411afe8028fc104b239aa307c3b5079e13fc2408f0119aa183c2658d511fb2544425086bf002e18ec8cd46bf8c9a1244a4c802d0a52160c8c183770856488435f4fd9894e18cc8cd804d0d7f03a435f4d51ac3e13ac27792210b92028491e85831476119c43688272bce02044f5492f89021a7c47995110c99244628c892f0e7e58bc3ef96250c1a53bcaf780d51aa224447ec959b0f7e1d6cafb8fd9090250342509516ab371464acd95f78a061804a8b559b89021a6cacd84a69fb3082c9184d518d961b4428c85b70f5a544430094310a061284a0695f704223542497d62f0fbe589428c87050f3e1eac39587b7116a57bc06a94c5125e483cafd84eb009a13c2497c6b30d6212048d095111ebe0fd4afb49119cda099c7f348b59fa6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c710421d86ce0872353c5d50e964a641b2821d84aa3772006c1ed2c96594c6f9867509ba336c01896350d2e387c26d8e1d0d72082c7668daf040a174424085cb0f8e104410e8e2526c214bc33c91db06924a3c2a18d191c421d043aa88fb120a233c3fd8083001907b6b2984cd099e1aac356826b0d4e09b412c81ed1bd637bc6e08dd31b4a36cc3d487b51be24a044798df51bfa37e416182e106f6155c3a08df70ef61ae447b890683db12043e384110ba2172c10580531a5e19d48ed963526c20a3c766821d06921a5c2978da91b4636ec6db935524ea36e4473874103d918be6d98dc08c5b594cb258cad193a476c9b0862d0ca21d8c65b462daca63274b1a86971966082c33a8ecd19224d8429791db069234bc147964b195a2274316862f2c8e3294264870b1952150c65b875511fe23943639656ac8f22743179653193a082c33a8ecd19224d8429791db0692592c656964711ce240412b875519320d9c65b489d8416594c64e86751d9a324410296350d2e32cc2e884810b961f1c208821d197619e4029964b195a596465284db2c8e32bc47286b9113a1d0465b935504ae3262b2cc20526c214bcb1a867923b60d242648ca90a8632dc3a0875511f6233c35c9657995e094c4098c94ac8f58d434b8cb31a5e0a3cb258cad081e0ff426d84dd057a32bcb239274acab32441298c94aca75934263964eaca320fc11a564fac0e3222b26cd6f2c97082c33494b0852f4a0414b88f2ac4f1d04b134ecd8f8e1f142408ecc8933156424c53b9a6c215149dc5359809e4d62b24c2c9175555862568b1aa9631f1c3e284812ac136ce39a94b09b5336a46d284db1b6552c63e394b0ac8f1f1c3828707195e52c615894b0ac8b12ec2638de8ac87384c25d8ca8ac830e24696563fac7e32a470084af1bdd58feb1f8c9d097237a2b1fc4ab098a3282b1ecdd9096e3752947c675251d58ee3c5857eac7358e425684b71bdd58e670084c31bd158de0d59214ac6b1f1c3e2820b08fe19d432656339c0a37cc2578cacac63194c3288df8ac5f01b4b02562d884e0782b15c5310cb61d52b14c5590d0e1dea032c0650ac2127a922c68d2489589e1a987f6865b11cc196562586ca48ba7d1ccd504ca09647d1555b880e556ab0fccdd23864e82b0dc10d1e324e62b05c435061611941f182d4abf71b8451855f9886e17cc8e347938f861e4a101c65f0405442e1b3910aabef154429095e90a96171c9c855e980d6010c2aa55e783160242aefc2af1a5d505e1579416a3eb1a2c8fa4971807225c446455dd8d0a233aa70d4e11f4e3eec1258e64a8bb517487f55db8b1a333274acea10a623aba749ce9309563a52ae0c5f30c2e455c67b559b895e41229e2d5d1278902f605e8fa894af293452b8599148d5616a41850aa31717c48c5557f8bce152a101c203091555be4558612aa8717742f7853d254a184aa9bc44707a611d2a8ac14d087a0a82a87c3392add53ee18b8854a7170cf41e6938aa9ef1c4c3ff88c6a9df107c0ed51ab80e646aaa75c443193542b685684c70976429a92bc227045200443199256a9770f3ca5d4dc7839a371a9f8c41b27e14e6e091939a99fb10ac67e5405883e5012a62c0cf2a851be637c94c4a7c3103402c86c307f60af2651c445194531fea9d8c7ea55717e49f04a3980c24aaa40dc477103528de51c8c250b3628da51cc59f0b3228e2a4cc43f170d45162f891450c292e5621c843508662e52a3bc481041a58a2a29ceb7097e3b12a24c5df129950ae21081dca81f0fd41d653f188422d9298ed31d18aa1634626531d8b26166463049b7936e26a42c689a6a0c316b42534dad87b636b24dbc5930b3226da53bc12114ed417e74b824b20c14146828906b04a23a82828c2672a293906749905f04aa42721b0c5f10be617bc59740258c1a00941b090510e4e1ccc39e957f27e21eb43dd8b8d09d64c4c72085b72782123498e8374a7e30d848288727004a1cf428385ad11e61eec39c9530a7831514a3653b98a860dca9cec0c52bb54dfe21b8cb0a6af01dc90c4eff818a51da71cce3701c203740728e3886c30d8482880250e4e1cf439c8507064a37c4b0082af1dfe3c0298fc5d10a11431628c8506a0a3009428c87529c5f18042c0472581da03ac71743618a320d8439380250ea50db69b0923086c3009428390510e4a0d840e2836d0385414601287390ea5401e2e7850a9ebf01e425340bd8036004405e4ed3ac06185a766c69f0c9939165d9858d177138fe619858d187138ee5968e338b1a2c9a3a8c5f3104a209c88888c303ea039430b4725804a1d4439287270ea51d4628c83610ea238cc8d18d430ec60094283957f25e61a6c2a7813d2626129c00d80bd2c0138ce3a8876306c2009439b87390a0e55fc9799619289e402417a962c8ea314643a848b5ab8238cc71f80e71d991d766f895308ea30d8401285070eba0094283848125e61f7c1b087050e721e7c3d5872b0ea222d41fa83f905ea57ba3aed31311e654c23a8c79f0f5651247af46bf8ea238ec72280e71da50d863ef83cf0f721d7428c86bf0a5e1f7c3dc87a3079e1ebc01283490a0e0d84940873320a2401ca368d2f1dfd1afe28c87df0f720f3c35f875d8de61c9c3ae46bf8fbe1ee41e780250a0e55fc94083610e661afc27593611dfd41461a490512006) (ReplayFast.packedGroup 6 0x62ac80010fe51b1e0d9858b0baa172c2a596310e2207b43df41abac62011400683fd081626d4383926b0d72237447188bf03560dcc113828f0d8d22fe202840b075a339416f93628e2319fc0d9800d25661a741d387110e8634b41348d2b23d60b0469e926b19c91c462ea84970ba206cc2c583a70b024acc33f800d111a237c35788bf0e2218bc29888fc8c5f374c6fa82690c5d1c4633f87070e22249c2988df723d63702493c7a91aad22fe1d392b31a5a09a445f8d2b0e0e47ac69e48fd8ab6318245fcd2b1b6634ea3d4c197263106ce49381b31aae09b412b8c892c5e3532394c7291b6d1d3e34e8e18836706cc6bd87a903661e8c70d462da4c62c6a24dc04506ca06d48d88144836734d43168d151ab61ed4382868703da003445f933f03661d3c32988fd0a5e4d6469c8cb71bde236c8ef849a9bdf1c146d4c00d0d5d126e343849a9a73194c38286870a6e1abc46d91df0936320247ec74f0ca607b438288bf03664cfc3da8687001a172c2ea88fd0d6e154c6f78cb719024bb458d48fd801a18cc8d788fd1a4f36a465b48fd8ca61d0447e86ae8e9f07b438288bf03664cfc3da8e21195a196c3a08d2710fe240469c874e9bdf02045214d398a5e14dc9ac8d189a4f196c0068b1b24be34642979358917f35bc00686870ca61abc46d91df117e349a68acdef0c5a1c140f68e131a6a345465480350ca600341358dc5090e36cc39491651c2a385c46e89b49a6b35ac4938d350c5a07b432987050d0e003435788db23be22fc69c873d005134e699f8d269a6b07b46f98dd304da095c64e962f1b4918b631687bb1ad518b669c862d07fa10143e191591aea34d431287e508ea36dc8ce8da304b232628cec2571a9945666ba8769080a102c69a933f075a355c006933f04ae45641c08d26a2b31da42e885d5092e1624603856104d234a48f58d2a9a7318b43b481ed092e00342e88405081617547098e1f0f7637748ac933f1a7216241d692a8a2b3377465691591c3309546d7421d843a369269acdd904d2095c6e28db71b5534560228def0ca61a1c00685cb0baa024c2a58e190d5e237446d916523be558445f8d151a6a0d94b1b5159805236de3e387c305c2546a664ccaf1b66325235bc04f269918b649387690db607b424b86b70d421a1c00685d10baa18b46f7857f0ca636dc6648e150e0e1abc46e88db22ca477c45f8d3500ee0e748ce8d1516361ebc70c4cc98ca600342e885cb0baa33226dbc9270c5a37646db8db304d237126dbc62d0ed207b43df862d001a249c70a89b511ba45946f78653114a345401e84868c5b249c00687c30c4a1f943dd862d1b6e316a6f5cddf04da32ba6dbc7071ae5249e0f68d6e8c5b0ff4202862c8d6f249c6db87ad04161f143e3864d003208b435b81ed001a0ff42058d6f249e456493a83731bd632bc6d98028a4eb0034927834906ca26b40069274a2b3003492787bb22b149d66b9870d1b66342c6e094691ba1493e38389aca2b307b403f80291c5b36cc6b94deb836e023a6dbc1ed0cde36dc6b987071add36de0068c5a9b5309646dc49278d0e1da40f6849708f200342e885d51c2637bc2bf8653124e19bc3398e151c321c1c35c87410d5e237446d88d123be081445f8dab0f7e46bc69a49278ca600343e387c50ba2172c3e185d5041619344938e1519930ad46d98cc91b8a00e438689dba5da121a493c7070d72249c4ed89c10ed64b6a47fcd5910f2477c24d47a5801a37dc70b8e271c5a00d432c9269110e459441e8d811c56229468e41ed83da23fc3348ca5001a103c20287a5236e0bc45d5807f060a1ee4a7a47a58d6219a400687c70f8a082c4d9864c83db1e940f6872d1b663254334800d081e101465291b719663244178964883db1e940f68cae8f4b19a424b85d1194a57fc28541ed993a19640f68cb7193a19a43e387c50b9617541058da919761a3c3d2864d0a9632a429889bc9b5332dc64e8497001a17442e585d50ed21edc2a58ca90afe239e298889d8ab2311a0f6cc9d001a22943d88c8119521ecc3cd8c99197615648ac400d913a36a48ed936103da003447392931abe322425c8d6a9b5307b40068cdb9abe32242578d5a994b1a349b548ff91ee172c6d9941709e523de2e584ed056a13aa473c3fd0b96102c2ea87632876153a44ec89d1add2396b228ca1095a327244ec00d03da357c25d8c888c5b36cc23a41ed801a0114b0281ed1a7e476c3168e052c7202440368da70372095c6ea462d801a07b48ed80451a7e5814036862d095a35ba316cdf31b4a58e4929821d84ae374a0f6c0912c0a01a42e88021001a1f1c3e2820b03da18b47028669043a1932316d605001a01b46d382571baa06e431641edac0a01b40f684b7095a23941da825707fa102c6d58da5036e2272472c3fd081618b40dc81b71ba6227692183728c5b00342e585d52c7258f49b08093249d07b60f68d6f2c0a01a400685d10cd250da0f6d60500d2174400681ed1ade0876346850a83db1014207960500d201b417780210f8e1f14105864d0cd208846e4914b2bdd003600696070c590036b29964b041607b46f9867523b63b346d786ab10261a9c70e800d0cae087471046abac96082c33a8ecd1b5e09446e446a78b96204caef84f0801b07b4b2596531be6082c33a8ecd1b5e4d848ed800d043a)) (q (ReplayFast.packedGroup 6 0x1a9c00291db035a082c33a8ecd0d460a920d6c00501da00a433a820b195e3284409964b0d2903b639484970a1a1f1c002847f0f8a19d40d680052c6a08b407684970a1a06cc65640ed805203b40748dcd056a332a116c6a3000a476c15296548053143400296350cea174410580290e5218bc24d8cad192a1a54281869904591a5664a8cad1d9a08b224dc0051a5e1b0c20783fd0e520af4286849b2c0e0014b1a91db00a611fc2e8840b0baa082c28286ff00d2026406c80892332423496281028937581c24d462f800a1434b1a964b0365126634a892e8053126403f86c30a1a0014b1a862f0e521aac36380288e53143435380048d8f1a3424d462f893201fc361850d0d4600a600286750b9617549b086a709e200a488586b72531150e35b854e854b01fc2078411080a00a413582a489371434497449980fe1b0c286800523b619d4207841107fa1014205820b26c21a9c9e0854306e61264b258ecd01da0a9224cc50d125e0014b1a86990d1a35bc12c8d4c845b094c64841ed85be4c7a002c00511ee08b40f684990c5e381224cc6692c96328465286c71c1107b611688f703da001400687c70f8a172c2ea820b093637a470284770cb219a4394934f0932344c2a98e0b163614dc43c872d137a1932396c6790d1a1a3c3498e091c1a369c35c8741040a233a394c0051baa1c34a1c82671b851c366ea869304aa369a24dd64b1ade08b6116849b11ed19ce0358554893700146af84f71ae908b647b849b045a19ccb27826d1aad19ce116870d0cf607b438386b90c9e003439488dd11b645944758d5309321e5c3968c9d196e06ac58d8c7b0ce632023cbd2771be11cb624c916503da193c00682591b4a36e40d58b1b198e3424339c2af2c4912663e28673114a1262394c1ed0c9e36a2386d6070d8f011436d85d12b09126e116826b2c9d08b60028d5e83db0014006849b1bd2381c3378db31b861b1c70287291942011411683490e5a382438682691baa024c1b28e0b03da344a396c2b519a21b1c7028db31b860374679891304a6369a394c6c71c0a36cc388c26b1b851b1e6d98dc30e5a1b1c6508251236e369a363cdc3008a4b8c6d3824f0f72375224dc20b2c96126c70e866f1b663b346e48daf04a218beb038cac893738b420784050936354c315c2531a99126e8be8df089331ed436341ed8ca62c6c3fb91650c564bba002c00511ed06ce346892e835b47bc49741ab8072121a002c1b30b1607b400687c5000a06ac6f98cad00ba126433988a52a6634643b381ad033614cc1b381c10fe637747128255074e36ba24cc1ed035637cc0d9858b001a172c2ea854b0c5e38820d5c67f000a06cc00681ab193a09641358da51b821ca46d98df71bea26d446d91df24d21d0c6fe83a71a6106ae0d5867f03da06cc2c580050f8a126424d8673114a1b1e1b395330ecd126e0f681b3000a162c33f81ab0932194c00687c50b9617542a5849b0d8619bc6d986b70d8e32dc6648c810a62094c58d89a7192245946c988dd256a32ca363c26b0c5e374224dc1b30b1617542e5854b000a003424d862f196e09ac6e8449b836619fc002849b1c5223fc657449b8366162c2ea85cb0a9607b4002867f0356126424d8d27001a18ba24dc1b30b1617542e5854b001a1ca424d8cb70c5f14c4626449b8cfe003424d924b1c55126e33f858b13921c143838db70f461e9224cc029193236cc12c8deb1b4612646f189c90e0a1c1c6db8de08933172c24c41ab8cfe07b40d98005001a172c1da826d04ae00a46488db30356126633991bd09e506ae64e83b50b1632dc29887a9190a0e9c3df400583da003402281ab0ce62294049822b1ade126432980051a1a095c1348d091a1636cc8f582af1a36347465f89b50072454a24cc00d03da06cc0d580931ade19fc6e9862f04ae09a46d28dc123d637dc4da88db23be1d0c69883a7093237f2002c00d03da06cc0d580931ade19fc43b887923be00143cc84991bc9001600681ed036601140d5933b069235bc43b887923be21fc40b819d25160014951421d833a156448187f2835707b46b781b30b1617542e5854b008a003433f9631043a37e424d87431a824b0c10e81b3001a19fc2c585d50b96152cb188df909361d0c6a080451bc6095c1348db91ba20e9c6d991eb1c52461c0d58e2a89370034443888d22ca237c6c08d210936378c12b82691b7237446d991eb1c5226d4715421d8d8e087438887a30366003433f8743111a237c2ea84970ba2162c0a585810f8a10143e1840b07521e5c34a87e904ae094c6f08dbf136a36cc6ef47e99b46369429887a88e231b1c0d9858b0baa172c2a587111a9a095c6ab4711808a06cc0068711113a34a4033849b1a021fa443b489d808a4b0a388d2c31a61087636381b30b1617542e5854b0e22227429885351a62344410e81af26b1227636387110ba2125c0d9858b0baa15fc2e5854b008a07b40069155113a4b0c6a247118366162c2ea867f0b96152c0068743111622dc3888531117d1c466fe8da50e820e24b1446c7836658c433f858b0baa172c2a5800d0e221b1c3a1888b116e22fc29885351bfa34443a0962906f60e047788dd30c661ada45fc55b0ba2125c2c585d50afe003462346c78ba2125c0d9858b0baa172c2a596310e2215fc022800d0d8e4b0c6a288e71a61) (q (ReplayFast.packedGroup 6 0x278269cc005081e0ff419182b89a4f11fc2f580bb09d9342e240860901ae1412471c32311c51ea69de89608d8f109c23a45ed93a604ee3ec89a3036204ec2f686c708b2182c3ea802b004224ec48591c1030a1e243d489c72696165427e90028bdb04ec0d88d0b0d8e17b430685e90b6d17b609d86c71a1606c42ed858b0bda230c2f38d3a8d8f349c0d886c70b4a162c69c89b30a1e18644618d3b904e2534640cc8121fd34e609d87c30c16346a69ad37f22265052695c7bb11fd04ee3ec8d2b0276268a695c50d1a6904ee09d8d278faa276209dc9610642311c09d894c988f177c20d95f88277258430685f30f8607346938417131604ec62389bc9a4f0c843e195f90bb64a424a2d56f27c917b62f68618836323fc2d98d270faa1f0c30387a90362346c4a289c70bde162c6958612928b177c2ee89449a6b181c2408021004e478c2814d2b9182444469592cb12c134ae3d0927d130506c64858d3509fa1edc3ea87a90c0e11640d88d2b136534d63d0934a9a57120423f8d2b27b212b4698c4bb1d6912be240847f1ff63fc42578e6a9a57120423f90df0e5243ba693c5ad0d8d339622b8ce49a430c3c42a4d1da386118a685c1cf1a153366a118c86827704ec66c48d78bbe235a68dc1cd0bd644d268cc1512c35345622095ae9a2711440b393469a231d8c2d991688e2f1ab438b4d0b8f8654b2668c12f0b663342475c481090616b430288ea9a13167404381a89993332485f8ea89a031b0c2794cf3845a3ce2672c6f105e9336623f84830bd23e5a668c47f0906571265dc4231975333e22c93f299970cf42298cce999342c425d84c72175331e7f18e6509763fa2661c4af1cdd32fe89d81da99770cf41e58372995b0cf41e58447075132164558618990326f4086893a98f7110c8a24c4793a625842ee85150642578c30b95f9018a233420b8419130621d44c58979226232f44cc49b782961da42c249a9840626a44db95fc9393114ca5d49a7890211fc241876325ce33642a885c7129a041409a90ff127620942ca910d138e1b1c2bf89e10ed225f62f893ae924f178c28b91d492230c8c8ad490392b603144be48ff840626ca47ec0210032023a47bc44b26bd23ae0b4858091cf0f5c36548e3889247a2467c5c708d1080e00c8021011a080a3f4d00f095a3fca101c6410c72120423f82030fd2229435a873b11c6233c12e88e6919f080c23f84810fd2229431c86410d6a1cec47188cf283658fc0108019264a23ac2578251210523ae23f825120fd239e46787e9090211fcacd904a91c7233c3f4848108fe237685584af215d236e952853a80cb1a1c03248cf88fe12043f488a50c8218e435a87e9098a12e423f8481114a506c101963f0042006439d90a704a2097483e9327208d229648884b9099e131487147e98406229439b88db090211fc46784b1895612dc75c420389621fa201fc03f0405236e240847f24412296452847f09024f5c76286390c821ad2452c6390c82120446d84ab1149236e23f84810c8218e47598eb7096e1ad475c46c78c061b1a467ceb3117f130c75f48a589861ad475f489d9fe63ff42578e6c8fd3120423f87e91d6e3af42548ec08fd3120423f87e9096a130487047e9890211fc87284af21d91ed62f9843d1da51ea628a89d88f4b178c9ff47978d7245823a7c5fb28611cb62fd85d88d3722dcb1444b18d36120423f84b08e53131ca8444b18e523acc2588eb48e5312f42558eba8d37131434d47118642119a386c20704120fca311c6251ac2358c31146c78902120c66146238c46187c89a46ab9052228429d45ed8bda1852353c43908c517b62f885ef0bda143424089cb0a061bbc28a89c08bfb1f0c2fe91348d3b4144720469b890211fc26584b921bd1a561278ea6891714dc245462f87364aba2a1c06d24d9126e29b8b1b06a645aa24cd0ad1d3512262138d0e835719640d542a5854a3dfc2ae9000854b156c2ac8f86845b08b479985311e7908b629a85331fed03b62d985508053199c391400d807e1222002c0291ac600148ed80ed001906ce9b0852f0fe503b63b19360801b0014076800d0cea1adc2e585d50a9e4d4a006c00526c200148ed83fd08160dcc09a80ed2c6a024400681b3045a468c048826d000a58d434e8257192108b61fe840b06e604d404881b31932468c34e82591b45003600291db07fa102c1b9813509b6024429780ed2c6a19e4006964b0d1a1a3c349822d193237546ef8dd91bc237946d184790d7249a410288871bc6195c3a088d0845b102c202868f0d260eac11685d10baa15fc6488cbb194232a41bf8559180d08b6349868f0e1a095402e8dab1b76067c3f941b39bba32b43a791a281db00148ed83fd08161eec9dc4029800a476c1fe840b005206cc07692430a8a494c1b940ed800a58d4076869b0a1a1262076c22d036603b435180052346476a116c1b30052001433a85cb0baa024c2a141b3800a19d48f08028835b1d0492a92010ea903b6014964d000a476c0299361035a14342e881b3026a03b20d9c3fd08161d8c1b941ad8a1a00149b080292c9a19d402985d10baa024c35b9299037203b68f2808e805300a400280ed035a06cc116964b0d56204c70e422d800a58d47038e0510261a4c6e182511b4d06ce0d6800501da00a40d98e0710261c420d9c50d000a) (ReplayFast.packedGroup 6 0x5664436492f9b0609346ce4651800a19543288d9883db24ec0f68d530e4e36da0f6c93b1aa624bc0f68df0927f458c49f494f84be091c6d7494d8ba21754959893f8b0623ca274c005081e0ff415b84e90c4124ee3dc8d6f126b097c495c0051a910b260028c91191a32cc65782c90e120a545a14903920617542e5854b000a35fc3cb82c91749246e2ea85cb0a962da43cb8903848e097464848ff800a36746c1824b1929215e0028d97052a389a2f2c0190bca17ec0668857080a0ff48e088bb223611a242bc0190a2e17940e685fb0bb2215c05b921f11d703ec89b83f508d1215e2f281cd09e213b460d891a8ea310dc20d85df03ba209c3a8949e8eaf0f1469a474f821a076230ec4f1183613b22f6c3210a2a471a240c019089e0a0c19e913128ea074c9f08757005a5414aae447f880e0fe41b743f180a634bc999932285db3df4732818d1e6106c651d81b080c70064031829285cb005491d41b1985e30dc2c88a3c80574cc40158e6f04a23f12015c26b04a6398200cc61d13a600ac0d88018858f0f3499c420385f60ed416b40898636119a00cc9b30112187400c87e4811318744e98511040602244b042038c3a274c16389e10406162c30c88c1222210e40448d3d03ea02fc1728481218904ee35d86e310ae23b2044c02b011204ec4e985b111fd04ee163813b07e2022430685ed005611fc4f086a71a220f0c4c5413b929a0bb4044c02b0c3a274c09d88eb1396354404488c1138e27848868cf529922662311c33d29550bb6668802b85da274c47f862305da274c172802a85db0bb41f8c58b11fd07de28a832103ed0bb600c89a31a5610e41f88979062a2154439886905da18621f8c31b07e2253449d8e2310e621a46c586188d4f177c66e91c3004d0fc600c83f11345192e28a861887e3192c09d85df137a24ec4f08c810b360fc2325c13b0bbe0b1c20d893b13c210e4abc898b0c96162c4d3464b8276278421c85f10836177c18d91ca8c8f47fc4614639882e18e2320d111221a186c4db93ae8c730f1423144fb879e52aa1f8c8ab19b90b2e9f1922d05964512163c0191345022630a858b135100ae286874e804f106c3534021817e0b1a00cc61d13a604ec04482e50032112419191bf004224fc4a740218bd602ec69384fb1bbd006601389630fbe0b9432386410c72120401580210032192c904850b29f2141c300850d0302022c1f8893512b6240c4e089ad029e020c71e43f193c218744e983f112a224ac4bd8983888a32c42ca93ea87e318744e98d3d011211fc1f888f5017634024b1c61d13a604ec0449105129e112c49fc089084a0b94320893f06460a0ca9b942491eb0c3422188f4804f18744e98d8d0276009c4a7c7df13b1009e1728089004e358c49fc61d13a61454a2489e10482260a1f8c61d13a634f428a83f1127e258c2ef824087e318744e98441018a07d488888c10a2a185c1f885df129d3636882808890930c7c4244d8b8a1a349a39ac4470e690f2e1e5919e9ae717c46de4241888657ea013c08905ca1904013844906460a0c6d99424804f00ac0108019004e09026b1c4490646454266dcfcb203e0b3478642c7858e3c5a257c10503b502260448cdb095e143430e89d3127625344bc85df27b602a4415880f27f934ae09d89e09a3710849cc473587964d1a044c61d19b6022439a8d1b0c0216dc47f4483888a32c2117c081062232e2044c5e91a86120c0108cdb0032022431c822f1a5648c2241c7b708fe120c3d5854a99c7449c4614917922e338c12d825f048e41ca671cdd504923c3a66cc2df19b1336e1ee80190c7208ac32087df0d6a008400c808d2461272e2f885ef13953366aaf88a6895f26cc30e89d30a2212ba4b8c449064e11d24b5c427114d251e32c89708f2f00146c68d8b0a62366239ac8ff0f6e251c32386390e6a1cc436c47358e6a172c2408021003211fc2798cdb19b2001423f87971b82362c14a896a8f2f0b946718659000a387c6c88dc90e1235f414a879699c700140108ce31b0609947d48c9499c7001412f826b1f52323266dc0051b9a365412f8e1c8e6b251c2e5847f19b61cd42798d6319c51cd632386390e6a1b626b1c5cb22ba138c6b94cdb88fe172c36184f319c60ff40108cdb250611a266dc47f0902363a66cc08d11c9251e17289468c43103c6b1461d85ca23fc240861d0c42483a47ec4b3099a3aca30ec8ff1bc218746e188fd1366120423f8cdb19b244d26f0c2e50e9d363e47289b28f4b3eb46c7905e85cb1e944e987dd05c9377e0108293226a0ff42078005056d3776812903304a239da6ead05d049a42826e1c5b511fd36ce1e8914c9b534dec9bf4d81887e28c23d2c2e50a320bb44d984af8042006404684ae8bfb10949cb42ed8a2226ca172c2e50bda0bb428682e50f4a1b0c2f180590bf934ee21b94fa85db23fc31182ec9a170c2c3d4c43508c90bb64e9813b05cb276432086470e0634ec685863909021ea42fd87a50a0a0bb417582e50db225841c689e08f53190432387031a76342c47f858b0db6274c3d489e09aeb53dc30c47a98a2a1864460910d0f51358e00282b89a8b11148a24d41aca2223a69dc5171a753366240847f19b1239647296329a771904323870303fe274c28688ff0b161b6c69d86189a7b17c42f989629a7723048868961277a)))) (q (q (ReplayFast.packedGroup 6 0xf740478e62926b083400b801f048e096c12e8e611f760f740474649841608348ee8649126a3eca516c20f042210945168a839506104a44ec42506521b5451641ed83da2272321c333057518ee321863b0d6935fe3ee8d778c8618ec1068017003e082c04686b519a935be2da892699ab3e8c66a8fc504963ec26b5cf571eb214c47a94d5fa3b2291268cc5911a31356e27b858487e70fcc6f34d57883e55e26a9c57f0b021da40a593a69aa3180cab54d499a9208341058fa71f76091c7e64d49841a082cafa8fb8871f0edc1c747259c6e38e43928e4301ce3b42339c6731cba3e6c0cc8f288ce719cc72881931ecd19ce0c7818d1d490bbe17a867305dd34f69408d629a5b195c0d64d2b89623aca694cdff03e5349e19e83cd06e5343e21b830928b23bfa686c5931a0f144430c4d05829e16541504d018db6141a230c2fd08c1334640880f2996f165430a4cb38c1232be88c95010e6d32a62f789e0938f14a40b985828047008c00e89c6994316546664c9d8be63bfa64cc41b01525294a154c95850602bc067809e99230f6c0df4c8d883632fc0134c818a9e36c42a548238352208c2314c7f829630de888861a985f50a40f94c1b8872326a37ac6fb0dea138a60bc38106fa41a25fdcf9906fe3e2a5e5c78f02de542a5e4c099009200625a5d11907ea079a328c63d079e0cf431f86330ca1294e18a93cf27b5003632f853300191af635e869709c5038e8068f0d01c639c251dc0ef220207724f0c5dd0c2927662fc87668bcb145c90281cd0bf6178c2d485b5038e17942ec90fb0a0a4b3407f845126051d9e2229111221a09fc3e780bf0db633c2205c40b07fa00141b7876693a717ccb0186128033006488d4489803212224e5c01920c9271e00c96209383006497b44ff803213fa4dec019211926de00c95c8936700648a149ad8032517a4d4c0192251269e00c937082cb00640b249a380324b124ccc0192b0d262e00c959e930b0064ac6497b8032544a4bcc0192929258e00c93a28def006437b496180323c524adc0191c05253600c8ece92370064a65490380324a8247fc019243d215e00c944c8f2700643c9479780324bd23c8c01914a51e3600c91b88eff00643c847378032343a38ec01918fd1ba600c877e8ce700646c9466380324ec2328c0191c21193600c86e88c4f00643c645d18032500a2d1c01922f1155600c940c8a9300648bd44e9803247ea271c0190c9900b600c802c875711e4aee4351809e4c9a0f6c1ed1cd212ac73341ed898a12e47f741c7838e07b449582631aad0b261db93a0838f07b46b787ab038e24ac4b08d56838f07b46b782c90e72071c3db87ab0f3e0d44002840b07fa0dc42e885cb0baa138c33380471ae2466c2bf854f2bd2168c27483ab29061522274c0470052001420783fd080a1374a4182bf28690eae27485d1080a17542bf840b0756172c31385548b47174420285cb0e721eac2ea87b70cce011c8cd854f2bd21e7c6b8857f08160d441d5800507fa0dc426d86272906152427485558aaa2f345e48593179515562aa8da32c8237922aac2491b760e0469444e39ade0b2439c81c703da1edc3d5835109c617542e5854b000a102c1fe837117d1138e3cb84e309d214c46f182491b7113a66ec82491b55138e6e982491b490d462e58693106e1c7435a866709e5071e6b782c90e7207b400283fd0b96102c2ea84e3193232343db8ca90f560dc465b835109d21a4c35a86670a96071c64e44e9800a323464c82491921138e0f680051a9209846ab42c99ade15543db81ed0cc61eac2e585d50592199c2a584e31b8a37444ad8c951b8214c42628bda89c700142d18c9904b63232164c0050592083427186510b463232271c20d29e90b2600c87c50f8e4914a58864d0d261ac427184e9126a53d4274840f080a1a4c17886b10592168e002825d04ce361a271c40f248a198c3d580050f8e0ff42e8963f0ce6168c15b84e30a0519ce207840505e200141fe82b90ce6256c48d890310ad19ce5f08b4b062623fa331c00507fa102c33145559ade07b400283fd08161554331c7ab06e115560f68d6f129a1edc03587ab0b9617543318667008e466c2aa854e8cc710141fe84750f5619cc2e587c30cc61f94395873709d5198e2ea85cb0a96354c6ad8d771ad610141fe84750a622f6c4c284ab1abe172c2e88627000a103c1fe840509f213dca5882f50cc60ae4af7494d83da10141fe84750ba2172c3e187b70f3e25343f285170c4d24fe1df95528ce71edc3d5893f00861e7c33987ab080a102c1d6894d0db210144ad83fd08ea00144b189611a91258e2ea85d10b06102c20283ad1bb234b46d18de50712157460b832117f525861a88d7692b700146df8d8306a237424a6c5d50ba2160c881871f0e6e140a49fc005127e361c6cc83531a0d24fe8f3835106aa343249ac6630b451b663498ef08ca3096c1238da28b471cac36c41ed92b624d46a9892b049a11cc3e181ed0e7a1f9430687a30f7624ac32887b9127e35346b58265191201b42a180911a0a062c96885a31ab524fe2e885d512c236ac4a69643127e38024b0c5d10baa12dc26184cf12c2253449f8ca0929b01b404881af25a22534b1c49619b4e36949698c908ca31ebc32841ed92b607b40028d4d049a35224adc7b91add254636e88d09277) (q (ReplayFast.packedGroup 6 0x463c3de87b3202e408426281950a621682340c0291ff21ef43d990171ab240821afc5431ce106e60dc835f01c606e47388fed0d2609841338fb728723f7a12ec25d1fd90d7e0dc8e711fda46ac12ecd791af609841338fb71fbe013c9968d3f05ba0d7c89641b980864b8a014c1b900a20974738802908d74b8c7e54029837211ac80c9293202e09747388681200208c4033868b2bd23e1c15286851fbe379c0148cdb012206d424f8fed111e0df4b284685837211ac80c82471f6e4d3c6f7468184ba39c46bc8d7b132611ac80c425d837211ac80c825d1f6e4d3c7f68d7904aa3f2c1a880731bd619ee1338fde84bb11ac80c807f04ba092c7ef8fcb24e637d232ac26b122a3f7a235c1b90caa3fb42358fb704ca093473885431f9511ae33a86b6837311ac80c81b91fda195613682571ce21c8c7e544b78cfe19ec80041b9896e1a147ef8d790caa3f2c0dc8e710d023edc02986751b3246f40398ee901b63c32340c6551f9612dc0dc8e7108d6099480c41b9808e06e48c34655896e11ac80c825924a639c225bc46b203235e425b8e710caa40043408fb70e9e09647e5468188d6406425b82651ce119ee340867b1f96407c03d89148cab12dc738846b203219541368fec8cab11ac80c867f1e7e405c25b8e71099e1a147ef8d7904ca3edc0299355204214d498d82591f0e3f2c03b8d98896f405c6fb8fb725a6400423590190cfe12dc32a86851fbe098c7f68df9111a237c357824d1f9647ac80f870b136a403426d901a9bf311ac80c867f008e1d0c9618f86896f011c2359019096e4c448004df7a02e11ac80c8df7096e37e26fbd0171bee37e6b0390009bef11ac80c867f0cea1a147ef91bd1dd2011c79f94832c5e02347868fcb00d6081451c8f869b7f09a46df4d8584be3eda342c6851f6e11ac12f90188d0b1a14738962f08d640641298fca8d0b11ac13590188ccf25b4479446b8cce3f7c2358f0d0d0a403426e80dd1dd11c8e02392e28d0b11ac3338fdf01ca3c32333c46b0cce35e46bd86850e46361473889932249361623586851bee1c8e3de8fed0e4639c46c286931bd309547e547238cce47842d980908d0b11ac78686671e7e35e46bd90171bd239c44c980470e46400480f847900c21a146fc84dd25c63ba47e5808d006e0254102806b1f0e0a9407b93149bf335ec6bc8993248137de03f80e29bd311ac786807f01c613746f44df58d2636140714deb9e1a505c6f4c0db1dd13676a0b943d0d2236148d2936088d73674008806900e639c47e58de91f6e09442354dbfa6823fb26cecd791bd63edc6df8fcb00a6379c7388df508d73f7c9968d3f282e3ba46bc82551fda03a46ce846b201937d66f58fb71bce39c46bc8dbf1be709447e54def849e3fb26f5cde91f9649cc7ef825d25a239c2157c2af1fd937a66f3824b1ce1379e03492d09bcb1ef47f64365898a0abe3de901683571ec481040938cfe093412b8fb71fda0114a2380932586406c8108f870a621d0c98c88870322459479f81ab06ca3ba415793169bc71e0c1a283ac8a47148c67d4de1864a45026efc015002206126ecc0f70702063c0ad4dd5a80a374e4558ca09ba30aec8ed84ee9b9b106c8e54dc98f1e530a6e2c41b10d621b488888270c3606440ed4979879e25e2205c7c508151d5e20b87568e9f00149ae47298bc21d3a1a8c00506a1122e01e848a896312e425844bf897e1ca26e1c3ff2ab537061dd950e910b244c4424dbf800a4d426ddc005264d271e30289c68047005401143cb888e0f2a665c3cf19951e4620087909b7300149974db78cd2555a310c3fd0c4136c636792ea870710ec1c14dafaa02512a1c2c7c1070936ae0e8936c90cf10744334979889e25e24e5c42b1395221634c88849383256c4e04da7856241026d2c417295d266622989989b47115477742ab800a0aaa6cec00526f11e361e7878c9b3300149a24c8b8b66322a6cbc3b52be136561ed95ba8f23103c3c84d938c0255426c8c4371a4134760e68a2d838e25b24eac28324fd267e6d68d2f1a2125fe68e8614913b0d0c0b0921a803f007c516899f12fe227418689d4933f28b44cf830312fd28b618d899f003e071c516431188ae104a00fc2fb003e0c426c7c3392b713636106820b0f7247726c5c4372b2646ea6c3d13f1f95360e20d84370be6311c23280df28a928b622483231459305e2f888f497f7106ca2e49878612261a4eec43924c125a62ef882c86230c6c18889688b5716ac9c6816927ea13e42c249958a2a57ea4c3cc9d018a44f24bac3d52a71257637094ac929f164c66649358f0e16b40b491cd125f541c9a545b18b62249a324c5f3239118ee20d95272a5118ae13f9547277911be24b814b0ac911362f887ce8423166c4f04021886a472a00fc01f07ea0084108820b07b20dc410687ab122d0a5614a844d17f63e52226c389182e417214ad0a5182e3e62010c01f0896257400f844d13ba007c224897f052a083400f85f9123a10c441981f508621f3c36d8020852b1f040e5801f088e10c44c389752b8e2652107c59f2a29007e14a801f0f72083a14ac01f07fa11d2107c20d0416083c4978dc8841f0834105862b129e364200fc63b08de25d400f820f0422104c1058d47052a353a31dc7df0416083431d8916803f083400b801f0c9224d47dc8d490496) (ReplayFast.packedGroup 6 0x1544027803f26ed024e2d2924705be024c3cf82df0b46024466a40938f3e16942a88493012501ee29085a500f64a62049c08d19a901ee2d19182807b1bcc0568601012601ec29085a505e6037c940803d2721037e17985a50f1e113c92382f5235e370c1fc840d081e038a056c5210b4a1804250963a80f70354067809301be168c2d2860101d21e3c056818d0b4a01ec2d181c5008a011c0df857d122e1e6cafb418d8f3a1e9c2a892d1005503a606a80cf0126037c2d185a50a421804923857f1b3e530c01e802d01d206bc07bc7b9005503a60e29607008e15443d591dc81cf3eb412d8fd281c70a2caac879713521acc3df40df838e039c17386010b4a038c3c7924707460e74290857f09f21284227809301be1f7c07b92bf01d22a0a07bd5590d66138c39586f881d34afc3df91a30cd61d644e0842e81cf169429080e30f1e0244300857f0942024c22786f305e2101c14589a90e921e44359802a81c71bcc30080ad01c6101420782f081c7180405680930b4a148407184f901225684b1d802b19da1acc37c84e281c71bcc30080ad0c0225b4366850281bf0734ace40ad8a421694940963b27a9024e379953b080610144b6407b8b46583c016405b8bd2152488b403f97ba240a01ed2811e0d00ce19182831b4500c61d283a308250026105802d051213a499a91b4800701ec049807b0006505ca1e84ee80071edc0278f3700f6024c7f8847701c639aca0b8ee30062400c01f84c5007a066c299900b0aa220f47e0887910fa21fc441820500b6201440b82551fca00cc004800301521fe406f8a23043e2832001d4171dc619a4001834904520a3c05640dfa82e0f6c1d084ee8127014c6ce407b81c639ac7e9809300f609447e0409381c639ac7e98d6104a23f046dd804b275900fe071803f1f8200f47e987b32a1900fe0718e6b04aa1ecc7f2403da82e49ccb0040338fce028c08b402980523fe40199019006a12b426384c3200239c480b803d1fbe00fcb038d86807b00cc80c80291ff200d42638e71095a400403784c301be405a01dc8cf238100d60148ff900664064329803b1ce200d41358fdf007a276c6bd8d79006640641358fdf04da3fb412c8fcb04ca3edc049901b0e0e407c32a82e1273e0044196839707364d0c8ca40938cde0ac4a1e8229002600441b1835d04860b6431e828d0c5e08f201ec033096e406201dc0332032039c7db82631fda00f401d8fcb006640640738fb704c63fb42a18f3f0126400433f80291ff221dc43c91df0e861fb47c340e7807658bc7e540df84be36fc0228fb68127024c7ef80df007611aa06fc033203201146c2409380763f2c47985570d3e50fc036820d00523fe401990190ca620dc16092811be23c341bd94c5007e405c0498f3f01be01147db82631fda458c7c3805f1035037e036820d230e00b40b783432791024e02195e9005a03ec2c1403f906e37c4a6282dd250223cc036820d006640642b992531fda0a5c1a1802d008a098c7db403da4a6405a01dc03b1f6e00cc80c82571fda094c7ef80291ff2581c92990010126405a01dc033049a4062019c0331ce200ec79f803d036a024201ec03d01be3eda01dc03b1f9600f47db803f04923fb201fc03f007a3edc0148ff90f7a405c006887f120214cc3d9902106aa18a201ec0e7202e1ef40198e7101ce405c99f8f8701d23cfc07b80291ff200f401f8fed031e126c0d540e9806639c40739017036e0242073c58b00763f2c0198e7101c640043458db7069200fc0148ff901ce01ac7c382a50b0a1d0c4438815251a3cfc9a78fed075e0df460340e78066581473840e39b6e4dbc334820b22061a4435a9511138100fe0198e7100523fe43db90170956400401f96071f6d00fe0198e7100523fe43db90170956400425e900d25ca3ba43488ced203600ec7e5824705323f7c99093110cca010c810822d1e7e0d5401f40df9fda00ec1248fca806700a47fc80e31fda0d9406f80331fbd037e01d8df2806700ec7e580e31fda00cc9a7824b1f6d00ce01d8fcb01ce00a47fc818d2036196479f803310f2477c1258fb7282e3ba406d8f0d01d2037c806418d81ce162c0718fed00763f2c0148ff9049609447db8fdf269e0ad439783a105623cfc774834906ce14cc0cd90210aa22c6c43f8817000602a450683d70669039e15780e3807637a206fc4f923ee400201dc0df1ce2039c7db819501ce3edc0c680df1ce2038c79f92590d021ef43d98f8710fe405c81080f7102e00ea073c0df1ce235e40cc8fdf01ce03847748f0d009601cc6dd419981be39c49398dea832b09847f6418d81be39c40718f3f033206347f692591f0d037e0718f3f0d2635e46dc8ef11f6e20dc77481951e1a06e406f900c837333b480d8299037203747ef41b980523fe4048932107aa19947f69021069e14dc01f4195906e3ba40148ff91af236e47db865f0d26038c79f927312263f7c80f80eb201a13e467690012036251c46484ab11d2405c8cb87b109164082071c1950aae038c0dc8e7081c709746bc807f06be3edc1a8807301c50d7e13087b91fd909761af8e710d26097480b86851f6e4d3ca1c867b1fd91a161308de484bb0d7c73881950aae23cc34982a524b20974a31435f832a155c0dcd2b12206405caf482a4832b06e41af80291ff249647c3868110fe))) (q (ReplayFast.packedGroup 6 0x2e5a127d095213241a483d8f5b21361c3c384830704ce096c29a908b20363a3c1799030848f013c1be87ab0f721edc34786930d1a19e424a82471ec2429485a90b90a6a092412a931b20723a7c7cc8db726de01140358429011e0dcc69383ff181611d48a88233077a2e5a123c30704a2093c1238eb11ee2435486d90dd208a14d43878709219a406c179d5ff09b60bcc2a88ba4892b0df4033804f0f561ee43db868f0d261a3434886330cf212542718251048e152c7b48ea721a240fc869870f0e1236dc3a090cb219e0d243fb84db2179152e1839255110e45942a58ead1d5e3934387870916363a9475584db20a1152e2ac855b0a96410caff8fa91e46037477c454ba4aa221c8b2854b011e062c3f9852f0a6a14c48cd8f628a9700bc41e854a8ab701a403582f30b0a2e9a2a5c045008e40ea271c0671eba427c851853524aa138c3f98887052a062cae9916500d62c6c047804721391256027837d0f561ee43db868d0cf2092412a824f06fe302c24a84e3206a36dc9b7833d2c21138e033855924aa222c44788b7107e58a43bc82350e821b8485b44959d3a3a64725821d8a6a0d4c10e404f86fa1eac3dc87b70d1e1a4c33c854b009e019c2ad849504aa093c1bf8c0b075e57a474e84e31d31168e4409254892b156c1be804f0a961eac3dc87b70d261a3424a8fcd00ce09441238ea71d5a3abc6ee92550e1e1c243a085d1110e3a94755834923fa136cb159050892b156c027854b06fa1ee43db868f0d261a3434895e9075e302c11984951f39156e027854b06fa1ee43db868f0d261a3434885a3214a435418382511d6257a4314855b1f3d168e347869304aa093c74f95e9075e0a54605404f8a960df43dc87b70d1e1a4c3468691009e4254834907b060e099c74786292bd2156c7c9404f8a960df43d587b90f6e1a3c349868d0d2218cc33c864d009e57a41d78c0b052a0e041838f91092b1564314404f8b4612547428e8d1cfa156412d870f0e1239cc7418e89009e136c15a862720a238d432d803925fe0f04000449580ba1254133906720c6067c3f9852f0a624d8434e464da0ba41c483c9077060e1564387870920de41d43148e7f24d2221c26d91651ab24142314d5e900861614a4182f3174d12561309029033e12522d1d0772132424484b85a31d1601740cf87f30a5e14c49b090808b9b08141258ead1d5e1d0432e89510ee9152e3dc868f0d2618cc2a594410b9a18a4af483af1816193401a83891ef919361248f888c7b18f4753824b207d18f612482551cf11736319854b28821ee42e686298f7218a2317c8871116234445b89668c531a4ca7046278a5e14c48cd8e80892b017413087f3205e14bc2988495204d173634786932bd20ebc60580351f760e047bc454b86fa1eac3dc87b70d1e1a4c346854b0b991796868824920a517360148fc7202640747f5806724aa1d041bf869b1115168e83b8e8b04c240b22a5c6930d1a152c2d185cd2a56317a2e8c04f1a7d1736348868d0d621a4c2a587c90a861f922d1c6b10665152e3ec8d6318be1b845d5437d8d261a447df837d0d221ee412a8fe286fb1a441be8e688a930ffc8a3437d8f721a3c34986910a92152c1d78c0b1fc60df47bf455585f206fc9148a148a971eac3dc95e900d6152c1ba936f043e02322a5c06b2bd21eac3dc868f0d2236dc968854b0492413c8268f472c4e411a2a5d0c721923d9481e83552175152634886930d1e1ee43d5906d210a421c2a495e900d63d54b1392d120f91526348868f0d26421c8368f8f075e0e0460545438bf6145c28144e38ab24a1492a44b780ce35048fb449b8a2a4fb2249c493093627ac0898a428937042c0878ab289272a54510810d17b50d561aa9468803f007c659448b803e2f22244c01f0d79120600f86f488d7007c328440f803e32ba1d2c01f0bc90e8600f84808033007c00c439b803e12221ccc01f13950e5e00f89c086cf007c4de4365803e26da1b1c01f13590d7e00f89a886bb007c4d34165803e05921a8c01f13450cb600f899885eb007c4c542e7803e2612171c01f12f50b7600f897885b7007c4b142c1803e1bda157c01f12c10a9600f895a8533007c4a64297803e246a147c01f12050a3600f88fe8517007c42b426b803e1e32132c01f0efd097e00f873684bb007c3744259803e198a129c01f0c99093600f86268487007c2e8422d803e168a106c01f0aa906de00f8548819f007c271402d805a007e067801f036d033e0678d8c841707840f183f50373171c8e041b7819e35220dac41713b906be3c3934a8357110c88f41999f4a3cbc1aa8fdc832b472488990fc831b105c6c5413d8e723352074c4431329038e37794b8807f443488885f9007e07ca067cd7f1aee033c4e740df88524b02067c73d0e7208341058f010a2226ba049d1ed0bb1016e888910d148a00fe9d48cf6807b065c0c98e6c802f1804aa8803d05be035401f805b002e02346a68c89049624aa02dc017041602344b68d471a96092c643403f807a02b401f805b135100fe01e803f00b71ccc37c403f819e035402d803d05c60b6c19283270b4a02b42908601007e1e3c9238175005a3b9c028813d0a9610bc2e585cd08260e641a287bf0d66138a03dcd2f009e154201fc5a5007a07fc06780d5064a02b4300807b248e1e0427180930cea) (q (ReplayFast.packedGroup 6 0x32b44c7455b88ee11e47f785451ff91566271847908fa17bc2b288a9112611dc2aacf2113611536292828c8a97350c4c4453f836e49e20cfc27b033d14d6213844b081d138e15689d084970ab44e8824b0a6a14bc2ab84e28a6b17742fa87c10a6711f423d92fa89c70ab42db8d6489b7112c0dc8c528497092c156847d08f227444ef895f0bde278446088a30aca052c928424b855a11f423d81cb0bee053c12588ad0ffa20ec0f983ef113617744e8419b88fa11e40cd44d1829e1f2a156c7e1055a268225bc0831045127648585012c250fce908852103a607441d5816d09464e421d5c22d005a123c2a6414982ae46ec0a48564855b1f74156437d8aba33da156c927055a35bc2c585a909390ab61be8d6f124e178c0e785fb038e17641d2858b064216bc1f9851307560ab449443f3896e26921d5c58b0a2e178c04183ab0142463466b853f1cd500362f181cf0bf6338406b8cf1001a1bfc7af8577038e17621becd6f135624cc1be8959124e16bc1d283f286fb249c2c585a906fa26fa1f9c9b907e6167449944b7928609bc498419b8336158a24ec939138a0df44af43f387e6252224ad33d0a750fce499826f13710eae041847708f203d4268889110190df62fb824b02924dfa1aac11f02c90c1e3e0847d08f617d444b8cf485e7106c1e2929f1b110ab64dd826f127109de0a88da484df11dc23e85e1021a1aaca944267820a043c6f6898884b70cf49ba425190ea34ea127c21504dd092e23e8479029e1592123c605272106a604083c70351087619e83cf277e09349a34213860a2e82102c61910224ff20d9c4390f8209ec20c83f2835b0a0c1fb834305723784025802c833f10ec1198305059d066e23d847d1129046e28b88d88193173c14685092312139437d8f5e812b3f9c1c08f82811f01d48d0405d8be217cc59440198c1217ac146805d080a0ff48e0801908d101760e688eb0bb1013e2cd8c84806b10644ee400d8a2e1412005c18917bd000634786930d1a1a4431986790f6e1ee43d5837d08f2013c0478001001a002c83890d51ed2434410287410c5a42f401a824f0c7900d68ed881326c20d24867852f0cae1ae4995400b8f6e1ee43d5800d0d1e1a4c34686910c6600d484890951eae1d04b13835320fe0174a0b91db1a5e204c9b08eed055a423c29780372756195c35c8755181623ec48283c107561fec005811a80bb40a4130824f1d0900d63db87b90f560034347868d0cf2092401a863d20ae3d242f2962706fe41246f38f11059a12da01ac2550f6e1ee43d5800d0d1e01747648e532c4e0dfc75b8035181501763d587b90f6e1a4c3468db726de011415182ad29064eac1b98c0b07fe08cc0d9400d8d1e1a4c84990d321ee092412a837f20aa01747634001811e013c1be84790f561ee43db868f0d261a3434886330cf200040cf81ad20f2437486c80670ab24954443888b22ca22dc04a9043001a173412790c0812b019c92a888911de201c35194171df20254757819b0fe614bc2999361218102561098067040a0bec03f8045288e09dca4190d710823c8c35c9111059a28e404a80c9148a1b920d6c001011e013c3d587b90f6e1a3c349868d035a426c87c824904aa416c7658db726de011415182ad29060dcc79283ff059a06ce9948554835b1ee43d5804f011e00040cf837d0d261a3433c81ad1f9100d68ed80351a5d06b62ac819d00ce09241bf91f50fe621ec445888f0a5e22dc41f8779046a1b8482c936121d5067e34786931ede3d647ba824904aa0dfc7a58e5500bb302c6db936f006b0ab49d54001811e013c1be87ab0f721edc34786930d1a1a443198679006a0004127805d1ea23dc4726806704963d0c8ed881326c20d247b5852f1a59017602e8f5b04aa395a02ec1ad1c920174130819f03663d020d6c0670ab21d041bf85a2800300d4047804f06fa11e43d587b90f6e1a3c349868d0cf215440008f2d040a019c0d68f711eda3d8c2ac874124aa196c31741ad8d1e09240d685311e8a3dcc6db936f06fe0ab49d58c0a835b0924033868f048e2f6c6db83c70fe63d32000c1ad1ea235ac7ad8f531c92196c0cf8000835b019c10e8531035a09447b88e4d24aa49346ac425180ce09541e387f31cad087672782551ec506b6033821d04aa395c0d68e4e843b3dc47b181ad8cb606b201ac37d006a0872123c3750d261a349b7804505460ab4a4193ab06e6302c1ff823305f22e9210ec37d043a019c29a804f0f561ee43db868f0d1a1a443198247049e09443f9819b1cc909463478028849f379c023919b200e4a62123c067048e4954443916516363f82123c62d2185087629a837d0f721a3c349821d20f61d04123906b0cb61fdc1aa8001069240940cd8db71cfd091e349868f20f6156433c853526363e34123888b231e4a242d08e7f03164ada123c68d0d2641dc33c849d24d639fc6f38f12843b0df401ac21d0d1e00d2047c04f06fa1eac3dc87b70d1e1a4c3468691048e093c047906720c6417410e8f4e811f0c741898307011e41c483c8f5120ee14d4387870920de41d412884db0aa109466128ba51ac62da2047c307063a093c12d826704a2023c746821d1c91094684890931eae1c3c38496272112423c26d907e811f15642ad808f1e820874817408f9b6e4dbc0228429011e0dcc1ff91512296) (ReplayFast.packedGroup 6 0xc3e19183d90d950c1e419891d19ee29143b4826f82961cd2134c3ef2695052618389df04d209bc1cd878726961f544eb8149061e268420d87011a1626021cdc269061e138c4e285ef13421f544eb839b086a553c4c0439b82920c3c4d0841b09c6177c2f6426f873624e443688270292138c31790ff020a09bc43988690bbe32846c489c50a4216944c48763253109be1cd830f1272268413789ba873721cc434839b07c90fbe28084e487cb09a422c814909c626ecaed893513890e6e13483e510e621a40a484e3138a253c4d8426984d2257a187c7d907f909a60a484e30bbe17cc1fe84150ab218541f788c111860a848888827029609a44d0830f1272053c6c491c9138a26244cb87950e690c3e0a484e30bbe10542ac830f0b6635a2134c14909c6177c20a855907ce17cc30a83ef118e224c23b84790736472c4d8847b00fe09a4269447b8292138c2ef84150ab20c3c1f385f30c2a230c41381db020a0fbc150814b0736063c49c83b52acd0c3e0a484e30bbe10542ac83e70be60fbc31791cb08f60c3c4bb447b8292138c2ef84150ab20f9c2f986151186209c0ed8105137612544c4889f08fa11dc29c874b0c5e0e6c9cc89390852349c1de8996882b10542b184e2882b10541f783e707fa138c2f981490bbe15542f68626882b0ff427185f30292177c0e4847d08f6171441d8629082a18f48dd89970f121d7c3ac82e68c7b05240e4847b08fa138c2ef85f30b8a20ec1fe89c50c5e186c0a58d508c5f15541fe46298292072427185f30bbe11ec23e85c5105e0ff408290ff0aa910562c584e3253226c4290859313890ff64ef83078292072423d847d09c6177c2f887c1060e158c97d43078c5e0ff41ee84150c5220bc0a484e30bbe076c08283070c7a257a183c3fd0c5e052427185df08fa11ec3e081c90be24bec2c58d1f037e27140b38307132d18f6314882f0292138c2ef81db020a0ff42f8847d08f650043e081c925f6162c4198d5e882b18bc1fe83dd0292138c2ef847d08f61f040e485f125f6162ca00891d07c2105420f87cd13121da46478d110ec6468c9c589970fbe0c1c6b892c713890ff649c84e30292177c23e847b0f8207242f883fd25f518be27185f10292177c23e847b2802230c30b862f09c617c40a485df08fa11eca0088c30c2e18a4417886d083610e487880eb08c918be288899a8c5b1d8c65d46298292138c2ef81c908fa11ec3e085f10b891256271814927ca044c41488a10929189e3ea89d68bcb1e2c3c080ce84df138c0a4859b04dd174629095aa8b4f1e3c39a455b8836055c2fb8d2887e7169c12f43e582d23542156c48d091e12042a682992a9a4d2a12fc5e707e5091e22586050ab623da0a4c2ad029227420efc1df07ca122c12f8075048d173630282430401168e49784e4829305244a541e5894616820a4c1e50ac605222d0c0b1016e00b22b1c9bb0b3226c20f2c14903ca24e41fec59f136107960e681e507fa26c42c9896d1389101624e857e813302640de94b3008200b21f2c6050a4217a40e69119080a1762133c27b0355006606680188293052413389c485bf0c548e5426787ca0b7c271894b127217c41338d1d1375099e2f582670ac5125623b847d0bba14ea1f2c3e505be138c4a58149138a1684095811f092a257c0b482e2892b168409781050be21f040e584951375168696c89a087cb0b7c27185f10f82252c0a489c50b42168c4dd85dd07ca0e6c4af83b528ad168e2d394791b36350c8bf8f391a4626247d787af069e3f9a2d0c5f1020a04bc4dd856388ee11f42ee88db13c1156e24591c085bf252c0a489df05be15522acc47d08f6072c2f992fa8aab1f644d042df855a11dc23e89d1138a1e1c3ea89d70c960c840fb88c1118623341da911110a2227c43a82df12be4d2c36d8d1d24fa26ec4c085dd0a76582c08280bf28ae331449c90fd132d0b7e156855913a1092e0b485ad025a32420cdc52902e6049497441499296092c2aa819b22fe34cc27185ef134225dc20c8149132e0b7c4d092d51a1e260216fc5ef0292265c8bf89771a66268418a8419086e17ac4ef8d0f08ca260443588730b660f5422782d710d200fca55861905be0b8411b83430a1a552c97983aa8aab066c4af812f03ca56a42aa419b89c617bc0cd895f13764c2c2ee9105131225dc20e94c9132e156c4d083152c39156ead4853388960a5a0cdc4e30bde26ec0a4819b132d052623e84790291066e2ee81cb0bde14cc3b4819b0f821e244ef45338bba072c2f785330f82277c30a88c12222156664e927d130114ce2ee85ef0a6515569e983f701624e6c1a8802d07ea16cca5981f88a97115414581f8892b11dc23e847b0bba125226dc3d507db0cd416b424b849624e21f2c47d08f6072c97d424b8ab2053c125893d02a2250422894ce873711f423d861507da23041f383e51131092e27185590496053c0a8839b0ab6052c26d89550aaa263a26dc4db0a95156e0a58953131a1556228930e89b70f140fb89d708ee11e43ea84da8a9b153467d44db93be10e431c8871112615521f6c47d08f625fc1f683ef25f50e6e213814f02960e6c23485e909b625521cdc14b029e0e6c2138139009225540f3844b03710e6e0a5814f02a20e6c628895e8737052c2ad839b2b6225522adc14b003a01d4039855b028a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcd43e843b198da30e4637851516ee0ec4565862f0bbe329c5968c99017e10cc9fb8c18876331b461c8c6f0d9a2ee428a841903fe2cb42f98d3b2bf2445443588730bba02fc888886918c2186c325812f0e0249f4303850b0296162c3d183b103811b3621a94fb10d621b48888827193a1b2e9fc8b2d082a2b2a1c8c391123d19360ff89d9165917162e28d6f019118f620f81dc8b8b18f43ef8c3918da441456585df083619342e28c708c9b1f5431ecc6d0c9a441436586cd165a1f6431e46cd83fe1b2e6368c6f0c9a441456585df0a2a1b2c5dc464d98da31bc28a8c390d9a19348828acb0bbe106c4ee954f18e11b366368c6f18721454366864d965a311c32646cd98de30e428a8bb9086a4414565841b08ca21cc43486190b16177c1208c710f862fec0828609039e1b345f6811318c2154429186e58ebe195624086548d9b30e45dc80c9043a0f6c60c88d506665142365c2410fb231c235ecb2309fd1ade09981be8d5f152c2e7811f25c11aae21695c28aa31544156c7c30c1633ec292852308b20ab2351c5a122bd1a7e05785c902ca0d44081469d884a1a6e1ee89708d271f0c93e86070e8a1762347c32311cd18c642286308d1b198c31844158c1256a42f58019259a10545a5421d8852073c19e816708a24fdca44836704391a2e8ed84f28d0b49749fc467b88960a5c09580b52c5903260ca80c90cf61a0618d8c388cf31f8461c40c98cf230e40ca8a5501922cb43408c710bf21d9c4358e228d031f5c0ca40c983fe06543ee80c9032a14e43eb8c7081931a145dc81950fba10d452a8c6f074a2b2c20d846510da21c4413880f0ffe54a463080c918e21b8423b85b921e2028463c86c318aa144c38940c98192028434046858cf230e2340c40f18a919ee18f867a8cff0c145dc467b8fc631ba33cc7e1032919d63e291a688f711ec8cd414982921fe2335c1490fdd003e0a4800e8c630524318466582922342331c1490fe919760a487ea8cb30a141ae453f8106536a27fcc790cda4632207c08311f103262ff81cf0f8633ec2928517231a123c0644195832a31b200fc42d003d0fbe19289d4836f0a2caa5419589fe0fbc0ca8a55187214fc63781b718e2553c0ca84ff14aa0fbc61c853f18de06dc63884590c160c8432c842d1c4621cc434864b081e545a32cc3ef18722ee421a819509fe14fc637832114aa19745bb46558f324d2a0dbc3210a2a17c432c8bb908aa035c670866316ee0a0c64a86550bba3184a409193036e2fb403b8417078a0be436d8eea8cab17c432a86168cc710e4190865d90aa21cc43485550c9519662f884770482177420b841918c22fb48c98b768a7f30e452a865d0a7e196232fc315006914fe21c85f106121824af68b7710aa21ac439910d10d21f3c10886db18c24f7406980cd003202dc29f4655919a21d471144ff87de06540e78a5518722b2c2ef841b0caa31bc28a832113ba56546388bed0f86182c22c92511216540405f88d716ee10a427f8bb90506032c1358ddf136513fe28a83210bbe106c4ee8c71121602fc46b8b7708b2182c3e18a552b2a2fb421a945d021a31843b185e709fe0f3c6d746558caa19763ea8c708cab195432cd49d177119562ef841b061217162e289dc8ca70ce49c743ef87de31b22acd15f1176481c058835d0a950abea8182ae87df1f640ca8c710fbe31bc1f781ff177114d65f6842716ee305410a85591f490fbe28a84432bf6177c2ee8609159614d4630424f8bbe2b2a0cac19518d908be1df937c832b08bc32a8a55165a30e42f9824f07de31bc190819525aa30621f7c7c3086e17cc52a83ef16ee0a0c1928ce5017e07d4888886b0c72194c5f6846308520ed41df83a118310fbe21b85f3062a21541f7886a849f2cb4117865518e21f9461c8a55049e2ddc1928653050610dc49f8c19089e1f4432bc31b26cd093e61c84370be6295420c8315127e215460c886b10da21c44399111221a209c4218869148a09fc4be93bd27f208440a580bf0ed21b6c5658c612292350c1188bed01020f241274655965a30e45dc85f3086e3274888886b01d62ddc6878653883619368828aca81d70c2442a40dd8ea2360c06e80eb2bc5158e1b08b2d18722ee46388d0f0a72106c20c8acb2bda2dda117c22f18d915662398fa6845f1f6452a85630fbe112411783230ab231c2117c563165a1f7c117864c8ca3443467b8769222229140a583af046e52ac1a185a0845f109c3ef85f318de31c45bb8515088a08bc05f86511012203c888910d118e2914a5f93bd19ee08440a58c190db61da463088bb2a96481c8a48237005919469fe80a122bd1936317863d959631bc63885df0a2a328a317c5f30c532b2c637849b16ed158e3ef85628c4f210c13a45c58a2231522b1ca55165a2ee463785f30a2a03142208081060a32e22acc28314aa2cb463787d10a2a230430c85558b3e315229ccb2d1772538c637423da78608f403b8c5089c71da4269c73526ae0f2a24ad10d1c1d06b612c81ac837353fc89593bb025a1724057835103720ffc081816488fb534c8e4447b802a14b223cc3db28fd11de21c830b221236f220ac0b106a10ff61858435238d0fbe8888c9f01c50e1e22287c103964444886838710c501ee113936500f50f96141844f22620e3476e8621047209621cdc7690e69) (ReplayFast.packedGroup 6 0x484c0a3948309b113762818cd70901136630081c50f460ccc2bf93ad0b921f9427e868b0fa60fd415b449980fa585a1bfc6010a1614141bf87e486d3071c306806d02d205b42bb8369011a1804022807d0172585c19991d105260aec26f85d886d305a40b6816306d202d416680b309f20a3c19993ac86d301f405c961706d10db63c387e481c3304c3da8b2880fb4f443f2407396421ed4606406d9f6a01f488284d90f761eb43db87950052155c3e4837b0ef22434446890f250e180498086fb08a64fecab4836d1bc60ebc1d683430e4615a4036850109fa01cc2c492130b9213c2036c1430c02155c1668057094601b42828333116a13740708f3500ca3c9a070c493198e12646ec8efd01c239621b6c7bb0f5a1edc30093010df615ac0be81750c861c8c2b4923f005a0b3405984fd06da13ba321c3452af915a637d84810e461244111867689b31e5430093010df613642c185850e66149c29484a309ee14042408723059a124427544d98c024c043ca93fb2ad205f40ba837f09b2140490995a10afe12042e48cd689b30b3405c80912c010dfe27b84fd0f1a0b3634080b3005901f69e88787220a050c300960d0f2e0dfc16686b909b215a403e80bf29ce13f43e987bb08621d545008aff160e0eec176423fa6c219b415f407d8c02050c26c87870b1214a429393d127be1bec3918643016602e40168091047e01f2321c5c9298e190a2b4c505230a1e6a26cd3d10f0e1f0c30091730942128c2b4879b09f213dc3e98db10f6e1eb41ff8403020619fc2b684d90e46033c270867704461a023cdcfc10f6e1eec80282571fc91ae6166910502861e5c1bf93d10f861804a16923d0ae615ac91f85050d7217646818d5d190e1edc24984bb1ad91ae691e923f285a13841b4c33311690b3688281430f2e0dfc3c3802927a21f2430085570f36160c2c2852722e61284391879d0efe3e0c8018fc3202213e427b83890d123c2480987790d720b341b489068f3b45cc0a184931e6e3c9c79684f909ee0e2477d8f3b059a2e223cdc79727a21e1c3e181430c0250b491e879b1e12400c79c84930f3a15fc07f817f00d639b40f680db09ba3b923cecd6700f213d404584e11cda036c772479ba47a4f44a16814b0f2e58343c380290f861f240a185570efe124c79b8efb0f363cd40309255111622dc3bc87b5163d1e6e681807909ea022c2708e4701b63b521bfc78700524f4448588d5019a4d2c24e925104861e342c587b70f5a1eec1bf47978a22145462d437f89fa02fc7e08f37200a402c7f2826d06a60dfc3848b81179e0c2c5e3478d81721bec3c386012b4215fc24087230922529a3bfc5990b3e293a3b3c28705790c463e1828306211d463a894808eab17ccaf04751839a17ac05d861c8e9f0c241908a188e93244c1d9474388722304466884f259d1cde048802484b70f3c12d47338b924cda395c221289e51921d9c33d07651c8e36b86cf019d1a06340802c8d174e54345470b887218e2384ccd10c311c1e3d687bb06e51bfe00294dc8df3100411094650def0ccc15b46f5a7b212fc69890de8de3110ca4c46ef8b322eaa374c7e528ce101cb11847e8d9b0a34294929d1c5d1b2e250878b0b091a6e30c881101e917962cc861886bf14841af85e50d1b1234abf468189d2027a33fc5272afa160a33cc3c90111199618d8cbc8a7305bc16342c9882e0b2205ac16d0a7102be05780b48cbb09641cb86b32609193e30b85d1118119365f4859917c518be6198599185118a621c85f1082e0c6c8e345db8a42179c64545c5894616122b1c6f124c914e60b1802c8a6b058c08f81be82cb4fcc1ff93f502d203340b2835527910ec62f88d730a1e455c3084387838606fc0219482828b17cc4018c9c803b00740088144870b20840d4429f803a129a10cc84b082e10d413d92bb2b3102d605a802c842f085c10c868c84e3337c285415b82b6207400741a5821e0692064c3cf2671029e04083c7034d00d601a80a701922ddc18c87df18dd032606480a7006a19fc212869b063e31ba053c681006900ee0af811f007500d605387dd0069029e01a86790b8a2ddc1388acb084200d405380c884e300d43f0827084fb09ec37080c5035509c661c85c516ee032401a93cd17da1074053cc6f014e31c421c94fb10d619346378bb90a7209ec3709385070a3062053c7d7006b00d43ef8c6d0b8a029c63885f10c5200d406485c516ee31b463780a718e209c45dc8d3318c2177422485f10a2a185c46083dd03fe2cb49858535109e3064328915e84e317c4370827b1ae606ac48e80c5104e1b2a053c7d9006b31b42e28b77019230e401a87d518e210e442a886d104e4fe456583b118da10e442a886b22225274596827f017e17c488687cf0db6146428395510182186c02f814b058621b441393f915964ebc34188711086212c38284191386086c0538c188437113c1ea803f1bc61944a3b9492814f213c0a9876d070e0e2413e86e311da199432e80a704360a7c3278270876310542b140358b8a2ddc61c841918da03246378515076231c42f88439006a11dc31494fb0bb617745dc886b10e631840ff911110d204bc596861b0c96052c2c58c6f187217145bb843929f621c440780c90c5e0284ac580f48c5f17145bb8c3918de07fc596843929f621ac0f483f507f2)) (q (ReplayFast.packedGroup 6 0x5a40b68503200e1cc439e94f08ce35444338865d04421d842489009053119c636583968c9b1d94346408b8a4215fc03c924680fb01f4001876301161694a8885212afe123405683968117022c03e83698b4a000c3b18521085218342ed9299117a071c094836d0fca180c6a8857f00f213a4016918303a600c44e4408b80fa000c1b4808a8a8318140e785a50ec6148494c957f038e15021b4d511015a0e5c1108dad0e6d022e03e860d0fca18142d2852106d101f604580032a2201f4369832504a636c406786b12aed01f6045860d00f915f621c8433161103762cc864a811715f404585df01ba106c33b87d50ce212ec57a84390c9919c633b886d104e1b54001808b0faa146433846778afa022c2ef80dd083619dc25d8af28cef022c2ef80dd0afa21ac886867715e62cd46b98b368cef022c436882721fe04142ef90f1014203742be80030f0e180ca888429066619dc3e98db107fe100437c80cf0e0e0adc25086cb043e4d842858071163e02340f646778df6120439193808afb15f4376867689df121427746778afa000c12d87d5172a1936001808b08361b5428c8671104e1932338c5df0852183487890ff0142041427793610dd11936436864386361192308c32113b915f61c48fb48a57145460b44f18a2a319a1c4c52b0005022e2be8003220a022c1c488c109e21804a8885190faa184436983250de60e5c35893068c2344348888a61098e190a278c3890c1a01f454643899182444464e8a6c8117000c12d86052a222304886910503fe14ac56a8b950be21f3c4be86db0ed2184456893dd01ce034c25084f10712022c012452baa221e1c485934b019a13f437d84810e461d84928852b0485190e5378c9d151d184656a8d73151915f6882960d220a15f417a85e58a222aea17ac6170c3217cc17a457da20a15f455d8ac515aa14442f886108afb44143ea8787121615f49a5864b0a02162c906878d051915c655e8571158d15f655c8ac30ae314442f244bb86121ea2249c5210b4a502a1afc5df01b90bd6534859914cd09a62ef8aae848b16949da85a50f160d7a0dac48f02b302e4277413f97ee31ac9f28ad4827b52a415d41198ae209a2073c5190a05022664293e480db166462f400380da180488280030a42169405685e70daa1464a3681c7091e123412f84df027e0e5c3ac9298800701b4882813d02b216b428c960d0faa18040018b171852144480186170b32230458685771869000e2d6960d0faa09140018511163e037455d40038be214642d6960d0c02400c08c86170db623342818875036a022439c800301ce3f92122c51918be1444801859918d50566036813d0b5a05a417a84a307121e3c3b486ed220a58340ac85f1048a30a428886170de2325a1c4c6d502d216b46cf87330ad602e45c64245a20a01b409e81590be2146436a82452c1a0e242888617036a233460d88750ed202242494389887216b40b482f50a321b5412286ed225e0e242498769275e2494b0a9222892705a42d692370e661efc293867109d50e2625185ad02d21b2c1da87a31dd648dc6cf86db0a4e4bcc278856a86a7144462641b582321b6c326930705f606d20acc7d50b5a05a462f851105ea146463585990c32233443a815885eb146436a86010a0a4a9c71780d3019a1c9c2948493005909162d681690d961e7c35992370a4e0e5a0acc1690b5a3e8437681eb0faa05641ea87a3011245cc60190f5071242220acc5ad0316155c865815921ea1e7c12290f282b30e043bc881f02b1091686584a30f1e091412b908881130ed4044413d80da4414b0687d50c0204f42c587b70f5a1eec17a851909760d4c28c85f10c2a2304888910d098e2c5421c857d243a45122bec5f10c2a233443a85190872451436d8509260e0bec1928da708ce539c6f88d9686a7050c62f85111e6e402c7f28f81031e0d4c51444bb8a3218042b985050a0601c437987272426539c9d642f5827a1e84882814300da180436a851905ea141495380d3019a1c9c2498243204600b2249c0b91ba10bd63d086010ae6128425191c103f60ffc066867f279213c4016413da20a01b43ea8601027a146425d8a370efe317c249822305ea15de888910d098f09fc45993bc85eb209487f8aba84472c642cd89f6827b050c300813d05ea1e043c583970a32088c8e081fb07fe034c9e4856b01725642111c5190f021e2c1cb860102e605e42be856b0a06088c2488dda827b271c09e82e302f215aa09ec5190daa4fec376860101722e3427785c926c2011c2bf82bb22e604f225dc1431e72400c2888492880b297c1bcc59f18bd01b6306860100da12ec2d29105038e101412f81c70b4a1484300860d0fca0de44b685e70812100c64095590fa61d7c24044bb9aa21f92202c5a50a421f941b4c787080901b603685ad06d112b625d84c7095a330a263cfff098e39a225dcfef1fea12ec733456b851a0b32278c723017213e428084ef1b62124406744998172180439985830932149c2488723019e13c427b8db086d301b4306836909b1137e0e88b7889b30db42c286cb0c020db42c185270e46175c3998d9f0946071c26c82cd051e13e4366921309e113661b686cb0c0202e41bf84998e66160c27985270e450dfe023805103790da6306910500da05a40b6816306d20dfc8c08499051e) (q (ReplayFast.packedGroup 6 0x71c0008283061e0c8c224802b07ba0114018807300a6017427e8601284a58ec07bc5d7099d01ce141878f02de367c0e0828f009256b202ec003000244143ef81c7005610941918449008a00c402983dd0c021e5cad0805d05d653b202ec3231ac61e94743866905b5014e2808d3c808b0a0ca91808d008a443a018d1bf07ba1124191830f050600c427b86011796097c5a095d102da0702018c8e307ba1124191872500621e3c5e5816f1b3e50fc0e08049235900c6471844906460a0c5a0928102da4f2a015c00300021124191830f05061094048802b08ea54dc3d181ff006203dc175928129d900c627c860101fa175c2bf402ba37e238c34c914d07a61e8c8d7811c8003071c00187df220a1f6402e80bf0056347c1ee897529d24edc3008797006213e412f960d00a63a1c3cf85690afe161409e814b19d607c40398001010a160a000c001163901ceb0684e115e5014e0e38d1f0c02097ca7496172b7e109423683872b6e0714a70918112de1bfc0a3403192ea4edc7f28e6b04aa3f02015c05d00061094048803100a613e401580730b0a1e7c15440538062024402e80030fbe1094015807300a614542888a47175202041828e911d32065c72d407388ea54dc225942c80a7014c9db8df124f5014e74387a50f3e19a49a485848057000c018809107a61ee49db802a8063024402e81c700061f7c212847308da05f403984f900a6076467493b7235200c493d41d9ac2e54c4a70879f1a7e16141e5942c80a71804a8093fb238203349db8173005a54c4a7080b90f3e0ac402994a70afd05f604885150a22291c0408c871cda25b40acc59b189501ce0488fe51ac239ac4b68da70cdd017600187df0fb205f4039860100ba1e7c3388d9f0a160bdc34882cd0d6a33ac05c952480bb000c3ec91050fbe05f468f83dd12ea01cc0ac850d038e180412f960d276e1094743891700fe0114b03808d0a1605b436d86cb08fe14a43b480a100ba076417a85990c321a6c460831f221a2bc467b8bc285eb2e2c6c08bb483b32bacae08bac80bb583402e8305028a1a6c070c599163d01ce0be8975276e000c1ee8d1f038e1f7c88287d900e61eac3cf867126261434300825f1b3e142c17b960d059a35c434884992872052ca70804303b21914339859901c1076602e84e101c333cc80a85371fe501ce00187d9220a1f7c0be8d1f07ba25d49db82fb038e0564286860104be5834a98807f0b0e01cc07081bf0142041407a880b101e209c46381d905e9161e9db850d2a62071c300825f0a160bdcb03808d1e3e010c0df814b0b0e138432285990ce72bb43da8b8a8c8b2bac3da8b8889c301740a2859909c1161e80782571f85038600187d90fbe347c1ee8975276e44140e3860104be5834a9886350c8a13dc03981bf0d9638bc02187230b92466c279407389ee1b6c286814b02da0384968858700e64e0c51845878b321fa47fe44e180e6090458e4163909e3f9a0acc0030fb21f7c0be83dd038e058c300825f2626141431a864500de161c24481590119058e0e181c52c0205b40b18049059905f60e380030fbe1f64212809102fa1d4c30086730ce2142c17b86910d6a33ac33482bb057202e427084df09d119ce001809102fa10943399537276e54c2339c3d3296a00aa0bec09100061f7c3ec847302fa19c498986010a1637c4348943929c119c631a924482fb000c23980910c0254c49db8df124f6142c0be89148cdf09847d6465d8b36167c6264589942e166450a45839d321a5474240e180ba0384a568aec8ad3484c03885c48a830af433782b680d701aca7e45298c8a1c0c391876681fb180407e81c70825136611b817d115d133e2ea95830825130e01680af013d0a8ea9892311be2001415180310b1111fea8584a3011903f6ac1857f0b06128c07e405d80ba185c4609111193a2ca41208b248713107c55743698b3e30a211fc10f0b360e1430941ed800e06a20a0c4cf09863ad2036c06d18d501f65cf8c9d1625000e03e86d3000501f67da93d10007000c03e8141004a29dca8883db0b5a1974023867f0d0205a43198670828301f439b800280fb01f41c4860d00060da40a085ad0fca333c53b91052c1a01f421484d9029605b423f921323a602fcb0b823f03e22c2c5868ae91626166418690030e1213e403f81ec86d3000c2a08368828301f40a083898a2a0db62888c268283183400187e5071201f451b836d220a1bec3db87bb0f5a180c0149511085219cc34685691996162435c85292c2e13f40a087d307fe1c1a2b4c6030ad213f4980942c8ad3180ca8886770a1615a43744673aa2235847f2872719963e0434583812b7e585ca738a2b028219ca393c603085215cc282942d23024b0237dc33304263f5237ccc9d17411b4e00186d32a221a0237bc4df051d0dce19e878f089e0f3c29c934706e640dc8e746f18b9213aa374c17d02ea0b3235cc6030b5a1694a88868b0cee1a349ef85890ad2120473a947e8d1b180c25084f71b621f4c0678221201119de30185ad0b4a54442b986770a1651fc240468b8c06141428484a109021c8c110833318f91a063008397054a1284073467f8daa176c1ed86010a3219749b0919b22421caca0e8c7c88ff0f6c21482cd043e02e4098847f0ded19de91e91ce8cbb544421486010cba1b2c37584a12c76) (ReplayFast.packedGroup 6 0x2dca237c5ef221a228c3e7897d0db61da4281846f268d1e363c6881c903f20442f88211189520766108bc1061243f440dc87310d2204462d478d8f1a19e633c880d90222eaa368c51118bd122628c828d101a4f7428286d109111e6e4088be28f1b0c243c684010b2a204460590fd0f3621ba3c6c309039e00d433186050faa206c466887521fa1e3240dc81118be17c41088c4d102f14840e38cfa902b052c956481388562482408c59f1a0d20362f58605051a2e340f285048d37020c288869a900f10dc6d44805a2264dfa1d5c5e7075505860b0956c90070ce411991bb02ae54823fdc5b307aa07023fcc44f29551fae6648c568cd70504335410387ee040a0a0c7eb02821f9a3f5c4bd0992132c75c466ba8a63b02272c0bf06ba139224ac8650cd508665df8233183d056e413942b03ae16f410c41098212056a14ec27b01d6375c14e42ef880e0d04177411d892a04723e9c41b0fd50b4613c82d1259119ce1e18fcc88a7114cac4420988a6467c9a386730fa5048609081310059081e103820910c51fde18681aa8677087c016400f8676003a1c3c7f7070e28fa3fbc30b0602282a17ac60505e91fd63c482e68fe70f0c4f3462b8bf2072c3e0862b1a2d1fbe18d949a877b0ef41e18a1c87cb10a41f247ed877a28d23f5d3e507864a7a1c7c773071d0bae21a83b7067224ec17547e9817e34022adc3b70ab51f9e87390f3098a3b0a3f1d26f114a34aa3a7c30d0e9e284a3dec1cd085a0c42196c32d14bd1e965008a5f14aa0cb6a728a34850f0eec110c7a51b11037e1e7833d039e088406f8287290e1d6c19645678b2a17c421f87730ace16ec64d47b38bbe1bfa2b3ccf502a2159a3d8c835000e029a0f6c1ed1051117e1e2841708bd1ea6130829a8f4f1b4c611420182960544100845118451e960858f188f3b08dc90c46598852073c22883cf067a4eac81b83712912521c1b5824d0cb11e6e00386d28f1b03ac5ad478b81d62bca0bac17517251e0687e8b068eff17bc65b4639966a50cc5e04221839e037c1e78221289d183e21a8638850b46ec5aa41a582a20692132d40515a108863e184290c1e0a14229833d039e5224110821f04ca0d749a5874909c91d9e37d8b148ecb0a2434c475d878a575a3a9c3c503ed1ce620c841716a51cde2f785950802185232cc6591bf519e646688750cf105de0748c42803f114400f400988a20f3c19e94870852073ca44824d268e05c40bb814b233e02040d1810527560dbc3b1840b043e00243074731829e069a369c1510da5159e3b985668e571cd41e582e500ee4864a684727884e54da392c07703011c0e6a18c328a7b1d2c29e46ff888a341237dc4411a0906761358411033905d61df81f6826f1e3c22781cd08560f3c235833d2a22032426c877d019e05d416e93bf026e00b41b8828906d513a621b822e832f106c2ef85f3086e065c30a897f09d20a82374c437083208ba369c0810782069a35cd3ed0a1a209c29846b599c618620d2c3bb034918ae28e8898823b44348888a450c56052c08e4699889e47ca34ac59f002e31320bec00502f9009e1e48026859b4f4458b419d879e0e820cbc41b033a0b34a0a8825032e30da0ced0ff08360b340ce94148d23167c55d468d89be00b229bc8ab0a6d1a2e10a829a8d0308444558d1a8327064c30a467f8be22cda0c9c5f30b3e064a33bca030b3e2c82339c69928c516262c4859f0b362e920acc60d14ae167c0ac4671aa2a3082337c6012555191e05f954089d3063c32344c389d2130a138c5cf04e1156e21e855a86ab04ac1aa42cd8bbe3712154c2a9059907c60f893b6823315cc08c436b86d61bfa156c1cf055919a62c68ca88a471f1429143a3874656ca1c4c417071115f621b857c8cc7000401a446b889e11aa322c43f1aa5190621b8d288baf17c432045878b2a550a2c1c43705410e8621483a08a6f177c309434590d60d12298c91d106614a69de827f0db602fc98944e1aa2a3002267c10f1a1112662cf8c5a88ff0c7471144619726332c5c24401919a21d41a243f38b3e2c7a1cfc817001d0e763ea8bc4870f0bf450743458606388a075c43501d50bd612191c085d7106423042db8faa3112166c2cd173e0c6459d42cd861a0bfc5b142b1a232100404f42a986420c2418a8b42854714040d787e484bf4fc40ee42578f461eec2c2417d850605f212ac97529b107c66f8839f073a16120ecc6e118f506b606180c10cc505f611b817d00c6104a0c9d1c9181905f61a28239035905ce11b88e280e705bc03941478c064c0209ec5df151903f630083f280e7180498087951ab5017630091c102e60a32029d0b32152131474b40459dee3a5402285311e46036c77c40459de6036c78e402b9e3e00ac12b94d680573ec41248fc4800749346be4001800600043dd914d005500cead280328057000c00087b70f7616b4212802b2a6e0244a5a95308063064c723402b80061f7c00085a50f761edc01585ad0122014c17d87a10b1610943008031008a02fc38493e9246254c4a0980a105624d84a5a94a70545014e2868da72461011630085a50b161f6430c88c10eba142c31a919b095a2c7c9558c5e8063180400087bb0f6e00ac2d680910022585ca9889151be2142a015c02b00021edc3dd85ad0122537a015c8f7000500060019105084a)))) (q (q (ReplayFast.packedGroup 6 0x144430941a38a2230a206dc0830a2203d2047c51518ed00e604784ef0c1214f43a48659006a1b2c63b8a5f061a145466688c5000e231c3ff88c3113e209c46088510bde177c0e48c6b0a3e043439493990b0e14ec01c80a307c60f841f392fb090e0b5405f80db0345121e32d86df108e238443c86c90e2e121a32cca5f09de1d2401a8ccd118a001c3658b7f0ec619643d34749806a165452f453d8e9e1d2422185f10bbe00d43c6914529d6185437087731186296c44f8c6716fa3084086853d0cb11d263a784430bbe00d43a4914529d61b843b98b7d18421d8c32c478d8b2a16340748a4c8e9f17c49f78749806a16542ef873f81d2296a277c1cf145a13ba34dc515190a4fe2277c00103aa13bc027cc7714be0e746358515009d13be00085df01d22df42ef93f901d2209c52d88c3103d023e04d869b0e9e00d43a485190c12177c0e78a5f16fe31143c68ca10daa0ca44618827113e023c635851f021a1ca429d80a109dd023e28c866527ba039c047873e8e9300d422185190c12177c3c68ccd228a53ac4628773000e1b6c9ee80e701a61d248d09307065230040048a408f1b16543c646cb8bde1b2c52f474f806a1d3c3c6c7df14811d3e2f786cb8b2a4fba34dc09b0d9600045bf81cf145a4e1c52f8c5f05fe02a434d46cb80021b2c3a4c7df16c91b2e0e781c712da17c43ef86ca8d9b14449f646cb946e4fba34bc6971ebd19e65ee812901fe4a62332c6eb0a460a94106848d28d9195622c8cc5028e1e540bd87488aa335cc6108cf51591153e5168c7088f31b6ca9a424b8bbe2a6a0dcc90b08b20f6c14b836728e611e43ad8654826b177c21c8c988137026c12581350372198c5c285ef086a1754261d105153506e6125809b026a2e1422e9233097621b44138b5127f2153a09ac5510cc606e4261821d0bde04d45468b930a8f10cc2ea4135839e1994b0681350b66151a332c5ef086a175410e8aa50a2a185c33288cc8bab177c20d85ec8aa3130c9858551168a2a3428a857127d91546382845d0552130c98585510ae3333c0b845518a2a10d40e7960908ca21cc434864b0b160ff4b0681350a8f1d8c2a8439d95aa4fe45bf424b8136092c5c2839d0372151c3ea8bc08a8f2a345e2831b0836177c4ee851117550e765e08b45073a0c5421c885510da209c9fc84a5a6162a32125c09b0496198c2528309086a151c2a7c4151535151e2f782010b262f8a252c3090136092c0dc8663086a12943ea85ef15a208042c6854718cd129625283090bde10d456882010b26316a252c3090bde10d42528ad50402164c62f44a587b60e5c18485ef086a5834252858d29d608043b487731a262a92252cac5083612ec435910d12fa33d43b48d1318210e5e28c860907b6073c09a8dad294616cc3b185e7117a153c291947f000a15ac2a69189094a0e5a125c24b0ae2105404d457188ba48cc25d886d104e2a6c9fc8b508497026c125930b0faa582425d886d104e2df49fc8ad08a8f0ab46884461ac1258348e5424b8136117430687e504964c2cb0484bb10e621a4230803515aa177c416894f16d91186b0484bb10e621a42ed960d0ae220b45bf424b849600d41ed930b2c1212ec435910d19ea25f43b48d1316b60f6c68984bb10da209c98593f91549092e2f8843502d216b41259609097621ac88687cf12fa1b6c3b492370e661754a8885ad02d20f6c0e786cb2a6a08341b386cd2aca2e320b8c5ef0069026e0b8870508ba026c3a78a1b144e118433185150bde151c074861714be233406f88750fda119a2a3c5df0bba27bc8c98a4e88c30b4452f84590f8614543068461032a17bc50893ed102627ba230ca1101d621b4439882710d24fe432589ef1e3610065248599149d0b462f8847704b71064508409b82e2073c04d8b850a2a0c8421a860904b6198c00085ef0b2a32ac0fb820111820ed41df8a9b221a21445e885eb290210b46de8451003e2fdc3e1878908a6176436d80fb05a219d4296425b970a117491984bb10e621a43cd41758ec63b9a04dc1710802130c04d866301be16540ba409b82e2130c30587c308020c8428a81cf168a19e421585eb0f1a07dc32583b5077e231c5c984610ffe0cf412d92c119fa114c04d86db0a8e1c4c1b886c3298d1e362ca859b006a3c6c5d94679951a242c05f88d689871834382845d0fc9100626184010c1610d41908515039e19e4215878d11822334428887529f643f42338b5b076a4b043c484530db60b423c6c8111956186401a859b1e36313233cc5152c12242c25d80bf10e2203c42444018802130e3318595079207da200c43508022dfca7d846f98be21cc4348810880317c46de8477124621a4408913882e3100452d81cf144e286c21a83090faa297c2f8846f08a20f3c19e825b0cf2293ca8b85dd0402326c8e589ef0ed210648cf83ad142205c403b94bd051a130a33ccd430ec627bc32c85df19322842237ca3508de33d4492866590ea1992237c0350cc628440e38a4912da144452785dd0cbd10063c6846f0c1a2fcc5e0825b086a0c240ca85ef0b2a08045688cfd18ce100410842018bbe37320d1c201034511be2378b8508021e6a237c60d04b6065433c840108dd0b3e16780bf2a6911be21a8595079e1f5422888110efe19a465585bb18be1434304846f10d603ac22d8cfd2bda) (q (ReplayFast.packedGroup 6 0x1774633405780023c6c02b41dd8212000c16a81dd043a176c0e0960d057d07062d683db14ee071c30081cd085617ac938812d016a000419885d903d21e1c3c7857b0af216840e095eb05ee1a942828635194a08ac8ee421d8c1a08d4331821c846b0d1c3f2421d886a0c2c0ee85f3043a015cb0696092bf2143c626421d8a5e015c230859b0b32292202bc60d0662015c3f241dd843a18343f285db0b5a1e1c05a839700020d9443688272c1229b40ee80a915c902d653b842b0bd649c409681e90162168405a85c4843b18343f2866306160d944398869068e0cc402b82350c3208742cc8222872f1774593436581d62b921a3c7870f861804a8887630a421694056896d117a022c3269443019d0c065b28a4118661a0455742d58006042458a800106620aa46a78a2d274a0afe28a814480af1e1c01487c92a2210ac2f584691b8e079c1b1805709463f44343849f111622dc3ba87411fba1d843d684810ad20bda133c6e104cd0abe0e380fc8483090418582fd15c50906589830115b908d628a8b1315c62c9453585dd10590876570896914d1065620c8d0e82132e14004c0090006042410e87df032a0abc2ef8bc515e6198c12084450be253948c586170ed223048888234855f06545e28af3057e0abc33142bf951a34cc5d942af8b1a177422294e50542326c0a587690e6a2e4a137c59905a906563ef8194848314545e04235948a09bc5c9419595e612942f98194843b1f6408440df8a2a037a0cacb4509362f02084c00302120874579410982125334004410980060424579821d19fa3c6c01a81950faa2e4ca728bc4832b33f45c991bb222221ac0ca421d974208261af8a8c8213000c5798ba1168a106418a843700822ecc2f986ef239502962ef85dd150900de210942b014a076c01b810880132e14001800914361f6457983d9178a0824460880c841344443248b93088e188a004ca1b000600241048d430b12441457985f31a86010430a87d5043a233443a84371a422d1210ec04117462e6422286ff0b362e6c8a2953f12c90026001800904132bcc5d08197151900260048fb4832b2e845e08d3b1689002600185eb220a350c6e382a9066201041cc8af30b1217cc02b87c90c2a3f54a8a88cd0f6e1eb43d088751fae3f74014867d0e821ddc487883f046a3ee403b8ccb00122e1a06fc1570f69026e21084ae80bb4fac32440418bba2eca009c515176100265c88d3b1671000e04d800300122e145d087df17820abc10e8b93094a177c68f80350bde145430b88c1221a1f6467a8bc48013000c5c280130082000c06f8a1b0336065400086630b2a017446280070b2a2f142b38009172506560e7860d041216542cd81950c0a205c5d94209951a177c10488c3104e4fe45a242098c32185428a85f11785037e3ec801280bb186428a8a8b19422eda020c7df0027000c04d8ba08007000c04d833f00062fdc06f80010412026c001805d048200d42f783dd068e109422586090a66540488c8013017e2fcc28a88f50dc20e5c36187f706ca09e4aff8041057d0e5eb0680e8868f082406f809b0006000402e867b04832f545ec8c3b0a2a35cc8828923152621a42ef86168057177c01540df87ae037a0dcc747068d037e10483971a3e000c01a85ef00ba037c54d82410a2206e2120c5df27da2d4c1208b4e81bf0f7419780de87af1f641cbc00301362f5a104c0030136082419fc7d917ad089654d93ef16a107f690a801d03f90826001805d0412441433181b90a22164c30c88c1221a2fcc6b98bf68413000c04d8bd700ba066c51386090372167c28880830412191c3844209861a0bfc5a741b988b62f940748be08337182421388bb003255020c2c917262e3a1a06fc44b0d8d017604d80030fbe2f5a012c6091be22214073400380ba00940dc800280cf230c334405d804a1f64001802501360174154833119a623546698fb90466300202ec7d5004900ae28a8ca6800700943ec80250136000c3ea925100021164305950101be061407c84290f86073c4858ddf06660cfc2a6860d0362310c18687071fa9000e30687d506620aa4001860b013600ac22c860b0f8636bc2f381b10b6e3f52001c90b08b2155c32a81af2a221e1c02e88d50902140427e8029092208947dc8fd11fa63f3c7d2868900ce127c2548002807302fc2e6402b879e1e241044025807200941ed82af043a08f42999473043e1eac01541318b1a4fba012c03901360094622819b000200d410e81310bbe03a45ff877329d60db62c98c26833704c42f885df01d22d8c1b693ec804b026c622809b007204c40128001006a0e5c10e85df180230cc3b9858d29d5009604d802527e22d9403f84430bbe4fe405482ff104a28ec88680bf08f21132098c19b26162b5498582af0fbe0f5c2998131043e02e45b786c30a562b42157c7df08960cbc8a5419ba6162aba01cc03901360abc52082af09122abc938853d033600d42ca84430ace300467e93a5228a1b6c93880192a6914f61578fb489df17743814489855e31120cdd5110336121e3028488855f0abc24389ee855f112c15784ef0b0e073c3ef853d0b3628b4b0680e91585161e27787df006a165429ec3e7118244346b98ad089df112c1578ad4890f112c15743e78c320f8e28a8ad0848f17ac629824703cd0f8668d8b7e85ab) (ReplayFast.packedGroup 6 0x209c0c9862c83832b546388dd307c10176027809b07b2090402e81c1060e18b42588827020a1da41a09239029e2b2a0e0c1c10bbe093c2b38aa48383111468285550381064e082834080bb1114b068d050069013e04d804f16fe17cc1a4812d08920f64211805d067a1714a55944511821d8c1088b7280bb29f45ad8b6b0bbe083a027c09b069204b41ec842300ba064c19e85c5288a1d8c02741938be60d840ba8ad5020a177c1a08825104e4444461819286c30de429e405d8be60d24096844907b2108c02e833d0b8a0c1ca559445104e23043b1821127f22b1202ec3610b4a05d408283650bbe116c552859f0a1e01721b2c5d1104a15141a0869086c3197429e409b848216ec2d38ae506c207745968a6d0efe0d94461862d104e026a2e2c78f067a0f6421187612a5e0dcc2d291a28b7709042d383871659169e120858315ca17c42d3436586ca209c4618211164d169e12085a702ea041428a81dd0c2e230c5368827242d169e0ee82230c2a230c41383648b07090459b4251886e17cc2ee82111a0a23341288b568af34dfc8898d3a8acb15e421b843d1455154e5ad95151421151690b89ef2a2a2a92258c33d08461caa1baca2d00690dc630086f6800b0cf434c800506e1094e23587610eb60b743c8820d04a61b02094c5e70a4a04a433c85531a5e15141ba42eda5e2230a0c7d26f0fc6229425888be80630bb42b2818f006115967c2826d1cb11226a7986a0880f209c9fc8a10868310842ef81da85e3230c41388c1221a177c9ed8b5b19ea2dfa160c40706820b041784241869207fc096c2410fbe000c0848057048204b43ec85ef14021594aaa88c10cd2122467e840b049a185a2b2c32d14011546a558a5e89132934a718a508817177c4f743cb8c32093628a8a5a825b015c2ca8241084617bc2ab810900060f640968441029e32c437d8835222216ec3fe88c10f96159430c8769092e14342a88447067a122439a83cb0c5a32ec9df80772c1a102c0c0824d2b7e36ac283455188821bec6588839124617742ef87d909de1f7c2ab8d430aa22b52277cc6b29ca3042096c2410006042402b84ef0fbe1f642ca858319fa077409645838fb216541cb812c849b0cf41ec9487088e108c0e694812912093426944ef8482000c02b87d9070f2c1c2b38b3686cb29b45938d1b15c90c2e3e186070bb10b4628a8c2084830c2c168805702120d941c38241086a297ca728a3519fa27bc2ef841b0b0e0b2a120c7d504810e1e2ab9517149e17749ce436585a20d160018a0086172904168c0570212000c1688435061632c4888834486170b441858d4303ba1cda185c2d1072e1dfc46188cd104e21d41859105164e54a4536430b86ca0b4658a86fb09de09a2120c0570212000c12082d114820e1c52d84350bde0c2c2c185878b2629222c1c20113dd0e1e5208d431402296c2ab9517149e17742c181d90296055c2c342d185a244141c386fb032e4dfc8888ad1118232ac287845a870f16542f78b35086a0c2c1008a6c85a34414134876684b727d48dd8a2a8483015c2f781090006096c1208387148210d4b04846510d6444450091bb03e6296c0a582d10b0f297c6658a348483096c12085df03ba09a453e8309088230b49bf42418df6090212dc5870b4e0e1c2c384411482096c6a18a4e84b717bc2ee858d04b6472a2d3cd43088232c488888c110d61bec33493a501d62dca2c3ca010482350c1cb424184821dfc46688752bb22c522bcc5ef0c2a0a84466815710ea30845158d3b1411122608284410bde155c37d814f0b7630bc3e583b50ed24d1c9ab919e873715dc46041c18542052c52a8c712a2a326c1cd8c1880af00d40e087df00ad070608481c109124c2c157960d0aeb0afc0a2851118b5122624481c087c331ac1f08ad48ad307cc8e4814b0b4e308229ec5f32c1a185446188272a2a30445ad8d1b1549122602b81090fbe1222297c5190c02039c59184a10a5708345c644898002108c24485210bce28b420483d90ec61694b0c837089131f6424485dd0a560872244c489273914aea718c6a89130afc0ac41c180ae042400181c109110ec659a8b3707622c9a282c6c1019d07063ef930b0bb607043ec82d4895f2cd4572869b14d9122602b810900061f7c24444a5820a05d2244c7d9045628041f9812c85ab2cd40748b3684570e5c78d81dc825b2cd40ec8b3681c332d498e405780ae00d2056c6012a2214842d285e7015a193410680cf054a234a05ac26f1851015e02b810901c202d4115812d0cc60b5430087d500da15dc43580eb08f32dac2cc8b72873328440cb8a7c85ab04b422085f306061182115c0b5021203842f9842b0bd6198c0f380a11a1e261c2889138816b015c08480e1016a09a4096862f273904b628c9511145a02b400082d4816b042422081cd08563c6c2f593a50c0214640e385d909be0e641ed85ad025a02d40f4857504550e6630085eb146e25946e38399017e4f1a070c003165a015ca8880e10cc6146451680ad05ab083478540e180ae000c0848b150faa198c16a80e1164d088e11185990b3e27e21ebcae10b322b7a16ac365072e21cc4348cdd166d08ae2d095eb0a0907762ef8a6c8383177c2ee8a6880af00d4001810903ba310c59a80570cc617ccb048d0e80af000c08481dd18860c240e08056843b))) (q (ReplayFast.packedGroup 6 0x115ca3a8429050600c405080b90e3a1bf4064814f1a4a3e0c76e87930f5a1eec391911c819307743bf88c3104e2c548788a6c8063115c214828327c20af42a082b706223b7439182ab05de0b0410f836b261a08ec6dd803080ef00141a4812d04820c3c03b832507de067433180010b2a060c092814f01923e0c3dd83c91ef904960028349025a01dc3318325033a09041c34077800a0d24096830f1f69009e12087a48047451464d89652ac60a82002c0270046001403b40ad93f6164c4fb40778b0e2952002c005015a01da04dd511079e11ac129878f06e608343df83f90d661c7c282407780461004013c0050faa00140118241069204b43ef80271a86102c092802702ea04141a4812d000a158c01182410fbe350c2058a0114be01dc04d81c11049009e00287d50046001401b8349025a09043ef8027024b05c430a88c11402297c0e0809a804f008c0028037069204b43ef82410aae158c0138137013728045088a4114be28d420c874319b9009e5008a41004e297a03bca11068227ba013c0370be618544609111148a09fc02f84451186209cb04846112fe1d0c17d83b505ae009a01bc5dd149d009e4f48a2f125a00dc5044023869204b401385950b36008c04d8d4300ee17cc21b8b7318c2106409b822f1821026e01180270b3e166c2ca800500ee065c55980ad156901de2cf8241163d008e0118369004f009c04d8197000a0d240968077024a350c98481810bba1f546354181832e049421b951527c6341415080bf0296552c1b18181067a0f3c9d941819846158c60c41258faa2b5203bc09b004e008c1a4812d024a350c03b85dd03262dcc09b841918c20f2469a4077869204b4013809b024a4c2421b85f30c2a306c9f182a1119a1da405f814b10ea552c1b180771a42154a092c437032e582449f8aa5089e0cf41e794ab07924ae204dc023000a026c16d40c984d2138204dc027004603246a193a52a2a026a064c02304d2009c2228023069204b4a8a8c9b05421da40a580c91801026e984812524e211141a4812d0542259464d814b017e1da4aa5802d180201de22782370765009e0028241004e1f5459b40278482009c6a183970be209040118b1515ca10e4027c41905bd009e0138241166e1f5400240278046090458a8a6d03ba17c430a88cd10ea009a011c7df000b013c0c08d43004601dc04d8a4f0bba4c2409292710856073452a9517000a159204dc349025a008c0278d4300ee49c49e8809a80ef01dc0278181261204946a1802324e210ac0e69517000a064c1158670800b0d24096860d089e0cf41e7877d05ba0014144802d046e27243f2422b832654546008251182101de02781811a86008c9388349025a04dc2f98077188630843748b7c841f166c91641938be617749d28b730dd2304203bd3d100ed06060118181032600d41a4812d0892083c46085870795083e1ec9111237628d419e87d90aa1064e0c0804f004649c41a4812d0fb23c6c04dc5eb049a293c52f85dd01350606011804f030200d40c9820f043a33f46108c5b0c9220c4408420f8dfe1f6463b4193809e060401a85950046064c1bb8cfd0142145430c88c1118e4444407864918162d6c18c840e8327053c2ca81930bba145430c88c1222229143ec8c6a8327053c2ca8349025a112421581cd04821bfc3bf95151182228c0c9833d0fb21df463582dd1926138c65d41938fb2308a0c0c04f004649c41a4812d0fb23c6c09b8077043a30840ac951480ef01dc2ee8c110c92444446081299022313203bc5eb00ee308c168809b888a28c43aa86db017e180417b954b038e1a3203bc14d00bb14543da402384822cd41208a01009e09040119309024a350c1cb8b1515ca2c9c18b84190b3601740b891cb087210cc59b8b0719961c944e4405d84820d240968137160e0efcb0f93d1166d008e1208b3504822804027927104820d24096851500ba2cb42f785950c32230446288a3000e008c3698b0680472cb422483d90856073419e8cfd0efa2c9c16e8cbb000a008c2698289005a1da489993b280bb090428a92710bd60d2409687d9026e08ac59b8b071b021b6c30081c706e2137caa582f70059013e02e8a5b00ba013c03b8ad1032e310a03bc2411669017602e804f0482280452089ef14220c5c28a8c4680bb026c02e804f032601dc5578acb0af229f203bc241009e05c42ef8197060230e462287630b2a545460083cf1392332c03b81290301064e2228193041e2abc2bc8aca841f177c0cb86ff1871026e027805d04822cb45368b151942233443a847e80bb01742f9809b041e0e64b048197086e08bc69d8ad5154a21ac63f8cca841f013c18083471889026e02e85f3009e0d24096844501362abc53e9609045e34ec552886b0383113c19e84fa813701742f9804f0c1a065c11a830080bb0d24096805d27a2160a02ec04f0c1a5352027c04f14b6013c12087d900ba2cd46378ad10f6631da02ec04f0fb231dc120804f166a11142f98ad116fa15a441988271a360d042528c66809f09043ec804f00ba280452f87d914aa27bc1968407060d01763ec804f142209045008a5f081617cc4f7805d0b1629242cc850f0c9e293a02ec5f327dd013e04d804f00ba2dfc222819396ee29f42ef8d0480bb013c04d805d03822b5463883790bbe1dfca8a88c31846) (q (ReplayFast.packedGroup 6 0x2a840a583390ee608cc1ca4097812a2afc56385f114f2002454b8439062a05546908aa110d6059c1ea910d10a225f422687690db60ebc118945b150a36f413d82cf158502560648097035a17c404a93e5104e230c33489e10b3200d468f8c288263002401a8131169106b600481ad104e230c33480351a3e311204bc0c90392177420d81ff00064f9408988251052209c886885b10da230c1648669006a05a40e087c10be210e4646897d19ba185c5fd844d076a1da4341858b0e1e48dc28e88990d76074422883ad066e218c04b82c50dc623b447887f1116e0a443bd874106b5074620d813509762ce20e0c00327ca209c436841b09762f120d6d3e519ce2d4a064d4c9035a032468f8aae8193177456a85f101921854460910d006a33d455241ad8c12448c0ff8003035a17042e185f114fe2a9c1758a8e835b07fc00181ad082e1174538846510e621a42ee826f157506b621a8439151d055e1e88cd9075d055667a9107059103861e18462818f031c55240c98b1a00d2063c3390772482a055c39119e902560ff8002801f0744292830a801300240078349012a000c002930b03b900261a4809500ae0024001800f0156031c0648005133e38ca064c5ef0c2a233443a80eb1629031e3ec800f0692025400180090fbe0b52055c00f069202540018ae4801f0014007948d06920014007809500ae155c0708236801f0014007899f2c19003e0078349012a015c0028557133e4c72007c0ab001e06b41a480950012110402b85ef0aae0a8430a814b119a332c43a80eb019102ae3ec800f835a0d2404a800900ae07040ab837b001e0d2404a80570b26002422085ef015603ac4359111221a07cc2ae897d18bd02ae1a4809500ae00142ab899f1c7d003e2f78615119a21d40758aaf0bde1854466887501d6230c413827b27e2097c0558c4508820a840aa8965018e1f0400794ea82af0d2404a800900ae06b40e08005133e08ec22085ef054218540ab88cd10ea03ac60041c1835a0d24002809500ae00242118241067a36540e0858d05562b120e0c349038109061a4809500ae08dc2c68005133e13ba11bc349012a07069ce8008835b0d2404a80090882001402b85ef0aae09040e08ccb02960a840f9911110d61f640d69609056d07061a48095000a015c0e08236835b267c0d64237848208dc1a48095001211045b2960905962dfa11bc33d069200141ed809500ae108c6ca82370cd22dca11bc447067a08dc4604241869202540048057000a09040e0c99f03810ade184846484831104120400f8ed6003a155c68525950a26128864b1669032606482859872055c60040c98be62304888861b019207ca04ac005133e0252140cb07166e33d4596426b8cd22c9a129c65f166d094646688751a42093e2198b0684830a840ab8b5a8477163427742358c2e14546184095800a4c2c04a4203886e10642f98615245a25fc11a8203118108d620c85f30c2a48b43a18317184108ae2ee8b72835b2d742c68b5e82c70a145af405f85ae2d6a007c5f30c2a230c46081cb05422594386886300be003a04dd1bb18410256115809b0be658340d686151182444400283db02c608d453f8445193629143b4814b058e29d40ab80350b5a025211ac5f30c2a230488893d1045f00d48dd92d51549058e115809b0be658340d68615118200141ed835f046a058c01a822f067a08ec22794ab16cd08ee19e8449046f52ac5bf422f8be60bc430a4163846a026c11585f32c1a06b430a88c1000a0f6c2d6822f16b6058c5bf423581360d7c11585f32c1a06b430a88c122224f4401a91bb0fb24b545aa422b8456026c2f9960d035a185446688751b224fbc46188271182444400283db046a00d455791bb08922a9419e94ab073908d611581ad013600141ed85ad045e17cc9f7960d154a10f4150814b15aa025464d422b813617ccb0681ad0c2a233443a8d9127de087e3ec8aae835b06b423c41c18b1a2dca0d6c1ad158a166455d41ad813606b43ef85f30f2e4fb20d6d60d27b6209441385f327da0d7c0e087d50a2a06b461841c191861444286835f000a0f6c0e081930069070688891bb2bb62fe461a833d0ff1064e2988c2a8137064c0ff8a6d043e1f7c04d81ff166a14549f681c10cfd087e04d960d03fe087c536800527b608ac413858d10da00d41178b15062a15f442a422f8f1e14e2115cb0d026a2ca210fc09b03fe070659381ad8b1a060204dc1ff14da07fc04d87df095d026e0ff800503264fe49f788270be217bc43680350b5a0b346908433095e158c04d8b08832707fc5724181a7a200d20bac315245905c62ef8a7c826f06b4140412582ae1902090c33d2a3e048406fc1d30ec9032621e8c0080ef304467a8c6a804f0b449f68b5a800b00141a4812d0c1a0c3c013826b033a174c19287e513920b8422940278062001403b87d50002009a03bc349025a001418786630bde00c41209105081601dc0648a2b01be28fa064c35f13dd01de4ff89f513e6151c4f14031800a0d2409680770cc6165400087c308520904018833d2262359c66589c90f3a1c1a018c005220a09041a4812d000a0c3c03b8663000216540c1803105f603240a78f830f4249f2064c59503ba1dfc46288cd000e21d43c086d3160500c612080050002060c3318595069204b418780770f86) (ReplayFast.packedGroup 6 0x842f984371b2221ac88881f5017e443420c8d0f005e18046c984c7178900be01085f31b2221cc434802f043a319c1378c5a805f023401a802b0bd600842f984371b2221ac88881f5017e071c30084df0b5a030c060861b029621cc434886d10b2443420c8d0f039607540c580090c9617b403685bd0bba01044be844d0bae081c01f8be92a961dc43b686dd09460ce41db8153042e00b41ab802f073e045a046c0211b2221ac4398869011a01ce88891bb086e443401581cd02e21864286851118be302c1ea807282e3164c1058c5e811b00846c8887310d219a44359111237617cc21b861b02961064687802b007f17ac5d98c1118d6113c1ea803f0ca2378c1f682390a5501ce0e385f32222443401f81f5089a199c3f44021811a1f54010802b039a02540b88073045e00d2039c09500e60254046861905124b54120408d804200ac0e68095011a08be5168b26811b025401a8193011901ce2c98b1e8043025401087d500e6064e2888b1e80e717741294021862a02540c98021006a16b49e88331163e14442cc80950c3242cc03982508043177418a85ef0cd21634128802125aa2bca0c9c5dd04a605c628a8b3482df10e44bf408d862a106404a8b3708722c7c046846481130ec4579402b80561f5404a808902de05c458a85df017e2d94893883304fe3112015c16f188605c40b78089017e00ac5b24171955e05be0b7835f012a2b940b785df02e2449c436417182de022405f841b0bbe02a49ed8d21062a294c51d882b07d621343d4416f811202fc00481c10be610dc0fa911110d636445398163882e190a044c08916ca0254044816301c62c5c28c816f0bbe2c549ed93ef27da20944138511222244340c98035041631120b1c16f0bbe022404a800902e22b745a48b630be6107c28a82bf0c2e2cec46088c32222209c0ed93e5020a2d740e380fd02c64b5404a8add02c62d9c52285b307aa47620b8c16f011205c42f9849b188505c6044823a82df2abc044c17106be0254004808901c605bc5738fd906be106c2ef89dd0a222b7a0b7c35f0bbe294c09a83c3160102261af8095001205bc5718ad901a2145457387c3045e17bc01a80fd15c20f5c044422f86be2b8c0688ae70a2a106c2ef85d507fa10cc56b92d515b505be1af85df01524f6c18a8c9914a620ac4138433076a203c4618b350936145432585ef01ea162c01a807f038605bc58341718012070414880e3045e29ec53983210a2a105c0b895f8845f17cc20c8d911a1e21ac88882a10bba1f0c5628a8d01fa08ba150c5f30832343c18a860701c610dcafc85ed0a1a2a2c3808508852329f414881c11b2221ac4399111221a21a430d8ad50aee25f430080350aba179430c429194fa070415085dd1b2221ac888861b10e621a48868ad115aa2b14325897d0b660a42150c315083210dc2f995f90bda144455c42918aba174401a42678b2630a212fc09515c909163e180fc8483025446688750f1508ee04a8b14846f4444886820b86fa2912092c3b70249080621a8af283a3002454d41c1812a29b20ded3e5186505861ea9549089e0584016405580aa4dcc2564095812a009c081c1cf0c16148c372845902060a5a0dbd4a722ed06160b39368804f009c04a81cf06e905762d985e7039e18140b485210b02492412287c70af5009e20a815d004e14445b54027804e1f7c0c285df02ba00245bf8b510c522d920c2ca7d02bb05743ef802682bb05740c285e5026a068a0c2c6d102b9057ea4e800282bb05742f793ed155e10e4690887310d218642c98aba82bb17bc9f68ad4804f105401340d18a2a177c20d8610811b21cc2c995d4804f02342f780d12992009a068c08d0bde034404685ef0c1207fc8918003154e29d46108a9f1502107423b40d1889618240ff94c922322a9c53a8c21150202fc065c31904cd02360ff837b012a00247da83dd0a66040c197823d0f56061200ad1c103f2173c06880cb045a0eac0de80150119048e2a58123037d040e099848f01d903261dc815c804300240c380208133005409580990415025e891816707aa025c2e3812b2b6a078a01dd5a90076057c0db8350807711542a591c1023e00ec2e78102812b105404a4097a246059c3574095812a15c404a8097019207043ec8b5c8383025404b80c90382126c3ec87d51861070604b8ac482630c2410040c9812a333c0ff8003082e025c04a80350bde032453c8b3d0bbe10d42f687d516e103262f780c90bbe126c41687d5176103260018417150a10d43ea8ac32c1a17b204bc097199e025204bc095012e032401a85ef0cd2230c41393e50fb204c2064c0950fb22abc04bc5dd012a00d42f7858d0cd2230c413809727ca106c9f7800928c21f545a38b4f086617b204bc0350cd2233443a80970006105c25d8a8c812f00d433488cd10ea025c164945b1549025e01a8669119a21d40048a731a4210cca2d8a90812b025404b85df0382347c0ff80c90be206b45ae93ed0a2230920d6c5f10bbe06b2064c0c91869070604b8095038200d4a648b730be24fe49f688250a22443467a8c048383318c5ba85ef27da144462741ad887204d459e830924b614445b440c996ea20b45da4097812a29e456380971a3e2aa455985112c1a197a04bc095158e17c40048a97157e025c554844b03fe2a1430494c92382))))) (q (q (q (ReplayFast.packedGroup 6 0x106c466887501c104be1e683a0825b105c18192fc82430ff454640c986720322055c773015504561e6812082230bf414e41078bba09ba080c5190cc900be304802e804b527401240fd8b160502007c5e7001d03962138246814704245c14031831600c204ac3490259015e1a48056811b04040dc407b8bba08fa036c60709b900be0e7854c80470bf40d94021804200bc5b54021804200bc01187df16f9008e0178023012a01ec01083dd038e03f401a8593129e230c572882711821f6488891bb0bbe00245a8897316b62dfc965841f29de18f422394ab0f823514088810701460cdc36e806c80f700bc01080231a6629f202ac593200500be03d80e500aa008401185f309364fe49f78c5b104a1f6c157802f18bd01ee07285f30d9a015601080231a662aec011800900aa01ec2d982151a8e3ebc516808c80f700840118d3303a1015691793771a46089c114931700f6015400886331b95039601087df012a2cd4011809501ca126c2f885ef166e091401a40e58042008c69981c080db44440e5844504fe04dc431402380462dcc03687df004101b60118b7d004601b401087d90be617745bf85152b82185c46088c71126038c0448b6a81c7444452284970ac219bc01a402b883e00aa044c5150b3205ba036c25f004700843ef80890046008403687d907ba109c0048be918d6319c28a8319182a08547d383b91822319ca718bb3089231348af808501421944ab9408980460254593406d8046025459385f3158a0d4c9f6402b8bba044c08b402380421f7c04a80230b3200ac2c680350b1600841ee85350fb2177458f806d0be6316c28a8617118219bc0f2915e80570254011802100121f7c2cc858d005600d458f87d90be6317c044849b157502262f98ab90d724f92015ca9517c22be42f9849a804700843ef812f0bba008c0158009012a00843ec85ad07ba022462f8c5b163e111428a89d30296039408a95a925c500ae010802b025d02265f1802b8a221864463915f101e038a011c12f00421f6421385dd012a002401a86691182231c888910d1086224c3ff816b005646ec9ce80891756317c6058445148a33dc60a80230ac208544798faa8113008433488c7101e1444071915e805700843ec83dd012a002459a8b1f05020224287802a82d700d457f8be30a222fcc5fb816f148a1584ae0402b966a00ac18986ad010a09cc38a82310db656a48af80b1113a00b4147816b0a924eca097c0210fbe00842ee8095025e10740b887d9030e068c30a8a6d1182231c4498ad10a2a2b5455d866f092e05ba0d1c5f115a9061e2ee8113022e12ba0b8c12f00421f6401a85dd012a002425786691182230c4639111104e224c09f93e5088a326c5228abb15a20f8c2b0816f810a1ab426a412f825e002401085ad07ba054c7f38faf04c209241318e6d1f86403c9e28dcf0db1054e9bb9317038904be00480350bde4fbc54d41178be60bb430a4115842a57cc9b98fae81cb0f74a4840b58bde17cc58740738be205ba02fc4a304ad00fe1358b2c8057085457f4021807e1f5401581cd00e628b404a802100be4e9408a85f3016a039208acb13161a0374585407380be008403940e5a74a08d202fc8c1222200fc010809500be4f4437c8b1481c702849f3405f9182444401f8021012a00d42f78b151dfe46ec5d092d5180100fe01f802116c900fe01581cd01c628b404a802b00422c5c01f805f274a068c30b40e3812a00ac010803f00be01ce01a8d0d1851017e3828b171182230c888910d188a1f0458a81cb1dfe09fc5228cf7277a02fc06086db0d0604ec02f8d1d221a4ef436d9111148a052c13f80bf088a2e8414285190aee086c283405fa74a22542af9485006900fe0108c43007e02540108b170056073428a86190c2e4e945168267006900fe01f809500422c5c46088c310b23114621910d277a33dc3418021222209fc06180c1148a3bfc01581cd00122f5c36e841d133a2e8426d8c01050a0ce40a9884f0eda28b42d68601042e0d5c9d28c330c56045424a403f812a008458a402fa22244341058034804300bc3ea805f001200bc0c38073086e00ac01080e310d6444401f40e38012061c2328321169e0b24072405f80e610dc2f9805f005e008400488c1119a444443a861b03ea052c05f8d51006a46ec07180e5830e119419082a925aa2d62039c02104bd00be0108009030e097c21b8b51005e21ac070402f8056008402f802f04be07340398374811b164c01a405f8042025402f80e50faa0232072c0e515c21f5456f80dd15c50396460911115ca17cc21b81f5017e00240c3822b0bda038c5be405f812a0084017805f086e00240c380e52222195a072c5f30456185c30a8009030e343c21b81f5017e0394232886b221a02345bf8b450416364c01a408d886e17cc0048187045617b45be405f95c22b9c2ee83d719b900be0108095118244445728c9d086e233443a88c10012061c5bf8b45282a11943a183b505f6017a010c021083200ac6c8886b10e64444434802f007f17cc21b81f5017e186c0a58d0f0bd6073401f812f0b66354401a91bb0c0e0c2c291808d17261fd4246875f01d90236303870124fa142c3d1946b04e100fe2f98d0f007e00d49e88bb3008209bc5d5403fa37619a460892d5176500be046803500560734516808d006a) (ReplayFast.packedGroup 6 0x52c01c85df1baa042ca028d572b2a088401a866310520fa42c5859b035e4fec217809d10b60d6413080f70e96179c6404039811a07fc00e87d900ba023448584590c1601941e28349007200d43318787035e4fec1548331085e02742808fcd01ee1eec2bf403980ba023422c801d0fb2062c48592510c16073c03287c30aae17bc04d85e7005e0ab42918daf0fea51f43af84fd007251b405c804b09160acc15481988137105cb0680fa811b019402e808d0bbe065c6ea95950cc6026a046c05d015e019400e808d030102be03287d900ba02bc2ef81971baa565433195e4815f017403283c5003a1f64046866305520cc47e687bb1faa019402e83c5031600746a7808d006a105c1a48a2d028629b479781910be61902046c3c50eae165412b406580ca07fc032860b039e00743ec805d03160d243e1808d1baa042c01a866313220aa419895ca811b007410f406580ba01940468dd50301023600e87d900ba01941348a65155a17cc28a86171182444432492d5153d01763ea808d03fe0172046c0f10bbe1f6405780dd14b6286c1238515011a05aa078c0af003a27ba06ec0af0fb22902057c7d500ba037407880212866105c33185ef03d600741a480fb015e18e4184843517f6040c09b40af803a008433185ef082e50cc07880fb0002040c28a841707fa2ecc72280ae81f72b441f1812081e30074081960c81bb017400e87d90042198c2f78001155e310c28a8103037101763ea805c80571634015408d8bde198a02ec05d003a1f6406e80210cc6105c00e85ef011a4b5412780b5024a0d7c552408d8bde0074100808d0169037612489ee816b29b42ea8b34811b17bc20b801d1a1e082202ec7d500ba1f64331826680bb155c00e87d900ca49f43c48269162a310c600828500b9019600e87d904d2098c621401d8faa4414032801d039a02341e280b506ea02ee2ca81f716fa0c5440d8466816b553c3ec82a908ce21cc4348811189a316c04fc59b03ed0236032801b039a296c04f837500ca006c2f780b500ca006c882801d04be296c04f8a110a2a105c25d83fd10e216f42df880f0ffe0ab4175808d1469027e032801b003a105c527809f016b553c50d409f897621cc43480dd149101963ea806481370c541908ae280cb007403291050042026c59a8a01078a0fcc0fb409b8be6007420b81cd0f8625b401a8757024a28d468792d5143501963ea87d900ca0004010801d082e4f44154820108ca21cc434809b0be62cd4111864a81370804232887310d2094c8e386150a2a0562032c7d5006a007488280212a2e019450083c500f307dc59a4065804217bc20b8757086e097c01b91ca807313f4276401d803a17ac0008065035e1f5400d84590c1607341a487d90f8634749e8830b146e0aa426f85270902310c2f586db0a2a18646ba88c70d86203c01c94a7283222c424881e90b9a0fe404f401d8fb21f5462180650faa00743ec80350036553c03c82a90a2a1f641568a410b2a186446388c5101e1ffc003808d18020eec0a892ad185101e6156954f0c160734291800f0bd2116405d801f19fe13cc46a856b05321b5c367872300f209742408488803b1f64032801b0c1a06c401a81cd06921f542f5830b2a9e147400e82a90fb217bc62193a50c2a231400388c70ffe203c461889f18662904087853b090a02340d28c00811b17ac28a947d0db61c4c36184f3016e03c200ec5eb039a0c2c22c87c3085a520405d801d01f615ac29687451162010c3a3934b09da529c20984fd054e07d200dc01b004101960e687c300ca02343018990811b02343ec87d5188502363ec80b5011a441404d927d25aa1da40f28b1481371c1405a82a90a2a2c545208ba1046230a2046c06506921f6401085b304a2098c93e87bd25aa1e64046923480fb441401040658bd607343ec87c30f9201f43ea878727a200041548331004228dc0148fd50f5a1eec3db856f0ada3f747e68fd71ef63f443a083810cfa499c032407d8bd61f649d281cd0c1a00d405a826f03621854460911101fe01f43ea92d501362cd203ec7d90faa01f207fc7d9274a02d430681b10c2a2304888830b04d61a4c93e92d501f603fc3d187a12452096a137c5eb039a1f6401094812bda047c3498c4304d74e94131426780422902131cb15057e2e82033c82700cd03c605080b109ca03c2130c321062a2dc201cc0a1016e02c401c80f084bf0c8418a8a0e84af07dc535424f886e093a100c4370401094e2ee8bb31a1e0e5a128d3a522fe09a2124ca4106be2802123ca41142220b450d424180420024513423f8cc6008211dc59506e908d66868a4883cf29b464e911103c323046868aba81372304888809a8257165439840af8a6e4f9200dc1e1023e0d54095801b015d0786355829707fe10b40f0869f08d104ae304812b023e0d5414682b082cb16840f34099a7ea05940b480988463020c68a422f842a02040488e5e845748bc9bb81e881b72dfc62f82ff0152036a10dc2151dc1085ea378c22840f4f6c9f28b748373177c0dc41f58b6e1afa0f2ca4108fa30020e8c32522a1071620b92fc838348bc9bb81e2837330cc71f894483670fdca0741a387721104401418794fa085454d41719536065c57f416f800a289a0b5c41707fa296a0a0c1ff140104de633811317e502ae11980aa81c3)) (q (ReplayFast.packedGroup 6 0x1cfa063c0250042109401580030692031c04dd3970b66026a063c02b004a112c30491c102960084a64866301b6025400187df2c1a03a4063806718cd03ee08389ee804b009407d8309012a17c406d844313de177c92d81158a22292207dca41004b036c01086630056025422185f1000603ec20b8477025a05544358873221a21a43e68d0d0ed2316c0128c0b0213059c96e40fb8042198c0158609012a000c0e781090a321b54557806701f630ca084c02104a205da083d3e5149d03fe28c86d501f704040da953501e3071c01740db8056066c015801b012a17c400181cf01f600d451680db082e12ec439886901e2293a07dc02b0036000c06d8417097621cc434823481b7006c52040958056025407d80db0336007400181cf15aa37542a740db81f6007404a818b0056000c1a4810701fe198c56a813f1056203c06d40ff803a03fa083c44b0bd6109c8af8c53117607f207fcdd515a903ee00e80950056000c622846f0c1d03664088c5e813f31ac63b83c5013d026e2f384250896073c30485330a46470409980b9091e0614279953323ad025600e8a5f0056000c00e80210cc6025420b84bb10e621a46868c5e812b00fc0158003003a532411e809480cf019c9f2409587ba085a02acac52c1a0154568408d803a2b5203aca2d187101562cd81d8807f0074622402b80562bcc02a8095007e00ac5368a0115fe501441388c310222c7a02ac0210002198c01f802b013601d404680210cc616cc28c8b1f0a220152046c4430bde29b471d87df02622c5201fc03f005601f4882809514022bfc5728721045d00fe015807d007e00d4111802b072e17ac04d8075088607348a286db020d00fe015807d012a155c5008aff2a2e2c9c01f810f070901d6057802b8136023408a802b021200745468bc5143650146ea882717721464298402b811a00ac2f9809b0882327441c892301f61f3c36d80ff006a28b428c948529da074c03a80d881f732744198827003a03ec331839c822b023404d8115151a0d7c3ef8ba0822b008433180ff811a026c64e91111182343455d835f0fbe30a207dcc9d2222230468680c2811b00ac0e680fb011a0dd402e8a1b175614444c140fb839a00ac1ba91050012327441a9111000e230468680fb0b2a053c0538be281f7327488888c11a1a03ea061c01d18bd00ae04d80c3022a2ecc02e802b0cc600d401080fe805704240158a8c822b030cb06939d028a144408a960d06a6051208ac58d0b36198c07dc0211491030e04d80c301f601f45d98705016a00d407fc5f314360844300839a81f701f407d80fe820f18040e395a30a5d03fe64e9111118204a452740fb80fa327488888c10be60844078c1071491030e00e8bc5003a327488888c100fa31ac2f9801d270e2782056c01d0bbe1774563409b815a026c59a40ad813603c405680c3006a2bcc0748d1d03b9030e0568663004203c404d801d165e2b9c68e8515003a29bc2ef86770d6902b604d80fb01862bcc2ab85151ae6248c43486190b2a02b2061c0fb01e2026c04681dd018503ee04d80ae81e3026c0578397018703a457940af803a2cda04dc09b015e2f0205ac4450f8217cc0e585dd0b1a147c64d8965228a4bec3b780c1027502be057809b016a198c01a80f10186177c07d40c38a2a17cc30b88c3104e030c07dcd1d151903c628a85f30082185c461882701862a342f98109088a010402b8ba1084e17ac28a8a310db61d5405f860105ee071c26f81648187008408494050936281205ac515015e026c4c180f11436023409e8515088a1f0408485f30396185c8c587551462230446180c301821b748888a450abe226426b80b5151903c60578515130611143e0809b021217cc0e580410c2e462c3aa8a311182230c06180c10dba4444522855f1132135c05a8a8d01bf01f450d40b5904e107ca77870d029102be02e809b8136538c2ba85df043a02bc01a8d1d15a102be64e809b29c644444608d0d18b5026e64e91111182007404d80af0bbe17745698c69011a29744088c5c815f00740a2851118b9026e64e911111820afc28a85df0bba026c3318021015e02d406ec1cd06e902d600e89f110222af2057c5dd013b0074635409b8c3200742ca809b14be00740468ad481370074528807d158d02368bf802080bb00745e24057882e17b201cc43716a2289c4028d20803b1f5400e800500721f0c004845728ea015c141927d0e020f6c3c287990f4251cc14782f9074e3bc40e1405788520f3406f8115067a4be4a8f833a803b00745f9801d00ba015c01c808d2a9e05c4120408d80ba015c01c86630bde023400e943325aa298c2a38af6811b007402e805700cb0d7c54d405d839a00e400e91050bd60174aa78afe80bb007402b8039086e09049e8927d061600d43b4851d0b2a134202bc01d067d00e600e800300ae00c457f87d9003a015c0188109007217cc02e92331a1d015e00e8109007210d40018057068a008433185ef220a02d202bc01d021200e400180570cc60d7c88281e680bb00e400e835f0985015e2f98009004206545034039803a1f6401c804b80622f5a01cc01d00061f64120804b00722c52025c251148100e601c801d02121f6415f836d273900e600e87d900ae198c0108a1e803b1f5402e818b003a0d243ec8065078a023422c92511216) (q (ReplayFast.packedGroup 6 0x2c8201fd49d003f00fc0e68a2d007e00dc012802f078a00d42ca805d0e163704439886919560b4403c801f0175017600e8c77004a16543a9802e807f00dc0178417004a0f142f581cd000600fc2f8870b1dd621cc36d886904220174593860519c2035c28493df038e13d202ec025007e17c4017870b10e621a4108803509e232aa01fc02f004a007404f4037805e009400180370eae004a01bc037004a00bc3ab80dc806f00bc01283c5082e505443585f3006e10dc4398869042213a43ab845d0bd600c4001866304c230443e081cb089e0fb419a81c10fa23e9413c87af10c60d347ee4037804a17cc01783c5082e5054439886904220272017c0370fbe00ba009c035039a1bcc009402f804a073401f823b007e00bc01281cd00ba01d4610856706e901d602e803f006e00bc01281cd0006022459a83c7010228b401a84832a8a04aa02ec5150c3223140038037004a17ac62981050351015e1e38fa6807f00fc32e8024807f000c0ff803f166a00fc28a8025005e17c403d8b26807f00dc0178025007e00d402ac5f1004a01544608211020d015630085eb0cde071c25184df0d4500fe241814f0f6100de0e6803f00ea0094614859f000600bc4088511118a260c0038037162900fe012802f0be230cc2cd810f070a084201bcce10296029a017c02f0fbe00fa017c01d007e023c00e8025005e308c01b8b3701ca44148af803516fe02842ca8204806f009400e86492222230406c402f803a00940e6802f006a039459b8037145a31aa01bc5f300f500be0018025003a165430c88c5000e00bc6358089166e053c053402f804a17bc03d402580fa0014513807d022a009401785f100aa01f451a82c902aa21cc4348035039a185c516803680ab0154012802f087201f45088d2110e621a408a807d005e17c40e68617006e0dd403e8234804b01f452087df004901560018027004b01f402a816f220a097c52d807d000a00bc21c802510e621a4435910d222217c40e6800300ae192c01b8a2d006a082c0a04055a20a090403e824d00fa296c03e91051482015402e80dc8113109c2ac405d80fa284421385eb000a08ac10a8a490e3602442c986ad1cf21edc73d405580fa290402a803501ca00bc2f8807d006e185c4638893118244345278a0119ee038c0448a4880ab01f401b802f220a000c5088a4f0282147c18c89370be2185c46387ff1182443446187c1039611143aa8cf7277a226406086830ed61b7431882150d8a45b43a686a90cc1009642a802508c901060ff8002805f007403e8a5e805710e48c58773160d009e21681cd192a1bcc1928283089e19d40e8823902fa096415c4025882e281a011c3c300e5006e19283e480271804a4280d501cd000e011802b0006073c00d80130316009401a8a2d014a01742f8802f280a209c46185890c290096009801b01d1004e01287df00250096013801b002600ac3048023039e009407f80c6805f006c0118a8c804f008c015801d005e198c0138a1a805f006c015802300062a340338bb28037004c0158609039e14642f5802f005601540cd801b0046000c0208ba1082e0f14012858900e5004e0158023039e00942f880950136004c51680df0cc62edc543849b167d037e01580950136008c06f4013804600ac00180a50026230c41394051519004e01182110026185a074c0230056037e0018dd51519026e00e802b0c1a066c3f240958046286c01580df004600942f8805501d2198c04a842500060d2404d40e9803a009c5028a190936279204ac0550046029401285f10056025428a86171182443467a80e929922e4a074c0230056000c4f28067142d037e01280550046037c54680d11781037e0118ba0818f00740138a0513ca04d45094095804600ac0018bb100ce2a2a02ac02301bd009600e8bc50047008c3ef80250056073c02a8a2d012a165401a4095818e00ac011819b012a17c430a86190bbe0f8a063c0250056008c0cd809500062304461910d104e35cc132405580560094011819b012a0154b0685f1042220440748c4a80ab00ac01280230336025400188c3104e501402a4023805618240128095088617c400181cf018e04cc2f38a2d006a37542ca81290a320404284838901e21b0c36a8a7114fa2abc8e58abb078a04442df84b70696008a094c12907cd04ce01280c7012a17c401580032c1a04cc40882110efe198c61281ad156504ce46188cd104e21d4a02870b155d04a646088c3119a443441388751ae650143858aac818f00ac3048025039e17ac0638129145a00d42ca86190a1a04cc017c101005d04ce0158129004a031c0e78a2d006a165430c8515012a000c6e08c211886007c1e280ba8263146430481cf254e128c0734129804a02542f880c7042204a2083c4f10c31031e01285eb0056182404a84430be2000c46088cd221a21d43e7870b0db6041c0638519005f4f740e3802f016e123c27640f189d6123c0784107812a17c422188c1221a1f3c36d802b0006009446688750e1618240c581cf0c1a041c9ee80d301ce06c409840e781ce17ac0e384df094217642d085270a5504c604a80250056000c46688750e1623140038c330243043c0d44107812a2304886802b0006009446688750e16031e6b98c42804b00943ef80c681b728443668a48818f031c06d80950816) (ReplayFast.packedGroup 6 0x444443581628037000400284170aae080400d8bbd17822bcc19085f7031a2e4c00e8bc508ca16d41ea886b00b6443411b88f3275e038c7fe401d8002006c3eb8bbc803700141008417003617d46878b350dc200743e7401b800a105c00d801f0fae2cda00fc005082e004a00ec92510ea04b200dc0011662004e2fb8d0e800b004c3ef80130fc2000488280050bea31cc5988bbd16f603140654013800a17d4ad491050026002428d8b650b622e8413d82ff162a03140d586db0bf61af2009d1051ade00041548b11173a2d8413e8c3c8013000461f4005800200143ec87e118e900160008c3f0fae3112001c5b3003d000600181ff003a0004004800500061a3c11f80130bbe0084192801b00462c540c9802a80470004004819d0005006e0008005047e0024001868f29ca006c1af8c0080370c9400d8411025d004e00e8013004229b4000800900060c94002823f0026539436a8621025e2a92010c00100120014001868f006d007602a8001000a0024001868f003a2cdc1af8c448003008c2f88025004200040098a27044a167c5f140258046004c0008025005e000c12586630042289c37f85670daa2bfc5e88d3900f100960128031005e000401c803f06be04d40af8ad8807f00045eb4021805e000c010869d004200e601780010026000c5eb80650dda2bfa018c013003a00040018a9d17b20d7c0ff8b00805f000400180250bbe00bc01185f117e6145424d8b51194600c2017c025000200bc5f980d117ad00c60ff8afe804b00040098a9a804700bc000c0010046009401885f1000600e43318035007e036c2cd8694807f177c01f9405104e230c30b8515093100fe508849b14b500e62ca85868063008c00080130d2227ba012c0230002007420240238042008c1ee804a804700040118025047e164c0018c2902aa0d7c605945b163d0096000823f0b26030a011c001047e164c0098aba803f0f540204001803e000401285f10046177c30a88c3104e50142f885df0c2a23048868a3527de33d43318a1080470094011801f0002004c00189ef154a159c01a80310c32005c1f14031802616941dd843f0be223044629111221a001c32487cd14da1da455d88152769009600f800100aa177c001801d14be308c14395150296338459b400180060074010823f00020a0c01c8ccd11824434012803f089200c201fc23f00723334460910d004a33d4600843901c1009601c823f199a2304886911100420004001801d007e0c8c2128c232376009201fc039047e33344668875003a31141648c228073015401c8021084a000c1918449047e4e5c01f403980aa08fc0098aaf02aa2a9200fc039003e013c02b85df0be218544618827280a0f4c00193ef229a284202bc01f009e000c20f85df003a297c6ea810b006a045cad28b36809f008c01c801f002627bc1e9804f030e1c8402b404f87a6012e8a68002803f007c01c403f80060a0c0098a6d0fa2078201cc039007e012c02e85df0be218544618827280a2902025c03f0072004c027804b08161c2c439886910222aea01fc023004200fc11f8ccd118616cc2ef882729de041431e80a1000600dc19286d50576476c0db405d87861a9a01fc003004200e4009838900460f542d9804f087200fc02e832507860c6c84f405d80262b42027c013155d01060b386b7024500fe28a80410c3100e600e80550072013c3318035007e4fec1af8b36809f00746ea8a5e8073008c02a85df0006008411f8ccd1186209c31e94ef014204142d98037064a1b5415d83f1036d00de00e8fb48047004c00e960d004600dc2f886151182230c88688270072013c9f280768073004c01b8023154a2b14009960d0be21854460910d19ea08fc03a4037803a015403380370072209c46186d10c31008e009960d00ba17c430a88c3104e01cca0280fb0026583402e8073083e007c01180132c1a01742f886151186209c0de8073802601740398ac480f3073c2278283084a244420980b901660d0c1458173005901ce03980132c1a17c430a8075918a001c4618827024203ea039c0132c1a01cc20b802280e7008400980031b662aba02ec01d00aa017402a8003006e00d402785f32b4a02ba033c055003a017611f806718d50156009808c809f198c11f85df0c2a230c413940527ca4fbc506404b882e004c03983c50fe5010619091c4806f00746ea8036807f004c00e8ab116ce4fbc001801d03fe2c5a01cc663002602b400e8206806f019c5284031884a0c8c3e88025a72e0a0200fc0031b660082009c041003e00940188aff004a062c01f8013000600dc00f803107de073451680390069004e001801d004a00dc1f7801f006200fc0098b0115f62b642f884390bba166c0274013804a00c400f8003006e0fbc01f804b17d2000c01b8705058602d4009404b803a2fac5a987390bba166c0ba403f806e1f7c00f804b004900de01f801f004a00c40e6803717e62bfc28a8983145a2fb201fc01f004a00c4001803f220a015457f8be916a217742cd820280ab00745808bf517d61ce419085dd041d00fe01b801f004a00c45f98bd715fe2fa428a859b130601545f64037803e0094018802f803a2fda00fc003007e00bc012801f0e1621cc4348811006e2c7a00fc003003a009400f83ef006e00bc1e28ae7062a119c43988691022)))) (q (q (ReplayFast.packedGroup 6 0x7c04e80430c0a07ec01c803307ea0062021c3f52b2e22ec12140199176006201cc02f00b603040288043009200e4051818e80930304021805100b60124029803303360a8c9af40538f3e1ee4019819b00f616140bd808501da3a8c75384ab1d41012602d80c100a2010c019819b0c0a0124ad0818f0d660a94285850301ae1cec07480bc809301ec060804300a2016c02480330336007c051803901fe035c074808500a6049c74c40538066066c060804300b6014403d80a30072007c02480ff01ae03a408384bd00a6049e397948b0655041e06080510086399a07fccc507be03b477b8ef5097a132c75040a38c0a13e488c405b8182012402880430066066c07f87c30b9600bc3f2805b11ca128405191b303f1016e35886b300b503fe01985eb0c0a073c2b791c0818301ec00f809d2b2e0bd2051c4a109f2335c02d409d806616943028139024e0a342f481df16950266186853e8067037404c80c1003e01ec0e78033014600f42398a2d27f608f40a18107013e035404e83c101fd041e083946f0129041e08580e31e59028e051801f00f6073c04680210216036651695ca8147030404c8033060a015a04cc07b27f607fc00f81cf0132027c05180d5013628b421a83bf0c76027204cc41f03fe01ec0e78a2d011a02cc004805702160262060c0c1015200ea060c03b01820c6403d81cf145a02340598ce71056203c207802e81a7043404e40c180f60234210801f01822fcc08581d7104e21b43ae81068183007ca4e802100ae0bfca4e84210216075c415884d00ae09ec34540b98612015a05ac4910de101de051807727ca02d204cc5e1017101ee9fa807b02d216b40e181bf019a0d9c069822d01324f1205cccbf097501ee68f9497076a0f541ed81690c0a1e8c92485ad0e6616ac04c8d9f05c60dfc9f984310b0a4fd427c81f101d201ec004812b017203040978233014501ee1ea807701b201ec119812f9f863f0425e8fbc82571f4c05c80c102c602d404288710466210c7e18fc1099209d2060c00b00f61f4c06040b981b203543e980b88253194ca0481c4824b33d43708918824703843f241218786027a08fc3bd2456287a08ec11d0dea12fc47e411d8dea047426084a91d7d047675c84b521c5045e21987ee820f012c3f08c42817b02f47498e98817b237426284b9214d00f602b83230076007c01e832708e6045c19182fb0096008404682151f4e1f641dc803f018e047c027811d0bf2007c010821501ba02a476d80bd1f5a144c01740bd81ba02a400f80210a1a00bc05e810727cd047e22493f702ce320c0ab83430f420a2ca1381c2823b00142f5803518a6047c26c86a2807b07fc08b847308e2013c04081eb2bce321c0c58c892462538473287b705b200f41d18e58822f11cc191801f08e2305401d931726ee4dcc917802101ba1c8405480b302263b6476b826d1c61018e7988e6523624e2202cc29300c610341fd80590d860ae4a0841158fb600fa088c30908360724054815b0041041e20f83b51012202c88888271096075c082834f03760a6c0a583eb03e5040606e841b086651ec02740ff83160754ab8400180023dda07ec001158103ee00082188017000400540f1800227f2076c001252d03a6000951c81cf0004a9e40e58002507a071c001291d0386000917081bf000457740dd80022b3206dc001171d03660008aa281ab00045e640d180023022065c00117f9031e0008c1c8187000460f40c18002312205dc001149502e60008c0e816b00045d740b380023192057c00118d902b60008b04814f000457e40a5800228f204fc001144902760008be6813700045e9409780022fc204ac0011465023e00089ec811b000452c408980022aaa03ec001159d01ee0008ab680f3000454c407780022a2203ac001173901ce0008c4080cf0004599406580022efa02ec00118b1016e3e287c7019d015e0008bbc80ab000463a800129c62cc2025c00118e501160008b2b16664d6c5774041800a00d42d68927001200c60188005006a16b449340318002001401a85ad220a00c404c804127a200dc7bb80548083441400280350002573c3f2804f008a01044359111007e09fc01380570e7a012a02bc3d50e7a0b5a02ac03b16620004232886b10a22ef468780c504f6170491283830db6051c60e404f80022cc2025c5ad023901160008d2116f501064359111221a14a401fc00118e900ee0008b7a807319ac07e80390fce13048744039899a47e201bc001100100c60008b4c805f000462b402b80022eea013c001018a2ef2012c0012af500169858d6f00022fbc0008025000a009c3ec8c1d18ea0ce41dc95b900762cc2013c001004a34cc002896b064e3194639915f2b5202c40b087a10f3e315c2c786ad201d00960008005004a1f2400487e5004e30741c795a6804f000421c85f5012e0f54598802716f60f0c0b1886b22224af405f914f0002348c114822726ee4c5c9b99365245e18cc00880ed18ca011483087ea804b0004002800918ea569c00084170bee4b540928c1c800b00949e68005170a00943f08415220a00949e6800515fe2f5c9198012804b0014011c01f004300045f7401f80020622002c4150009006e000916e800b006c3ee8001000a2ef200ec309086a4dec9654005800a1f7400d40058002001421a8b312596) (q (ReplayFast.packedGroup 6 0x8406e87d50e0a00fc9f2882522224e4c00a804300ad019e0048041009e009c046405d874a007c882807d03360244033800d00b901f60cd804080cb0f24032405da406398a015c07d01b9004e00487d501ba106c3c4800f0002012c00f8035064201ec010812d002621ac027885112164d2c08480bf05a5000696a801f00ba1f54000800927f600d4928802b08ce21bc003814b00e6023203ec10b00450006004801f002e0004231886b2222003c0278057011a5734057407380e601f40d34099811a008405980c701ba0eec20f8d19273202bc412800f222200fca5f80a2812f1f84046409594be1f5c04640398072032c1dd809a80cf07fc18d821280cb047c915806480930254024804b0632019a04ac7df009301240158705002a0024184807a8093012400483210029023e00787e48117029c8dd80d4810f0c7c0254005800a00d203ac1ff00ad00ae015804b061a01d2042cd2f1e560ad48b34083814202a48af80dc8103003c01f407b8092015a006c085001901de289800c80e7165c00640618966003202cc4cd00190096a17805880370b94913400f8fae020430187870036169492385210116006401285e700c232043af8759001e0b9c0bf40619a3a006a012c2450037006400d80810fb21e1c9e887d500560004012801708ca21ac4369111104e01dc030807300960004015807b029607bc027407baa16125c0068513066645d2030c01708ca21c4407804b011a013c06280990019009600d93d1000202043ec804100c2009404640618f921e1c014855706f61de4486888d028e1f54025801b27a200ac3ec9105001a0cc42898fd309fa13dc7818fd100c21a1c24f4039807201ea040c7d7003d01f6043800c80bb017409080a480f702541db809e80f30474006406d803e008410a83c7011a019e005803a805f1c1400a400d805e1f84614802f0fae317c0068c5b0fba00ba006c06d039e0c7421c802f001a019c55d912f08ca21ac436910d104e2eac9ad8dbd006a16e403d8a2d00f2076a036cb1f00da2aec0e3802f0bf6145c4ec875110d634ec5b5406d963e0c7421c841b08ca01b44354079989a0434524406d93b200ba033c3a5005d01961e08bc680bb0f241e3809a806300c4047809f022602ea018c0fd01a601e2013c02708ba1c1401840278172008c21b845f10d644443ea805d00ca009c13f405d878a105c40380350c0210dc22f8871101e21ac88880c51dfe4e4c2dc82f300fa073402e808301de03cc050850d25be17aca03861c8063010c036400b803e002c04087d9006200f423983290646012c03380ad29c6030a033c097014e019c1dc946f0dc2546204bc233018a538c04b8f0480631f6401f80810062002c00f8449009e0a0c063842529ca17e4010838d006a0ee419c92810b5a03dc3008644806302043ec800b0fbe012c01880ad0186538c06d403180ae007c00580810fb21f7c025831f07ba08cc04e806700621b849cf8fda813b08cc18f80c529c651c404bc3b9012d02063ec80808113538c01f40818016109445383290096015401e400ba992007c2fe83290fb2012c01e82fb1a3e00d4044800b012e020406a4089889618248e0814b03fe532468f8035084a1f7c3ec939700960bec01e809d0772034406186ad0111027604e86ad01a202ac02e409d81ce022406180fb00ba0ce41c580850c4e2182044c6e101924d6c4e680d08103144c356812480e703140274031814e0ee41ee905c802f005c04d841b00f1005e20b841f01110056039808d009602043ef80c7002a013c21e801f00420ee400480310636040406e80af0fa6005a00ac01f00421f5401f843f0fbe0024018831b082e045c06e886b0fa62174059815d015e22e40a580148103012c039808d00ae038c04083dd018e007c01083b9013a013c11e8fba813b015c071808107ba0c14063843b003e00841dc83390396068c06280af28e209541948da100765664429819e81030c14063843b003e00841dc8339001200c420b80dd0fa6045c09480b310d616cc888885d0716052c040804f272602da040c769276a02bc3b9958f007d01ce04e8073018e0024027801f0042020402580b5016f1f5401f40b58ee60c6c13b40a38032013a04ec07300961f6c01f80c7009e007c0108dc1010300640574073809601b408a80c7003e00841dd814d087a17e46c780af00e602040d0810f002f005c0594073818e053421e801f00420ce41dd94bf106a217c071838a80db012c0638009003e008420b87d5127e00fa02dc1c9082e016a031c3c70102018a02dc0a902b5014e08580a91e5e0ba476f40158b66115400a40518bc61cb2021c00900861f5401f8439003e0084024808d02c621bc003831b078a105c4038035002e02cc267802e8093007c01080430012012419283d5063619ca024c009003e010406e803b015200ec01083d50786086a021d2d50fc900e61df83c501a900ce0198075088601ca019c439086a019200cc0190a3200cc2f58605039e071c09884df0bb21b9c3758527041a033c05a8486803300cc0cd8605039e1f943e18459035e006408c85eb09be15bc18582992aea149c05b806c803300cc0cd87e5093a0062012c02f004202cc0128417021e167425b40198066066c3f287870b4605e44e380190c0a15fc2e485a103c5006601c807b0066) (ReplayFast.packedGroup 5 0xb6002814b07ba1f64016939708ea112402b804f006f004c02540338392008c02581eb0063006401f8867007500b6002800b006500ae2138d330059006e03b804a800f001400580330092001a009c95d007d003e005804900460d240a98fa5000f01b47e640058246007c010845d0fca004c00080c708ba023c00187e50f92025400280dd08360edc9d0886d104e4f9400981030165000e00181eb0035000e00180090046001c00c80030fca012c190800f006a530413b4007801e00d400f80030062012c388886f000e01cc007803502a2052c025801f000600c4388886b221a00ac00980448057012c388886b221a003c01a92510055006600c804e8063062c01c83c50002029a00dc0030026006a015c00103d6012c061935b19c200c200dc7e500071f640018023001e00d401f804f1b82006600080c68007007c00c802b001e00d40c5804b03d6053c3ec800300ba006a001c03707a6111c0c5801901ba000c025401b9ef6006c7974037801e00d43ec803f29ca031a00cc00f0316012c0cd803700a603c40c1831f1ef5003e00c804f011e010c007818b00aa00ac00f804b07a6021c02d805d811200f202dd42101b1000e17d800280ab023c029c0370e4d010e040808f0096538c00f818b007a010c06e802b0046026420f85a50ba220940eb80a1198228b2021c04b29c600f40c58427001a015c22486c7063e398ca7e806b00bd00de3f087df007a012c3ec819b00a9004e009801f0082023400780350012013c3ab80208027012c009832101c1004e00f801700260374007803501c20394232886b2222022c027855b018d00b68af92d9117602c407c9215005a05b4002402f801e1f946e4802e806700f43ef92d68063037c06d800180021f64000805d0025000e00f802108ea109401d831900a50006000801f00420f4c0cd94c9012e00ac03140018fca5274000803b00660024001801f006233bc43680370042015c02d805d01b900c601083c5011900063f2800108a21b5430489090a32470406681b506b9000ea2d800300021f9401880a1296d00c60198001003e124c002801701ba01240b380210012058c4368871104e203c0eb81050ff601fcade80ee8007000c0008493000a037400f803b0012015c088886d01d5000e001800180ba5324018804300021f92018d4c90032007c0cd8031012e00d4059819b01ba008c20f93990b2207b2021c7df005f007c010800900fa0234059802f00860f14087806701ba4f949fd8829006a001c2c894a080fb1c1400a801f016600843ea807d003e010406e803300921f4c004407da8b6010a033c05d0087007c033804f0166))) (q (ReplayFast.packedGroup 4 0x71c94e40178036005c016801d001a377c3368008802f00b400e804d233618dc8f681c7003600cc2738017006100ce0e78030805b47c400e80790ae64a6c8c888f312ae47b40e3802c806300340c1402f801200b4026919b0c6e18cc14f852c80030214000402d80a20002015c4ff0001009e2a180008047046c000402199e2000200fc61f000100762d78000803716a400040198bf6000200bc5ff0001005628b800080271f84000400f8bc60002006c5b50001002e4938000801331e400040078c4a0002002c065023d000e3c195808003000c3ef800900061c1400a801f000a010400b8001005e00d4010804f00f60f0c00e400586f6000c04680270031000e001808d000a1f64006800708da00f4005930f009d002e044804a800f001400683dd000e54dc00781b2800f004c006800507ba0014005804900460d240638007052a495c7d24013800a0f74007c7a1001e0012006c01b0296001401183490fb2012c01580dd005a003400982af006a008c0e4800500161f64018804a801b0abc01a85b3001a01d4027400d800a00f402487d91faa00140058049007e00ec11b80831012003407a402d80460d24002802b01ba052c3ec802d07ea0fe4238803300ea015c027803f0fa220949f280b280670374002800b006e013c68f80330069) (q (ReplayFast.packedGroup 3 0x40ac7438da700010016002806f00d2008a002c00d1196003c2768003800e003400d8035000a1edc3d08003005200242b08ffb1ffe01647348047261a008a004cf7f1f0a01847c040058036003447980090812100c67c83a90009002600d801d0012004433681c7005d002600d801d001e129c94a863f0c66008423d8030800b00749b0800d1b6a0fec204836f002600146aa400380361eec0e3801d004e1a5c0168003001e006401180710065000e0168017003a009c00681c70d2e007c0118009005601c4012891305ca0e4c228800323d900ce026919b0e3218dc0494027803a009c69b9191103200848f6800f0063) (ReplayFast.packedGroup 0 0xb0f7600543db801b0006001403c88f3003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36681 : (runProg 6 (evenMask 217) (s36681,get4 s36681 0) p36681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h62 h72 h80 h84 h100 h102 h103 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s36681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,(R (R Z7459 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z776,(R (R Z4935 u62 62) u126 126),Z776,Z776⟩,⟨(R u93 Z1490 93),(R (R Z5661 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6576,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u20 (R u8 Z158 8) 20),Z3639,Z7593,(R u20 (R u8 Z158 8) 20)⟩,⟨Z1065,Z5103,Z1065,Z1065⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5964,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z6808,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3847,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1205,Z5246,Z1205,Z1205⟩,⟨(R u103 Z2022 103),Z6172,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2833 103),(R (R Z7069 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z560,(R (R Z4415 u62 62) u126 126),Z560,Z560⟩,⟨Z1370,Z5509,Z1370,Z1370⟩,⟨Z2237,Z6354,Z2237,Z2237⟩,⟨(R u124 Z3028 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3434,(R (R Z7486 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z927,(R Z4981 u100 100),Z927,Z927⟩,⟨(R u29 Z1508 29),(R (R Z5703 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2472,Z6664,Z2472,Z2472⟩⟩,⟨⟨Z247,Z3710,Z7637,Z247⟩,⟨Z1121,Z5131,Z1121,Z1121⟩,⟨(R u103 Z1808 103),Z5996,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2626,Z6829,Z2626,Z2626⟩⟩,⟨⟨Z488,Z3884,Z488,Z488⟩,⟨(R u8 Z1221 8),(R Z5276 u100 100),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 Z2110 109),Z6224,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2872,Z7121,Z2872,Z2872⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4547 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1396,(R (R Z5540 u62 62) u126 126),Z1396,Z1396⟩,⟨(R Z2266 u60 60),Z6407,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7370,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3508,Z7516,(R u65 Z62 65)⟩,⟨(R Z985 u84 84),(R (R Z5010 u62 62) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1567 29),Z5746,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),Z6736,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3758,Z7694,(R u8 Z302 8)⟩,⟨Z1147,Z5173,Z1147,Z1147⟩,⟨Z1831,(R (R Z6042 u16 16) u80 80),Z1831,Z1831⟩,⟨(R Z2731 u101 101),Z6856,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z507,Z4143,Z507,Z507⟩,⟨(R u93 Z1287 93),Z5426,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,Z6284,Z2171,Z2171⟩,⟨(R u49 Z2895 49),Z7202,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z615,Z4680,Z615,Z615⟩,⟨(R u20 Z1421 20),(R (R Z5582 u62 62) u126 126),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2304 45),Z6456,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7415 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3577,Z7570,(R u1 Z101 1)⟩,⟨(R u20 Z1003 20),Z5059,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1628 u64 64),(R (R Z5841 u62 62) u126 126),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2548,(R (R Z6780 u16 16) u80 80),Z2548,Z2548⟩⟩,⟨⟨(R u8 Z359 8),Z3810,Z7734,(R u8 Z359 8)⟩,⟨Z1181,Z5215,Z1181,Z1181⟩,⟨(R u102 Z1965 102),Z6094,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2796,(R (R Z6935 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z541,(R (R Z4248 u62 62) u126 126),Z541,Z541⟩,⟨Z1342,Z5459,Z1342,Z1342⟩,⟨Z2209,(R (R Z6318 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u124 Z2987 124),Z7236,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4732 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1468 29),(R Z5613 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),Z6520,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z7434 u16 16) u80 80),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3392,(R (R Z7464 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4954,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5667 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6588,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3645,Z7605,(R (R Z188 u72 72) u84 84)⟩,⟨(R u93 Z1082 93),Z5110,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1736,(R (R Z5972 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u49 Z2590 49),Z6813,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z466,Z3854,Z466,Z466⟩,⟨(R u8 Z1209 8),Z5257,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6184,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2844,(R (R Z7075 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z564,(R (R Z4463 u62 62) u126 126),Z564,Z564⟩,⟨Z1380,(R Z5522 u100 100),Z1380,Z1380⟩,⟨Z2241,Z6362,Z2241,Z2241⟩,⟨(R u124 Z3032 124),Z7318,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,Z7494,(R u65 Z31 65)⟩,⟨(R Z931 u84 84),Z4990,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1531 93),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),Z6680,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3721,Z7644,(R u8 Z261 8)⟩,⟨Z1127,Z5141,Z1127,Z1127⟩,⟨Z1819,Z6004,Z1819,Z1819⟩,⟨(R u20 Z2641 20),Z6833,(R u20 Z2641 20),(R u20 Z2641 20)⟩⟩,⟨⟨Z495,Z4051,Z495,Z495⟩,⟨Z1242,Z5297,Z1242,Z1242⟩,⟨(R u109 Z2122 109),Z6244,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2876,Z7180,Z2876,Z2876⟩⟩,⟨⟨(R Z591 u16 16),(R Z4568 u100 100),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1407,(R Z5547 u100 100),Z1407,Z1407⟩,⟨(R u124 Z2274 124),Z6420,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3088 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,Z7524,(R u65 Z66 65)⟩,⟨(R u20 Z991 20),(R (R (R Z5019 u62 62) u100 100) u126 126),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1581 93),(R Z5769 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z6751,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3762,Z7703,(R Z326 u39 39)⟩,⟨Z1155,Z5179,Z1155,Z1155⟩,⟨Z1835,Z6054,Z1835,Z1835⟩,⟨(R (R Z2759 u38 38) u62 62),Z6867,(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨Z511,Z4175,Z511,Z511⟩,⟨Z1307,Z5432,Z1307,Z1307⟩,⟨Z2182,(R (R Z6296 u16 16) u80 80),Z2182,Z2182⟩,⟨Z2942,Z7208,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4689,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u20 Z1430 20),(R Z5588 u100 100),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2314 109),Z6472,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,(R (R Z7420 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,Z7576,(R u65 Z115 65)⟩,⟨(R u20 Z1007 20),Z5066,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5849,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3816,Z7748,(R u8 Z366 8)⟩,⟨Z1190,Z5224,Z1190,Z1190⟩,⟨(R u102 Z1969 102),Z6114,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2817,(R (R Z6944 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z545,Z4326,Z545,Z545⟩,⟨Z1349,(R Z5466 u100 100),Z1349,Z1349⟩,⟨Z2217,(R (R Z6323 u16 16) u80 80),Z2217,Z2217⟩,⟨Z2999,Z7241,Z2999,Z2999⟩⟩,⟨⟨Z722,Z4909,Z722,Z722⟩,⟨(R u29 Z1473 29),(R (R Z5636 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2362 109),Z6536,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3318,(R (R Z7438 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,(R (R Z7469 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4964 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1498 93),(R (R Z5691 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2456 u64 64),Z6630,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3654,Z7614,(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1096,Z5115,Z1096,Z1096⟩,⟨(R u102 Z1757 102),Z5980,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2604 113),Z6818,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z476,Z3861,Z476,Z476⟩,⟨(R u20 (R u8 Z1213 8) 20),Z5263,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨(R u8 Z2048 8),Z6196,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2853,Z7088,Z2853,Z2853⟩⟩,⟨⟨Z569,Z4490,Z569,Z569⟩,⟨Z1384,Z5528,Z1384,Z1384⟩,⟨Z2246,Z6380,Z2246,Z2246⟩,⟨Z3038,Z7325,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,Z7499,(R u1 Z36 1)⟩,⟨Z936,Z4996,Z936,Z936⟩,⟨Z1553,Z5734,Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z6714,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3729,Z7654,(R u102 Z282 102)⟩,⟨Z1134,Z5147,Z1134,Z1134⟩,⟨Z1823,Z6014,Z1823,Z1823⟩,⟨(R u124 Z2659 124),Z6837,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z499,(R Z4083 u100 100),Z499,Z499⟩,⟨(R Z1251 u72 72),(R (R Z5305 u62 62) u126 126),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2150,Z6256,Z2150,Z2150⟩,⟨(R u128 Z2880 128),(R (R Z7191 u16 16) u80 80),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z600,(R (R (R Z4583 u62 62) u100 100) u126 126),Z600,Z600⟩,⟨Z1411,Z5568,Z1411,Z1411⟩,⟨Z2281,Z6430,Z2281,Z2281⟩,⟨(R u124 Z3092 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,Z7546,(R u65 Z70 65)⟩,⟨(R u20 Z995 20),Z5041,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u93 Z1591 93),(R Z5774 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z6756,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z343,Z3767,Z7714,Z343⟩,⟨Z1170,(R (R Z5188 u62 62) u126 126),Z1170,Z1170⟩,⟨Z1840,Z6068,Z1840,Z1840⟩,⟨(R u102 Z2772 102),Z6893,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z522,Z4200,Z522,Z522⟩,⟨Z1322,(R (R Z5441 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2186,(R (R Z6303 u16 16) u80 80),Z2186,Z2186⟩,⟨(R (R Z2968 u60 60) u62 62),Z7216,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4703 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1445,(R (R Z5596 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u109 Z2320 109),Z6484,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,(R (R Z7425 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,Z7581,(R u65 Z125 65)⟩,⟨(R u20 Z1011 20),Z5088,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u128 Z1647 128),(R (R Z5862 u62 62) u126 126),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u113 Z2556 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3822,Z7776,(R (R u8 Z377 8) u16 16)⟩,⟨Z1196,Z5231,Z1196,Z1196⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6130,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨Z2822,Z6975,Z2822,Z2822⟩⟩,⟨⟨Z550,Z4356,Z550,Z550⟩,⟨Z1355,Z5490,Z1355,Z1355⟩,⟨Z2223,(R (R Z6330 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3017,Z7246,Z3017,Z3017⟩⟩,⟨⟨(R Z746 u16 16),Z4920,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1477 29),Z5646,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),Z6546,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3323,(R (R Z7445 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,(R (R Z7477 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z901,Z4975,Z901,Z901⟩,⟨(R u29 Z1502 29),(R (R Z5696 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6644,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3665,Z7628,(R u65 Z221 65)⟩,⟨Z1114,Z5122,Z1114,Z1114⟩,⟨(R Z1786 u39 39),Z5988,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2614 113),Z6822,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z482,Z3880,Z482,Z482⟩,⟨(R u8 Z1217 8),(R Z5270 u100 100),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6212,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2867,Z7111,Z2867,Z2867⟩⟩,⟨⟨Z579,(R (R Z4508 u62 62) u126 126),Z579,Z579⟩,⟨Z1389,Z5535,Z1389,Z1389⟩,⟨Z2253,Z6392,Z2253,Z2253⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7341,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,Z7510,(R u1 Z42 1)⟩,⟨Z980,Z5005,Z980,Z980⟩,⟨(R u29 Z1557 29),(R (R Z5741 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),Z6723,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3737,Z7685,(R u102 Z292 102)⟩,⟨Z1143,(R Z5153 u100 100),Z1143,Z1143⟩,⟨Z1827,Z6022,Z1827,Z1827⟩,⟨(R u49 Z2682 49),Z6842,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z503,(R (R Z4115 u62 62) u126 126),Z503,Z503⟩,⟨(R u29 Z1255 29),Z5419,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2157,Z6272,Z2157,Z2157⟩,⟨(R u128 Z2884 128),(R (R Z7195 u16 16) u80 80),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z611,Z4659,Z611,Z611⟩,⟨(R u20 Z1415 20),(R (R Z5575 u62 62) u126 126),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2297 45),Z6440,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7411 u16 16) u80 80),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,Z7561,(R u1 Z89 1)⟩,⟨(R u20 Z999 20),(R (R Z5049 u62 62) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u93 Z1595 93),(R Z5782 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2528 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3776,Z7727,(R Z347 u72 72)⟩,⟨Z1175,Z5209,Z1175,Z1175⟩,⟨(R u102 Z1961 102),Z6078,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2782 u126 126),Z6911,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z535,Z4239,Z535,Z535⟩,⟨Z1330,Z5450,Z1330,Z1330⟩,⟨Z2197,(R (R Z6310 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u124 Z2975 124),Z7224,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4716 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u124 Z1452 124),Z5607,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6508,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R Z7429 u16 16) u80 80),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,Z7585,(R u65 Z129 65)⟩,⟨Z1042,Z5095,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5954,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z6799,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z434 65),Z3830,Z7849,(R u65 Z434 65)⟩,⟨Z1200,(R Z5237 u100 100),Z1200,Z1200⟩,⟨(R u103 Z2010 103),Z6154,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2829 103),Z6989,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z556,(R (R Z4364 u62 62) u126 126),Z556,Z556⟩,⟨Z1359,Z5499,Z1359,Z1359⟩,⟨Z2231,(R (R Z6342 u16 16) u80 80),Z2231,Z2231⟩,⟨(R Z3022 u60 60),(R (R Z7294 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z771 u80 80),Z4930,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1486 93),Z5656,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z6560,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3327,(R (R Z7451 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R (R Z7461 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4936,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1491 93),Z5662,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z6578,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u8 Z159 8),Z3641,Z7598,(R u8 Z159 8)⟩,⟨(R u93 Z1070 93),Z5104,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5966,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z6810,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z455,Z3848,Z455,Z455⟩,⟨(R u20 Z1206 20),Z5247,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 (R Z2024 u101 101) 103),(R (R Z6174 u16 16) u80 80),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2835,(R (R Z7070 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z561,(R (R Z4416 u62 62) u126 126),Z561,Z561⟩,⟨Z1374,Z5516,Z1374,Z1374⟩,⟨Z2238,Z6356,Z2238,Z2238⟩,⟨(R u124 Z3029 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3437,Z7489,(R u65 Z28 65)⟩,⟨Z928,Z4984,Z928,Z928⟩,⟨(R u93 Z1527 93),(R (R Z5707 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u128 Z2473 128),Z6666,(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨(R u8 Z249 8),Z3716,Z7640,(R u8 Z249 8)⟩,⟨Z1122,Z5133,Z1122,Z1122⟩,⟨(R u103 Z1809 103),Z5998,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2628,Z6830,Z2628,Z2628⟩⟩,⟨⟨Z489,Z3885,Z489,Z489⟩,⟨Z1229,Z5292,Z1229,Z1229⟩,⟨(R u109 Z2115 109),Z6226,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2873,Z7125,Z2873,Z2873⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4548 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1400,Z5541,Z1400,Z1400⟩,⟨(R Z2268 u60 60),Z6408,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R (R Z7398 u16 16) u80 80),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3512,Z7519,(R u65 Z63 65)⟩,⟨(R Z986 u84 84),(R Z5014 u100 100),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1568 29),(R (R Z5748 u62 62) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z6740,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3759,Z7695,(R u8 Z305 8)⟩,⟨Z1148,Z5174,Z1148,Z1148⟩,⟨Z1832,Z6046,Z1832,Z1832⟩,⟨Z2734,Z6857,Z2734,Z2734⟩⟩,⟨⟨Z508,(R Z4151 u100 100),Z508,Z508⟩,⟨(R u93 Z1292 93),Z5427,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2176,Z6286,Z2176,Z2176⟩,⟨(R u113 Z2927 113),Z7204,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4685 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u20 Z1424 20),Z5583,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2305 45),Z6460,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7416 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,Z7571,(R u1 Z102 1)⟩,⟨(R u20 Z1004 20),Z5060,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5842,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3811,Z7735,(R u8 Z360 8)⟩,⟨Z1182,Z5218,Z1182,Z1182⟩,⟨(R u102 Z1966 102),Z6102,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2810 u39 39),(R (R Z6938 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z542,Z4252,Z542,Z542⟩,⟨Z1344,Z5460,Z1344,Z1344⟩,⟨Z2210,(R (R Z6320 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u124 Z2988 124),Z7238,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4904,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1470 29),(R (R (R Z5615 u62 62) u100 100) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6524,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u128 Z3310 128),(R (R Z7435 u16 16) u80 80),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3393,(R (R Z7465 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4955,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1495 93),(R (R (R Z5670 u62 62) u100 100) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),Z6592,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3647,Z7610,(R (R Z189 u72 72) u100 100)⟩,⟨(R u93 Z1083 93),Z5111,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1737 u38 38),Z5974,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2591 49),Z6814,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z471,Z3855,Z471,Z471⟩,⟨Z1210,(R Z5258 u100 100),Z1210,Z1210⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6188,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2846,(R (R Z7076 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z565,(R (R Z4464 u62 62) u126 126),Z565,Z565⟩,⟨Z1381,Z5525,Z1381,Z1381⟩,⟨Z2242,Z6364,Z2242,Z2242⟩,⟨(R u124 Z3033 124),Z7320,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,Z7495,(R u65 Z32 65)⟩,⟨(R Z932 u84 84),Z4991,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1532 93),(R Z5716 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2496 49),Z6692,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z264,Z3722,Z7645,Z264⟩,⟨Z1128,Z5143,Z1128,Z1128⟩,⟨Z1820,Z6006,Z1820,Z1820⟩,⟨(R u20 Z2644 20),Z6834,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z496,Z4068,Z496,Z496⟩,⟨(R (R Z1248 u72 72) u84 84),Z5298,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z2128 109),Z6248,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u128 Z2877 128),(R (R Z7188 u16 16) u80 80),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z593,(R Z4575 u100 100),Z593,Z593⟩,⟨Z1408,(R (R (R Z5549 u62 62) u100 100) u126 126),Z1408,Z1408⟩,⟨Z2275,Z6424,Z2275,Z2275⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7402 u16 16) u80 80),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,Z7532,(R u65 Z67 65)⟩,⟨(R u20 Z992 20),Z5037,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1582 93),(R Z5770 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),Z6752,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z340,Z3763,Z7705,Z340⟩,⟨Z1158,(R (R Z5181 u62 62) u126 126),Z1158,Z1158⟩,⟨Z1836,Z6056,Z1836,Z1836⟩,⟨(R u102 Z2763 102),Z6881,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z512,(R (R Z4183 u62 62) u126 126),Z512,Z512⟩,⟨Z1315,(R Z5433 u100 100),Z1315,Z1315⟩,⟨Z2183,(R (R Z6298 u16 16) u80 80),Z2183,Z2183⟩,⟨Z2946,Z7212,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4692,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1440,Z5592,Z1440,Z1440⟩,⟨(R u109 Z2316 109),Z6474,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3233 u64 64),(R (R Z7421 u16 16) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,Z7578,(R u65 Z116 65)⟩,⟨(R u20 Z1008 20),Z5069,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1637,(R (R Z5852 u62 62) u126 126),Z1637,Z1637⟩,⟨(R u113 Z2553 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3818,Z7763,(R u8 Z369 8)⟩,⟨Z1193,(R Z5225 u100 100),Z1193,Z1193⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6118,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u103 Z2819 103),Z6960,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z546,(R Z4332 u100 100),Z546,Z546⟩,⟨Z1350,(R (R (R Z5471 u62 62) u100 100) u126 126),Z1350,Z1350⟩,⟨Z2219,(R (R Z6324 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3011,Z7243,Z3011,Z3011⟩⟩,⟨⟨Z724,(R Z4911 u100 100),Z724,Z724⟩,⟨(R u29 Z1474 29),Z5637,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6540,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3319,(R (R Z7440 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,(R (R Z7470 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z883,Z4968,Z883,Z883⟩,⟨(R u93 Z1499 93),Z5692,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2457 u16 16),Z6632,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3656,Z7615,(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1107,Z5116,Z1107,Z1107⟩,⟨Z1758,Z5982,Z1758,Z1758⟩,⟨(R u113 Z2605 113),Z6819,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z478,Z3866,Z478,Z478⟩,⟨(R u20 Z1214 20),Z5264,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u8 Z2049 8),Z6200,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2864 u64 64),Z7096,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z573,Z4492,Z573,Z573⟩,⟨Z1385,(R (R Z5530 u62 62) u126 126),Z1385,Z1385⟩,⟨Z2247,Z6382,Z2247,Z2247⟩,⟨Z3043,Z7330,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,Z7501,(R u1 Z37 1)⟩,⟨(R u20 Z941 20),Z4997,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1554 29),(R (R Z5736 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3730,Z7660,(R u102 Z283 102)⟩,⟨Z1137,(R Z5150 u100 100),Z1137,Z1137⟩,⟨Z1824,Z6016,Z1824,Z1824⟩,⟨(R u124 Z2665 124),Z6839,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z500,Z4107,Z500,Z500⟩,⟨(R (R Z1252 u72 72) u84 84),Z5306,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2151,Z6266,Z2151,Z2151⟩,⟨(R u128 Z2881 128),(R (R Z7192 u16 16) u80 80),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z601,(R (R (R Z4584 u62 62) u100 100) u126 126),Z601,Z601⟩,⟨Z1412,(R (R Z5570 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u124 Z2284 124),Z6432,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3093 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3538,Z7548,(R u65 Z71 65)⟩,⟨(R u20 Z996 20),Z5042,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u93 Z1592 93),(R Z5775 u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z6757,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3769,Z7715,(R u103 Z344 103)⟩,⟨Z1171,Z5189,Z1171,Z1171⟩,⟨Z1842,Z6070,Z1842,Z1842⟩,⟨Z2773,Z6894,Z2773,Z2773⟩⟩,⟨⟨Z524,Z4211,Z524,Z524⟩,⟨Z1323,Z5442,Z1323,Z1323⟩,⟨Z2187,(R (R Z6304 u16 16) u80 80),Z2187,Z2187⟩,⟨(R (R Z2969 u60 60) u62 62),Z7217,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4704 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1446 124),Z5603,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2321 109),Z6496,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,(R (R Z7426 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,Z7582,(R u65 Z126 65)⟩,⟨(R u20 Z1012 20),Z5089,(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨(R u128 Z1650 128),(R (R Z5864 u62 62) u126 126),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2557 113),Z6793,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3823,Z7797,(R (R u8 Z378 8) u16 16)⟩,⟨Z1197,(R (R Z5233 u62 62) u126 126),Z1197,Z1197⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6136,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u103 Z2823 103),Z6982,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z551,(R (R Z4361 u62 62) u126 126),Z551,Z551⟩,⟨Z1356,(R (R Z5492 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2224,(R (R Z6332 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3018,Z7255,Z3018,Z3018⟩⟩,⟨⟨(R Z747 u16 16),Z4925,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z5648 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2386 45),Z6548,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3324,(R (R Z7446 u16 16) u80 80),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,(R (R Z7481 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z902,(R (R Z4977 u62 62) u126 126),Z902,Z902⟩,⟨(R u29 Z1503 29),Z5697,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6648,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3668,Z7630,(R u65 Z226 65)⟩,⟨Z1116,(R (R Z5125 u62 62) u126 126),Z1116,Z1116⟩,⟨(R Z1788 u39 39),Z5990,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),Z6823,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z483,Z3881,Z483,Z483⟩,⟨(R u20 (R u8 Z1218 8) 20),(R Z5271 u100 100),(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R u102 Z2070 102),Z6216,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u128 Z2868 128),Z7112,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z580,(R Z4515 u100 100),Z580,Z580⟩,⟨Z1391,Z5536,Z1391,Z1391⟩,⟨Z2255,Z6402,Z2255,Z2255⟩,⟨(R u124 Z3080 124),Z7345,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,Z7512,(R u1 Z43 1)⟩,⟨Z981,Z5006,Z981,Z981⟩,⟨(R u29 Z1564 29),Z5742,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z6724,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3739,Z7688,(R u102 Z293 102)⟩,⟨Z1144,(R (R (R Z5155 u62 62) u100 100) u126 126),Z1144,Z1144⟩,⟨Z1828,Z6024,Z1828,Z1828⟩,⟨(R u49 Z2693 49),Z6848,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z504,(R (R Z4116 u62 62) u126 126),Z504,Z504⟩,⟨Z1278,Z5420,Z1278,Z1278⟩,⟨Z2158,Z6276,Z2158,Z2158⟩,⟨Z2885,(R (R Z7198 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4667 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1416,Z5577,Z1416,Z1416⟩,⟨(R u45 Z2298 45),Z6444,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R (R Z7412 u16 16) u80 80),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,Z7564,(R u1 Z91 1)⟩,⟨(R u20 Z1000 20),(R (R Z5052 u62 62) u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1604,(R (R (R Z5784 u62 62) u100 100) u126 126),Z1604,Z1604⟩,⟨(R u49 Z2530 49),Z6767,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3793,Z7728,(R u8 Z354 8)⟩,⟨Z1177,Z5210,Z1177,Z1177⟩,⟨(R u102 Z1962 102),Z6080,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2787,(R (R Z6932 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z536,Z4240,Z536,Z536⟩,⟨Z1332,(R (R Z5452 u62 62) u126 126),Z1332,Z1332⟩,⟨Z2198,(R (R Z6312 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u124 Z2976 124),Z7225,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4720,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u124 Z1455 124),(R Z5610 u100 100),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2329,Z6510,Z2329,Z2329⟩,⟨(R u128 Z3299 128),(R (R Z7430 u16 16) u80 80),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,Z7586,(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),Z5098,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5956,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z6800,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3842,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1201,Z5240,Z1201,Z1201⟩,⟨(R u103 Z2012 103),Z6156,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2830 103),(R (R Z7038 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z557,Z4400,Z557,Z557⟩,⟨Z1360,(R (R Z5501 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2232,(R (R Z6344 u16 16) u80 80),Z2232,Z2232⟩,⟨(R Z3023 u60 60),(R (R Z7295 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z772 u80 80),Z4931,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1487 93),Z5657,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6562,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3328,(R (R Z7453 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R (R Z7462 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4952,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1492 93),(R Z5665 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),Z6580,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u20 (R u8 Z160 8) 20),Z3642,Z7602,(R u20 (R u8 Z160 8) 20)⟩,⟨(R u93 Z1076 93),Z5108,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1712,Z5968,Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6811,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z459,Z3849,Z459,Z459⟩,⟨(R u20 (R u8 Z1207 8) 20),Z5253,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R Z6176 u16 16) u80 80),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2840,(R (R Z7071 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z562,Z4442,Z562,Z562⟩,⟨Z1375,(R (R Z5519 u62 62) u126 126),Z1375,Z1375⟩,⟨Z2239,Z6358,Z2239,Z2239⟩,⟨(R u124 Z3030 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,Z7490,(R u65 Z29 65)⟩,⟨Z929,Z4986,Z929,Z929⟩,⟨(R u93 Z1528 93),(R Z5710 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u128 Z2478 128),Z6668,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z255,Z3718,Z7641,Z255⟩,⟨Z1124,(R (R Z5136 u62 62) u126 126),Z1124,Z1124⟩,⟨(R u103 Z1810 103),Z6000,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u20 Z2635 20),Z6831,(R u20 Z2635 20),(R u20 Z2635 20)⟩⟩,⟨⟨Z491,Z3886,Z491,Z491⟩,⟨Z1231,Z5294,Z1231,Z1231⟩,⟨(R u109 Z2116 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u128 Z2874 128),Z7170,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4563 u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1403,(R Z5544 u100 100),Z1403,Z1403⟩,⟨(R u124 Z2271 124),Z6412,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3086 124),(R (R Z7399 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,Z7520,(R u65 Z64 65)⟩,⟨Z988,(R Z5016 u100 100),Z988,Z988⟩,⟨(R u29 Z1569 29),(R (R Z5752 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),Z6741,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3760,Z7699,(R u8 Z308 8)⟩,⟨Z1152,(R (R Z5176 u62 62) u126 126),Z1152,Z1152⟩,⟨Z1833,Z6050,Z1833,Z1833⟩,⟨Z2747,Z6863,Z2747,Z2747⟩⟩,⟨⟨Z509,Z4164,Z509,Z509⟩,⟨(R u93 Z1293 93),(R (R Z5429 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2177,Z6288,Z2177,Z2177⟩,⟨(R u113 Z2933 113),Z7205,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4687 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1425,(R (R Z5586 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u45 Z2312 45),Z6468,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7417 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,Z7572,(R u1 Z103 1)⟩,⟨(R u20 Z1005 20),Z5062,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5845 u62 62) u126 126),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3813,Z7741,(R u8 Z363 8)⟩,⟨Z1184,(R (R Z5220 u62 62) u126 126),Z1184,Z1184⟩,⟨(R u102 Z1967 102),Z6108,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2813 u39 39),(R (R Z6939 u16 16) u80 80),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z543,Z4314,Z543,Z543⟩,⟨Z1347,(R (R Z5462 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2211,(R (R Z6321 u16 16) u80 80),Z2211,Z2211⟩,⟨Z2992,Z7239,Z2992,Z2992⟩⟩,⟨⟨(R Z720 u80 80),Z4907,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1471 29),(R Z5616 u100 100),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2359 109),Z6528,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 (R Z3314 u126 126) 128),(R (R Z7436 u16 16) u80 80),(R u128 (R Z3314 u126 126) 128),(R u128 (R Z3314 u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3394,(R (R Z7466 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4959,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1496 93),(R Z5671 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,Z6596,Z2435,Z2435⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3649,Z7612,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1091,(R (R Z5113 u62 62) u126 126),Z1091,Z1091⟩,⟨(R u102 Z1755 102),Z5976,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2602 113),Z6815,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z472,Z3856,Z472,Z472⟩,⟨(R u8 Z1211 8),Z5261,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2030,Z6192,Z2030,Z2030⟩,⟨Z2847,(R (R Z7080 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z567,Z4471,Z567,Z567⟩,⟨Z1382,Z5526,Z1382,Z1382⟩,⟨Z2243,Z6376,Z2243,Z2243⟩,⟨(R u124 Z3034 124),Z7321,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,Z7497,(R u65 Z34 65)⟩,⟨(R Z933 u84 84),(R Z4992 u100 100),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1534 93),Z5732,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2500 49),Z6696,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3724,Z7646,(R Z272 u38 38)⟩,⟨Z1132,Z5144,Z1132,Z1132⟩,⟨Z1821,Z6008,Z1821,Z1821⟩,⟨(R u20 Z2647 20),Z6835,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z497,Z4073,Z497,Z497⟩,⟨(R Z1249 u84 84),(R (R Z5301 u62 62) u126 126),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2133,Z6252,Z2133,Z2133⟩,⟨Z2878,(R (R Z7189 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z594,(R Z4576 u100 100),Z594,Z594⟩,⟨Z1409,(R Z5550 u100 100),Z1409,Z1409⟩,⟨(R u124 Z2278 124),Z6426,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z7403 u16 16) u80 80),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,Z7536,(R u65 Z68 65)⟩,⟨(R u20 Z993 20),Z5038,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u93 Z1583 93),(R (R (R Z5772 u62 62) u100 100) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2521 113),Z6753,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3764,Z7710,(R u103 Z341 103)⟩,⟨Z1167,(R (R Z5185 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1837,Z6058,Z1837,Z1837⟩,⟨Z2764,(R (R Z6886 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z518,(R (R Z4184 u62 62) u126 126),Z518,Z518⟩,⟨Z1316,Z5438,Z1316,Z1316⟩,⟨Z2184,(R (R Z6300 u16 16) u80 80),Z2184,Z2184⟩,⟨Z2966,Z7213,Z2966,Z2966⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4701 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1442,Z5593,Z1442,Z1442⟩,⟨(R u109 Z2317 109),Z6476,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3234 u64 64),(R (R Z7423 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,Z7579,(R u65 Z117 65)⟩,⟨(R u20 Z1009 20),(R (R Z5071 u62 62) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u128 Z1641 128),(R (R Z5855 u62 62) u126 126),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u113 Z2554 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3820,Z7769,(R u8 Z372 8)⟩,⟨Z1194,Z5228,Z1194,Z1194⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6122,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2820,Z6964,Z2820,Z2820⟩⟩,⟨⟨Z547,Z4345,Z547,Z547⟩,⟨Z1353,(R Z5472 u100 100),Z1353,Z1353⟩,⟨Z2220,(R (R Z6326 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3012,Z7244,Z3012,Z3012⟩⟩,⟨⟨Z741,Z4916,Z741,Z741⟩,⟨(R u29 Z1475 29),(R (R Z5641 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2382,Z6542,Z2382,Z2382⟩,⟨Z3320,(R (R Z7442 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R (R Z7471 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u20 Z894 20),(R Z4969 u100 100),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1500,Z5693,Z1500,Z1500⟩,⟨(R (R Z2458 u16 16) u64 64),Z6636,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3661,Z7616,(R u1 Z195 1)⟩,⟨Z1108,(R Z5117 u100 100),Z1108,Z1108⟩,⟨(R Z1762 u100 100),Z5984,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2612 113),Z6820,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z479,Z3868,Z479,Z479⟩,⟨(R u8 Z1215 8),(R (R Z5266 u62 62) u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2050 8),Z6208,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2865 u64 64),Z7107,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z574,(R (R Z4506 u62 62) u126 126),Z574,Z574⟩,⟨Z1386,Z5531,Z1386,Z1386⟩,⟨Z2249,Z6384,Z2249,Z2249⟩,⟨Z3044,Z7332,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,Z7505,(R u1 Z39 1)⟩,⟨Z962,(R (R Z5000 u62 62) u126 126),Z962,Z962⟩,⟨(R u29 Z1555 29),Z5737,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z6718,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z290,Z3733,Z7671,Z290⟩,⟨Z1140,(R Z5151 u100 100),Z1140,Z1140⟩,⟨Z1825,Z6018,Z1825,Z1825⟩,⟨(R (R Z2677 u84 84) u100 100),Z6840,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z501,Z4108,Z501,Z501⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5308 u62 62) u126 126),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2152,Z6268,Z2152,Z2152⟩,⟨Z2882,(R (R Z7193 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z605,Z4649,Z605,Z605⟩,⟨Z1413,Z5571,Z1413,Z1413⟩,⟨(R u124 Z2287 124),Z6434,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3094 124),(R (R Z7408 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨Z87,Z3540,Z7549,Z87⟩,⟨(R u20 Z997 20),(R (R Z5045 u62 62) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u93 Z1593 93),(R (R (R Z5777 u62 62) u100 100) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),Z6761,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3771,Z7716,(R u103 Z345 103)⟩,⟨Z1172,(R (R Z5192 u62 62) u126 126),Z1172,Z1172⟩,⟨Z1843,Z6074,Z1843,Z1843⟩,⟨(R u102 Z2776 102),(R (R Z6902 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z525,Z4227,Z525,Z525⟩,⟨Z1327,Z5443,Z1327,Z1327⟩,⟨Z2188,(R (R Z6306 u16 16) u80 80),Z2188,Z2188⟩,⟨(R Z2970 u60 60),Z7218,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z671,(R (R Z4714 u62 62) u126 126),Z671,Z671⟩,⟨(R u124 Z1449 124),Z5604,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2323 109),Z6500,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R (R Z7427 u16 16) u80 80),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,Z7583,(R u65 Z127 65)⟩,⟨(R u20 Z1014 20),Z5090,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R Z1653 u80 80),(R (R Z5868 u62 62) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2558 113),Z6794,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3826,Z7801,(R (R u8 Z379 8) u16 16)⟩,⟨Z1198,Z5234,Z1198,Z1198⟩,⟨(R u103 Z2008 103),Z6142,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2827 103),Z6984,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z554,(R (R Z4362 u62 62) u126 126),Z554,Z554⟩,⟨Z1357,Z5493,Z1357,Z1357⟩,⟨Z2229,(R (R Z6336 u16 16) u80 80),Z2229,Z2229⟩,⟨(R Z3020 u60 60),Z7290,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4926,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1484 93),Z5649,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),Z6552,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3325,(R (R Z7447 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R (R Z7483 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z908,Z4979,Z908,Z908⟩,⟨(R u29 Z1505 29),(R (R Z5700 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2466,Z6656,Z2466,Z2466⟩⟩,⟨⟨(R u65 Z232 65),Z3670,Z7633,(R u65 Z232 65)⟩,⟨Z1117,Z5126,Z1117,Z1117⟩,⟨Z1789,Z5992,Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z6826,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z485,Z3882,Z485,Z485⟩,⟨(R u20 Z1219 20),(R Z5273 u100 100),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2083,Z6220,Z2083,Z2083⟩,⟨Z2869,Z7118,Z2869,Z2869⟩⟩,⟨⟨Z581,(R (R Z4545 u62 62) u126 126),Z581,Z581⟩,⟨Z1394,Z5537,Z1394,Z1394⟩,⟨Z2257,Z6404,Z2257,Z2257⟩,⟨(R u124 Z3082 124),Z7346,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,Z7513,(R u1 Z44 1)⟩,⟨(R Z983 u84 84),Z5007,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1565 29),Z5743,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),Z6732,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3741,Z7690,(R Z294 u72 72)⟩,⟨Z1145,(R Z5156 u100 100),Z1145,Z1145⟩,⟨Z1829,Z6034,Z1829,Z1829⟩,⟨(R u113 Z2708 113),Z6849,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z505,Z4123,Z505,Z505⟩,⟨(R u93 Z1281 93),Z5424,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,Z6280,Z2159,Z2159⟩,⟨(R u128 Z2886 128),(R (R Z7199 u16 16) u80 80),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4668 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u20 Z1418 20),(R (R Z5579 u62 62) u126 126),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2300 45),Z6450,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3098 124),(R (R Z7413 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,Z7567,(R u1 Z92 1)⟩,⟨(R u20 Z1001 20),Z5053,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1606,(R Z5785 u100 100),Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z6771,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3794,Z7730,(R u8 Z356 8)⟩,⟨Z1179,Z5211,Z1179,Z1179⟩,⟨(R u102 Z1963 102),Z6082,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2789,(R (R Z6933 u16 16) u80 80),Z2789,Z2789⟩⟩,⟨⟨Z537,(R (R Z4246 u62 62) u126 126),Z537,Z537⟩,⟨Z1335,Z5457,Z1335,Z1335⟩,⟨Z2199,(R (R Z6314 u16 16) u80 80),Z2199,Z2199⟩,⟨Z2982,Z7227,Z2982,Z2982⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4730 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u124 Z1458 124),(R Z5611 u100 100),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2330 45),Z6512,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R (R Z7431 u16 16) u80 80),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨Z139,Z3635,Z7588,Z139⟩,⟨(R u29 Z1051 29),(R (R Z5100 u62 62) u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5958,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z6806,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3843,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1203,Z5242,Z1203,Z1203⟩,⟨(R u103 Z2013 103),Z6158,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2831,(R (R Z7053 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z558,Z4408,Z558,Z558⟩,⟨Z1368,(R (R Z5504 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2235,Z6350,Z2235,Z2235⟩,⟨(R Z3024 u60 60),(R (R Z7296 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4932,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1488 93),Z5658,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),Z6564,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3333,(R (R Z7454 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3385,(R (R Z7463 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4953,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1493 93),(R Z5666 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6584,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u20 Z161 20),Z3644,Z7603,(R u20 Z161 20)⟩,⟨(R u93 Z1077 93),Z5109,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1735 u38 38),(R (R Z5970 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2589 49),Z6812,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z465,Z3853,Z465,Z465⟩,⟨(R u20 Z1208 20),(R (R Z5256 u62 62) u126 126),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6180,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2841,(R (R Z7074 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z563,(R (R Z4462 u62 62) u126 126),Z563,Z563⟩,⟨Z1376,Z5521,Z1376,Z1376⟩,⟨Z2240,Z6360,Z2240,Z2240⟩,⟨(R u124 Z3031 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,Z7491,(R u65 Z30 65)⟩,⟨(R Z930 u84 84),(R (R Z4989 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1529 93),(R Z5713 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2483 u80 80),Z6676,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u8 Z259 8),Z3719,Z7643,(R u8 Z259 8)⟩,⟨Z1125,Z5137,Z1125,Z1125⟩,⟨(R Z1815 u100 100),Z6002,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u20 Z2638 20),Z6832,(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨Z492,Z3958,Z492,Z492⟩,⟨Z1236,(R (R Z5296 u62 62) u126 126),Z1236,Z1236⟩,⟨(R u109 Z2121 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 Z2875 128),(R (R Z7173 u16 16) u80 80),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4564 u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1406,(R Z5545 u100 100),Z1406,Z1406⟩,⟨Z2272,Z6416,Z2272,Z2272⟩,⟨(R u124 Z3087 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,Z7522,(R u65 Z65 65)⟩,⟨(R u20 Z990 20),(R Z5017 u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1580 93),(R Z5768 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z314,Z3761,Z7702,Z314⟩,⟨Z1154,Z5177,Z1154,Z1154⟩,⟨Z1834,Z6052,Z1834,Z1834⟩,⟨(R Z2757 u38 38),Z6866,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z510,Z4165,Z510,Z510⟩,⟨Z1304,Z5431,Z1304,Z1304⟩,⟨Z2180,(R (R Z6294 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u113 Z2939 113),Z7206,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z618,(R (R Z4688 u62 62) u126 126),Z618,Z618⟩,⟨(R u20 Z1427 20),Z5587,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2313 109),Z6470,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7419 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,Z7575,(R u1 Z104 1)⟩,⟨(R u20 Z1006 20),(R Z5063 u100 100),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5848 u62 62) u126 126),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3814,Z7742,(R u8 Z365 8)⟩,⟨Z1186,Z5221,Z1186,Z1186⟩,⟨(R u102 Z1968 102),(R (R Z6110 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u103 Z2816 103),(R (R Z6940 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z544,Z4316,Z544,Z544⟩,⟨Z1348,Z5463,Z1348,Z1348⟩,⟨Z2212,(R (R Z6322 u16 16) u80 80),Z2212,Z2212⟩,⟨(R Z2997 u126 126),Z7240,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z721 u80 80),Z4908,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1472 29),Z5633,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6534,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3317,(R (R Z7437 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R (R Z7468 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4962,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1497 93),Z5688,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2446,Z6606,Z2446,Z2446⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3651,Z7613,(R (R Z191 u84 84) u100 100)⟩,⟨Z1095,Z5114,Z1095,Z1095⟩,⟨(R u102 Z1756 102),Z5978,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2603 113),Z6816,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z475,Z3857,Z475,Z475⟩,⟨(R u20 Z1212 20),Z5262,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2047,Z6194,Z2047,Z2047⟩,⟨Z2850,Z7083,Z2850,Z2850⟩⟩,⟨⟨Z568,Z4487,Z568,Z568⟩,⟨Z1383,Z5527,Z1383,Z1383⟩,⟨Z2244,Z6378,Z2244,Z2244⟩,⟨(R u124 Z3035 124),Z7323,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z35,Z3458,Z7498,Z35⟩,⟨Z934,Z4995,Z934,Z934⟩,⟨(R Z1552 u126 126),Z5733,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2502 49),Z6713,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z281,Z3726,Z7653,Z281⟩,⟨Z1133,(R (R Z5146 u62 62) u126 126),Z1133,Z1133⟩,⟨Z1822,Z6012,Z1822,Z1822⟩,⟨(R Z2649 u60 60),Z6836,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z498,(R Z4081 u100 100),Z498,Z498⟩,⟨(R (R Z1250 u72 72) u84 84),Z5302,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2136,Z6254,Z2136,Z2136⟩,⟨Z2879,(R (R Z7190 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z599,(R (R (R Z4582 u62 62) u100 100) u126 126),Z599,Z599⟩,⟨Z1410,Z5567,Z1410,Z1410⟩,⟨(R u124 Z2280 124),Z6428,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z7404 u16 16) u80 80),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3533,Z7537,(R u65 Z69 65)⟩,⟨(R u20 Z994 20),(R (R Z5040 u62 62) u126 126),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u93 Z1590 93),(R Z5773 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6754,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3765,Z7713,(R u103 Z342 103)⟩,⟨Z1169,Z5186,Z1169,Z1169⟩,⟨Z1838,Z6062,Z1838,Z1838⟩,⟨(R u102 Z2770 102),Z6889,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z519,Z4188,Z519,Z519⟩,⟨Z1321,Z5439,Z1321,Z1321⟩,⟨Z2185,(R (R Z6302 u16 16) u80 80),Z2185,Z2185⟩,⟨(R (R Z2967 u60 60) u62 62),Z7215,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4702 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1443 124),Z5594,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2318 109),Z6478,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3235 u64 64),(R (R Z7424 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,Z7580,(R u65 Z118 65)⟩,⟨(R u20 Z1010 20),Z5072,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u128 Z1645 128),(R (R Z5858 u62 62) u126 126),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2555 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3821,Z7770,(R (R u8 Z374 8) u16 16)⟩,⟨Z1195,Z5230,Z1195,Z1195⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6126,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u103 Z2821 103),Z6974,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z548,Z4354,Z548,Z548⟩,⟨Z1354,Z5489,Z1354,Z1354⟩,⟨Z2222,(R (R Z6328 u16 16) u80 80),Z2222,Z2222⟩,⟨Z3016,Z7245,Z3016,Z3016⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4919 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z5645 u62 62) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2383 45),Z6544,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3321,(R (R Z7444 u16 16) u80 80),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R (R Z7472 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z900,Z4972,Z900,Z900⟩,⟨(R u29 Z1501 29),Z5694,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6640,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z213 1),Z3663,Z7627,(R u1 Z213 1)⟩,⟨Z1111,Z5120,Z1111,Z1111⟩,⟨Z1765,Z5986,Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z6821,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z481,Z3875,Z481,Z481⟩,⟨Z1216,Z5267,Z1216,Z1216⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6210,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R Z2866 u64 64),Z7110,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z575,(R (R Z4507 u62 62) u126 126),Z575,Z575⟩,⟨Z1388,(R Z5532 u100 100),Z1388,Z1388⟩,⟨Z2251,Z6388,Z2251,Z2251⟩,⟨Z3051,Z7336,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,Z7506,(R u1 Z40 1)⟩,⟨Z979,(R Z5002 u100 100),Z979,Z979⟩,⟨(R u29 Z1556 29),Z5738,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z6719,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3735,Z7682,(R u102 Z291 102)⟩,⟨Z1142,(R Z5152 u100 100),Z1142,Z1142⟩,⟨Z1826,Z6020,Z1826,Z1826⟩,⟨Z2681,Z6841,Z2681,Z2681⟩⟩,⟨⟨Z502,(R (R Z4113 u62 62) u126 126),Z502,Z502⟩,⟨Z1254,(R (R Z5312 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2156,Z6270,Z2156,Z2156⟩,⟨(R u128 Z2883 128),(R (R Z7194 u16 16) u80 80),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z606,Z4652,Z606,Z606⟩,⟨Z1414,Z5573,Z1414,Z1414⟩,⟨(R Z2290 u100 100),Z6436,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7409 u16 16) u80 80),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3559,Z7550,Z88⟩,⟨(R u20 Z998 20),Z5047,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u93 Z1594 93),(R (R (R Z5781 u62 62) u100 100) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),Z6762,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3773,Z7724,(R u103 Z346 103)⟩,⟨Z1173,Z5208,Z1173,Z1173⟩,⟨(R (R Z1894 u38 38) u39 39),Z6076,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2779 102),Z6906,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z531,Z4229,Z531,Z531⟩,⟨Z1328,Z5448,Z1328,Z1328⟩,⟨Z2189,(R (R Z6308 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R Z2972 u60 60) u62 62),Z7220,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4715 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1451,(R (R Z5606 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u109 Z2324 109),Z6502,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7428 u16 16) u80 80),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,Z7584,(R u65 Z128 65)⟩,⟨(R u20 Z1015 20),Z5091,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5871 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,Z6795,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z408 1),Z3829,Z7830,(R u1 Z408 1)⟩,⟨Z1199,Z5235,Z1199,Z1199⟩,⟨(R u103 Z2009 103),Z6146,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2828,Z6985,Z2828,Z2828⟩⟩,⟨⟨Z555,(R (R Z4363 u62 62) u126 126),Z555,Z555⟩,⟨Z1358,(R (R Z5497 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2230,(R (R Z6340 u16 16) u80 80),Z2230,Z2230⟩,⟨(R Z3021 u60 60),(R (R Z7293 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z767,(R Z4927 u100 100),Z767,Z767⟩,⟨(R u93 Z1485 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),Z6556,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3326,(R (R Z7450 u16 16) u80 80),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3430,(R (R Z7484 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z926,Z4980,Z926,Z926⟩,⟨(R u29 Z1506 29),Z5701,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u128 Z2467 128),Z6660,(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨(R Z244 u101 101),Z3708,Z7636,(R Z244 u101 101)⟩,⟨Z1118,Z5127,Z1118,Z1118⟩,⟨(R Z1791 u39 39),Z5994,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),Z6827,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z486,Z3883,Z486,Z486⟩,⟨(R u20 (R u8 Z1220 8) 20),(R (R (R Z5275 u62 62) u100 100) u126 126),(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨(R u45 Z2084 45),Z6222,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 Z2871 128),Z7120,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z585,(R (R Z4546 u62 62) u126 126),Z585,Z585⟩,⟨Z1395,Z5538,Z1395,Z1395⟩,⟨Z2260,Z6406,Z2260,Z2260⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7351,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,Z7515,(R u1 Z45 1)⟩,⟨(R Z984 u84 84),Z5008,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1566 29),(R (R Z5745 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,Z3756,Z7691,Z300⟩,⟨Z1146,Z5172,Z1146,Z1146⟩,⟨Z1830,Z6036,Z1830,Z1830⟩,⟨(R u113 Z2720 113),Z6850,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z506,Z4124,Z506,Z506⟩,⟨(R u93 Z1286 93),Z5425,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2164,Z6282,Z2164,Z2164⟩,⟨Z2889,(R (R Z7200 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R Z614 u80 80),Z4679,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1419,Z5580,Z1419,Z1419⟩,⟨(R u45 Z2301 45),Z6452,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3102 124),(R (R Z7414 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,Z7568,(R u1 Z99 1)⟩,⟨(R u20 Z1002 20),(R (R Z5056 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1627 u16 16),(R (R (R Z5788 u62 62) u100 100) u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2532 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3799,Z7733,(R u8 Z357 8)⟩,⟨Z1180,(R Z5212 u100 100),Z1180,Z1180⟩,⟨(R u102 Z1964 102),Z6090,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2791,(R (R Z6934 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z539,(R (R Z4247 u62 62) u126 126),Z539,Z539⟩,⟨Z1341,Z5458,Z1341,Z1341⟩,⟨Z2205,(R (R Z6316 u16 16) u80 80),Z2205,Z2205⟩,⟨(R u124 Z2986 124),Z7231,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z714,(R (R Z4731 u62 62) u126 126),Z714,Z714⟩,⟨(R Z1460 u84 84),(R Z5612 u100 100),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2333 45),Z6516,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R (R Z7432 u16 16) u80 80),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z7590,Z141⟩,⟨(R u29 Z1057 29),Z5101,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5962,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z6807,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3845,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u8 Z1204 8),(R (R Z5245 u62 62) u126 126),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 Z2021 103),Z6170,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2832 103),(R (R Z7068 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z559,(R (R Z4414 u62 62) u126 126),Z559,Z559⟩,⟨Z1369,(R (R Z5508 u62 62) u126 126),Z1369,Z1369⟩,⟨Z2236,Z6352,Z2236,Z2236⟩,⟨(R u124 Z3026 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4933,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1489 93),Z5659,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z6574,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3335,(R (R Z7455 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36681 ok36681)
