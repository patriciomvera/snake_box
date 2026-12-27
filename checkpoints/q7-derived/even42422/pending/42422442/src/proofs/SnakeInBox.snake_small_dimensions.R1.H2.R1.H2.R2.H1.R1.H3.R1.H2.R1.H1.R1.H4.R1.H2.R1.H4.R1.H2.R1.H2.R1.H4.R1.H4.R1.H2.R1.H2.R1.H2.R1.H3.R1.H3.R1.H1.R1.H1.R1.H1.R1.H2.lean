import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s36029 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 57349) (lf 57349)) (node (lf 1269787) (lf 117658213859356) (lf 1269787) (lf 1269787)) (node (lf 499765) (lf 16845488142) (lf 499765) (lf 499765)) (node (lf 140752589668560) (lf 6493893502061884063756) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 9740205143286557491204) (lf 3342711) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745468587) (lf 109963377180726) (lf 11745468587) (lf 11745468587)) (node (lf 14430052551) (lf 11007123492) (lf 14430052551) (lf 14430052551)) (node (lf 15638257865) (lf 134150351650836) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745222795) (lf 7822203192758487072784) (lf 11745222795) (lf 11745222795)) (node (lf 26941189365777) (lf 9371810776238875213870) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040730767) (lf 1107976778201088038) (lf 16040730767) (lf 16040730767)) (node (lf 13798732086115580952630) (lf 108863999754296) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 117110136316053) (lf 7822284261949826400280) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 698136016694919176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 1130533264412213352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178761) (lf 9076843016143592292400) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 2483101701) (lf 2483101701)) (node (lf 990895282651873420) (lf 7822203200455068467230) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309039) (lf 1071941932995690510) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 7231952416195958210572) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 139652204838996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 4899528713) (lf 16846225512) (lf 4899528713) (lf 4899528713)) (node (lf 15906717924) (lf 101165136543766) (lf 15906717924) (lf 15906717924))) (node (node (lf 44533509398537) (lf 9371810759746200797200) (lf 44533509398537) (lf 44533509398537)) (node (lf 11289920813158069854226) (lf 9371810779537410097204) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 6510223377) (lf 1130538758212337712) (lf 6510223377) (lf 6510223377)) (node (lf 9372058511608756486326) (lf 134153707094086) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30238650327059) (lf 6420178592157042720796) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 891797947497889800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549291054145536024) (lf 6493893499862860808200) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3277077) (lf 1153035866970128452) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (node (lf 8191210140077751713934) (lf 9371810767442782191646) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9371810785588483047582) (lf 828747553519894548) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443547813) (lf 114358739402766) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321394720907) (lf 7084252365015470014480) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 7822239236948668891180) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 1130504672546062372) (lf 114912455614601) (lf 114912455614601)) (node (lf 1144045712696983726) (lf 1153030366324899862) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 936845489248256140) (lf 86871619387416) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339638464533) (lf 9371846809433940754486) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 1130517868833275972) (lf 1744981) (lf 1744981)) (node (lf 140753864818872) (lf 17181818990) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 118209782145171) (lf 1277980) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526453) (lf 1130484879725854732) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 108860778528776) (lf 2056395) (lf 2056395)) (node (lf 3195173) (lf 1153056760107286632) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3162479) (lf 11208302727) (lf 11208302727)) (node (lf 1324087980348203014) (lf 98967723868206) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1613893) (lf 747682760361295894) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 9002947934765865107470) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603750407) (lf 100065222246416) (lf 25840603750407) (lf 25840603750407)) (node (lf 131404458762415) (lf 9371909854331165917228) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436432397) (lf 1130500274633703462) (lf 5436432397) (lf 5436432397)) (node (lf 7852433461) (lf 114360350015526) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190542357) (lf 7895981166252251250712) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 139650862661696) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364884) (lf 1130533262130511942) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9408965512754617893054) (lf 8560118009296671146032) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1677910025) (lf 7822230220953321111580) (lf 1677910025) (lf 1677910025)) (node (lf 1564827) (lf 1130512367516958732) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 8707745983091911983112) (lf 15101321375) (lf 15101321375)) (lf 3457327)))) (node (node (node (node (lf 155659) (lf 3440961) (lf 155659) (lf 155659)) (node (lf 1302683) (lf 98966650126366) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 1130494775464869902) (lf 12953559221) (lf 12953559221)) (node (lf 942183) (lf 8707538819708075819020) (lf 942183) (lf 942183))) (node (node (lf 110510650499207) (lf 3375485) (lf 110510650499207) (lf 110510650499207)) (node (lf 15772016811) (lf 139650191573046) (lf 15772016811) (lf 15772016811)) (node (lf 15503909063) (lf 11811553307) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 8560027921910960783380) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745353871) (lf 7379508356586416799760) (lf 11745353871) (lf 11745353871)) (node (lf 106114751783085) (lf 9371846805035894243374) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845511) (lf 882802294390292528) (lf 16040845511) (lf 16040845511)) (node (lf 17114783975) (lf 135252279214136) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136283269) (lf 9371810764144247308312) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091735) (lf 1130485978969063432) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510272597) (lf 140753058881640) (lf 6510272597) (lf 6510272597)) (node (lf 3293449) (lf 9002893914660080746552) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 4630618117) (lf 4630618117)) (node (lf 52228882882575) (lf 6715425577628246376478) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 1130538755930636302) (lf 8523341871) (lf 8523341871)) (node (lf 7315693605) (lf 7305793435686459179020) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 83572547584016) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 139653010145376) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 16846274670) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906668716) (lf 127553416003606) (lf 15906668716) (lf 15906668716))) (node (node (lf 79724190736521) (lf 116557896908816) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388627) (lf 116560312827956) (lf 12282388627) (lf 12282388627)) (node (lf 15101206673) (lf 1130512370469748792) (lf 15101206673) (lf 15101206673)) (node (lf 17249001705) (lf 129756331606096) (lf 17249001705) (lf 17249001705))) (node (node (lf 84023517546404981246148614) (lf 7379409283991684235292) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 1044920334828765192) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 8707529810309797806088) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 8560226107782356140102) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 1315106069726666756) (lf 116558836432926) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1441187619047702584) (lf 891797948303196180) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449944167) (lf 135249460641806) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 6346391609265000529936) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060967) (lf 7822284272944942678060) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 1130512369127571492) (lf 128106595131529) (lf 128106595131529)) (node (lf 13651122103080490516530) (lf 9003074039953478221846) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1543675923) (lf 9371657641756916432920) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 117659958689846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852433477) (lf 1071964473856475204) (lf 7852433477) (lf 7852433477)) (node (lf 25502318652) (lf 7305658340891777351716) (lf 25502318652) (lf 25502318652))) (node (node (lf 118209782145159) (lf 7084324429206577840156) (lf 118209782145159) (lf 118209782145159)) (node (lf 516157) (lf 16845471756) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 134149546344456) (lf 15101304989) (lf 15101304989)) (lf 3326245))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 100617059360903) (lf 117659421818926) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111478853765) (lf 882790749182656534) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 6789077440436839301140) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448981879765196806) (lf 117657408552976) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 105015105872015) (lf 7822230230848925761582) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436383245) (lf 891803996086911014) (lf 5436383245) (lf 5436383245)) (node (lf 134706483601589) (lf 17181229094) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 83418980840614172431630340) (lf 7084333434206809341976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 139651399532616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1130538759688732742) (lf 1761367) (lf 1761367)) (node (lf 141304291655872) (lf 8707746005082144538672) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 3825410069) (lf 7084369465202851627036) (lf 3825410069) (lf 3825410069)) (node (lf 2056371) (lf 1130531059214909452) (lf 2056371) (lf 2056371)) (node (lf 2089183) (lf 8707754990291166740488) (lf 2089183) (lf 2089183)) (lf 3195187)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 1279055281468424212) (lf 116558836432926) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12685058205) (lf 1130511268139532302) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 108861046964236) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370117) (lf 3473789) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964965) (lf 1572928) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 16845832248) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 7305739396888977145876) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854093) (lf 7084369458605781860368) (lf 26939175854093) (lf 26939175854093)) (node (lf 864788446912544912) (lf 117659421818926) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999913480043151502) (lf 936845489918836784) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577781943) (lf 127556503011396) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230218758660702340) (lf 116558433779736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 1130493675550572552) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510272537) (lf 1130538762775740532) (lf 6510272537) (lf 6510272537)) (node (lf 3211535) (lf 8707800052675719594040) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 9371756724247253647390) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575583) (lf 10403086356) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 81373390077966) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 7379382255796850196496) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 95669054717996) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047094345) (lf 16846340214) (lf 7047094345) (lf 7047094345)) (node (lf 13503584176538450182190) (lf 135249997512726) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 114908697059465) (lf 85772107743256) (lf 114908697059465) (lf 114908697059465)) (node (lf 1482805) (lf 123157382692916) (lf 1482805) (lf 1482805)) (node (lf 12470512451469814947858) (lf 1130533261190987832) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 17248985273) (lf 17181573200) (lf 17248985273) (lf 17248985273))) (node (node (lf 87421443301511) (lf 95667980976156) (lf 87421443301511) (lf 87421443301511)) (node (lf 1405158271937331224) (lf 1130534357481406472) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1810587) (lf 7674521149379438624776) (lf 1810587) (lf 1810587)) (node (lf 3522845) (lf 1153049061244076102) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543626759) (lf 3228003) (lf 1543626759) (lf 1543626759)) (node (lf 125906229502117) (lf 139648580960286) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744817) (lf 1130531059751780372) (lf 141300197744817) (lf 141300197744817)) (node (lf 7986864231) (lf 7674638246268285353998) (lf 7986864231) (lf 7986864231))) (node (node (lf 702640716170477700) (lf 7084261372214724771856) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 61026049777679) (lf 7822320301741961707564) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 1071946881670430756) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577880275) (lf 114360215797796) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 105563317338136) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 109964048269376) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308434414017740820) (lf 1107993270875504708) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884563640382) (lf 1153049058962374692) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7896026202252887867526) (lf 7084333436405832597532) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11584834534455200006170) (lf 1130494775330652172) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8523620447) (lf 1153011673687425032) (lf 8523620447) (lf 8523620447)) (lf 3260711))) (node (node (node (lf 7305658333200028598407) (lf 3195253) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 126456052433063) (lf 100067638165556) (lf 126456052433063) (lf 126456052433063)) (node (lf 125357748953220) (lf 936833944711200790) (lf 125357748953220) (lf 125357748953220)) (node (lf 9076870068535266164902) (lf 91269397528596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365063) (lf 6420241635954756255760) (lf 87420906365063) (lf 87420906365063)) (node (lf 7010555477762724118670) (lf 7822239238048180518958) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1495254455284219916) (lf 1044926383417786406) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 1103514964915290292) (lf 114361021104176) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516339626131) (lf 9371729699350954491928) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772796951) (lf 123159530176596) (lf 31339772796951) (lf 31339772796951)) (node (lf 7986667543) (lf 1130533262801600592) (lf 7986667543) (lf 7986667543)) (node (lf 3219847) (lf 7674737344151785357360) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462601) (lf 7896071240443822080028) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150015983770) (lf 1098963530625744908) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338129) (lf 1153035862943596552) (lf 6510338129) (lf 6510338129)) (lf 3424567)))) (node (node (node (node (lf 80273610948740) (lf 3293509) (lf 80273610948740) (lf 80273610948740)) (node (lf 121506572181645) (lf 6420241643651337650206) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592311) (lf 1130517865209397262) (lf 4362592311) (lf 4362592311)) (node (lf 133056612319460) (lf 17181016076) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416781) (lf 123158724870216) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436416071) (lf 16845946950) (lf 5436416071) (lf 5436416071)) (node (lf 893035) (lf 8707908119275567382548) (lf 893035) (lf 893035))) (node (node (lf 44533509398543) (lf 9371765723749927010320) (lf 44533509398543) (lf 44533509398543)) (node (lf 105564995960976) (lf 7379562419573154644020) (lf 105564995960976) (lf 105564995960976)) (node (lf 1071978770662473870) (lf 1130533260654116912) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140204310323415) (lf 17181474884) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30238247673875) (lf 123155503644696) (lf 30238247673875) (lf 30238247673875)) (node (lf 135801968320663) (lf 828747552714588168) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704851481) (lf 6493884492663606050824) (lf 5704851481) (lf 5704851481)) (node (lf 3408145) (lf 8707755023276515573828) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 855771350710796430) (lf 7379562407478526738462) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325175) (lf 747682760227078164) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 96766553096206) (lf 16443613413) (lf 16443613413))) (node (node (lf 3020038157) (lf 9371630615761105649680) (lf 3020038157) (lf 3020038157)) (node (lf 8707655931444491223180) (lf 7822230229749414133804) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614661) (lf 1130494776941264932) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718439) (lf 7674674279463350894614) (lf 17114718439) (lf 17114718439))) (node (node (lf 114910844559497) (lf 7084252369413516525592) (lf 114910844559497) (lf 114910844559497)) (node (lf 29140480991253) (lf 7896071254737473241142) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309215443) (lf 1130538758749208632) (lf 16309215443) (lf 16309215443)) (node (lf 1153056760913526968) (lf 134156257230956) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 118207768879239) (lf 109961632350236) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719513) (lf 1130538755527983112) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 91268592222216) (lf 1826971) (lf 1826971)) (node (lf 3473695) (lf 1153051260938453072) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764917767) (lf 3228009) (lf 4764917767) (lf 4764917767)) (node (lf 125355869642884) (lf 105564659515436) (lf 125355869642884) (lf 125355869642884)) (node (lf 1153027620231151800) (lf 1130538756333289492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798631) (lf 7305793436785970806798) (lf 7986798631) (lf 7986798631))) (node (node (lf 774704907479523460) (lf 9371657637358869921808) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131403519221931) (lf 7896161321232462676012) (lf 131403519221931) (lf 131403519221931)) (node (lf 1925323) (lf 1107975678689460260) (lf 1925323) (lf 1925323)) (node (lf 2007157) (lf 17181212708) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 123155503644696) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025317) (lf 116561118134336) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 936857584546742342) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304358953199) (lf 8560181054193896308774) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 13745439023113) (lf 95667980976156) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 1130504670935449612) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 7674674271766769500168) (lf 8523603999) (lf 8523603999)) (lf 3244331))) (node (node (node (lf 40133852274697) (lf 3228023) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 117659824472116) (lf 1400875) (lf 1400875)) (node (lf 1468229559387750471) (lf 1130537656955863062) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1621353597059760200) (lf 108861583835156) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10671497359) (lf 7822194185559232315408) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959783715618958) (lf 7379562416274619760686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027415695) (lf 1071947981182058534) (lf 14027415695) (lf 14027415695)) (node (lf 69826975031351) (lf 134152230699056) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339658901) (lf 9371756720948718764056) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508503) (lf 138004682096667) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 1130537660848177232) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293443) (lf 8707800048277673082928) (lf 3293443) (lf 3293443))) (node (node (lf 101165338640532) (lf 109961632350236) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575901) (lf 140747891376140) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942032) (lf 1153051256106614792) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359035))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 237595) (lf 139648446742556) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 738675560569667598) (lf 4094009373) (lf 4094009373)) (node (lf 140752589652176) (lf 7674485122781442850828) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9740205143287027277830) (lf 3449251) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11611234443) (lf 117659958689846) (lf 11611234443) (lf 11611234443)) (node (lf 15503794375) (lf 16845668388) (lf 15503794375) (lf 15503794375)) (node (lf 15638241481) (lf 135249863294996) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911367) (lf 95667175669776) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622097) (lf 7822320302841473335342) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040681671) (lf 1130538757541249062) (lf 16040681671) (lf 16040681671)) (node (lf 17114783987) (lf 114361557975096) (lf 17114783987) (lf 17114783987))) (node (node (lf 99516339626117) (lf 7896071238244798824472) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 1130481580922486792) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108003719927611542) (lf 1071984265065775208) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211529) (lf 1153051258790969392) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 4630585349) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 8264925058224903012382) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 1130534357884059662) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 7674674273965792755724) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 1753174) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259986953) (lf 15838961772) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307833233580) (lf 107762206408726) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10035389090457605750796) (lf 7822320286348798918672) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12282405043) (lf 7822320306140008218676) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 882806692436803640) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249001717) (lf 135253218738246) (lf 17249001717) (lf 17249001717))) (node (node (lf 47830836371475) (lf 6641539521041959993372) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651826838) (lf 1130512367248523272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054011318296) (lf 7674485120582419595272) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3162391) (lf 1153049061109858372) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 109961766567966) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 1130504671472320532) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 127552879132686) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 7822122127965194256400) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189349391) (lf 7896026213243641315372) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595147913) (lf 882795697320525860) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986913395) (lf 1153035863883120662) (lf 7986913395) (lf 7986913395))) (node (node (lf 936845489248256136) (lf 6420178589958019465240) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64325255864357) (lf 7896161326730020814902) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704933445) (lf 1044942876092203076) (lf 5704933445) (lf 5704933445)) (node (lf 2089211) (lf 135256305746036) (lf 2089211) (lf 2089211))) (node (node (lf 100615985488007) (lf 139648446742556) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416622745) (lf 698140415009931276) (lf 12416622745) (lf 12416622745)) (node (lf 1663131) (lf 114358336749576) (lf 1663131) (lf 1663131)) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3211631) (lf 13355786375) (lf 13355786375)) (node (lf 1324114368627269638) (lf 100067235512366) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 5704851525) (lf 792718756635082774) (lf 5704851525) (lf 5704851525)) (node (lf 15638257831) (lf 9076734911060837531662) (lf 15638257831) (lf 15638257831))) (node (node (lf 81604190059559036492267526) (lf 105562780467216) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 139649520484396) (lf 131403519221903) (lf 131403519221903)) (node (lf 5033730061) (lf 1130504672680280102) (lf 5033730061) (lf 5033730061)) (node (lf 13724904574675183108148) (lf 129753513033766) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801155093) (lf 94568200896536) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 116561655005256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098995421161226388) (lf 1071965573368102982) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249067233) (lf 7305793455477668479024) (lf 17249067233) (lf 17249067233))) (node (node (lf 3825410071) (lf 7896017197248293535772) (lf 3825410071) (lf 3825410071)) (node (lf 2056383) (lf 936833944040112140) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 1153029265873731592) (lf 1827031) (lf 1827031)) (lf 3178801)))) (node (node (node (node (lf 1161938600137375748) (lf 3473729) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1269907) (lf 100066161770526) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 792718756098211854) (lf 12953559213) (lf 12953559213)) (node (lf 1594336947366314084) (lf 90169349013516) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 110511187370119) (lf 3391869) (lf 110511187370119) (lf 110511187370119)) (node (lf 1053937981860438154) (lf 109964048269376) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14430036103) (lf 11812429872) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 7305658332095684329492) (lf 16040960235) (lf 16040960235))) (node (node (lf 6420178585566483398790) (lf 7822230214356251344912) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524526737) (lf 7896161322331974303790) (lf 97318524526737) (lf 97318524526737)) (node (lf 14966907023) (lf 1130511270421233712) (lf 14966907023) (lf 14966907023)) (node (lf 17114783959) (lf 17181376568) (lf 17114783959) (lf 17114783959))) (node (node (lf 6641530511650192507012) (lf 7822320290746845429784) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 10402988040) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167561) (lf 1130534364192292972) (lf 5839167561) (lf 5839167561)) (node (lf 3326217) (lf 1153029269094957112) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 2483200005) (lf 2483200005)) (node (lf 10551816850382935736334) (lf 7084360459103108497438) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341855) (lf 140747018035214) (lf 8523341855) (lf 8523341855)) (node (lf 7852564549) (lf 8707800028486463782924) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 6420151563962208682000) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 2080894) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028805) (lf 16846323828) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 129752439291926) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015053) (lf 9371900831738748370960) (lf 97316511015053) (lf 97316511015053)) (node (lf 16308953267) (lf 9371900851529957670964) (lf 16308953267) (lf 16308953267)) (node (lf 123709085524113) (lf 936849887965347896) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249001657) (lf 130855843250256) (lf 17249001657) (lf 17249001657))) (node (node (lf 87421443301523) (lf 7822131141761518780444) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558553) (lf 1130531058946473992) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 1153002877594271752) (lf 1810643) (lf 1810643)) (node (lf 3391773) (lf 8707800060372300988486) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1543577607) (lf 1543577607)) (node (lf 1315106070263537668) (lf 9371900839435329765406) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1441187619047702576) (lf 1130512368053829652) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986815079) (lf 17181032462) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293082253) (lf 6420178585559972954128) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026184060943) (lf 7896071249239915102252) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035209) (lf 1044925283906158628) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577896691) (lf 96768029491236) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422740499) (lf 95667712540696) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740197) (lf 139650191573046) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704818709) (lf 1130534361507938372) (lf 5704818709) (lf 5704818709)) (node (lf 25502253116) (lf 1153029267752779812) (lf 25502253116) (lf 25502253116))) (node (node (lf 6715326495144419672198) (lf 7895981168451274506268) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499763) (lf 738675560435449868) (lf 499763) (lf 499763)) (node (lf 14832803997) (lf 135249057988616) (lf 14832803997) (lf 14832803997)) (lf 3162407))) (node (node (node (lf 11208417415) (lf 3309935) (lf 11208417415) (lf 11208417415)) (node (lf 127005875364007) (lf 123156980039726) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907571875973) (lf 1130511268676403222) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781959) (lf 8707538824106122330132) (lf 16577781959) (lf 16577781959))) (node (node (lf 87420906365067) (lf 123154966773776) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458746023) (lf 98967723868206) (lf 131404458746023) (lf 131404458746023)) (node (lf 7315529741) (lf 1130512369261789222) (lf 7315529741) (lf 7315529741)) (node (lf 16443547861) (lf 101166881374256) (lf 16443547861) (lf 16443547861))) (node (node (lf 86321931657363) (lf 7379481339386699038744) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 8265105231896812109908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839151127) (lf 140754334302278) (lf 5839151127) (lf 5839151127)) (node (lf 3162371) (lf 8781532981377116962864) (lf 3162371) (lf 3162371))) (node (node (lf 3825410057) (lf 7822239228152575868956) (lf 3825410057) (lf 3825410057)) (node (lf 1400987) (lf 1130533258238197772) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 1153030365385375752) (lf 1826975) (lf 1826975)) (lf 3326259)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 1279055281468424204) (lf 123155906297886) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12684992669) (lf 891797947900542990) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 114358605185036) (lf 1925351) (lf 1925351))) (node (node (lf 110511187435657) (lf 3506557) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538393350181) (lf 139650862661696) (lf 33538393350181) (lf 33538393350181)) (node (lf 4899528773) (lf 13154607172) (lf 4899528773) (lf 4899528773)) (node (lf 16040943787) (lf 7674674278363839266836) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898509) (lf 7379517363785671557136) (lf 44531361898509) (lf 44531361898509)) (node (lf 105564995961004) (lf 9371909855430677545006) (lf 105564995961004) (lf 105564995961004)) (node (lf 1071971074081079438) (lf 1130517867491098672) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16577650871) (lf 129755526299716) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822230220957683957892) (lf 9371900836136794882072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968418983) (lf 747682759421771784) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839069209) (lf 140754334679156) (lf 5839069209) (lf 5839069209)) (node (lf 3244303) (lf 1153035866164822072) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000343173) (lf 3211609) (lf 10000343173) (lf 10000343173)) (node (lf 86441664369572064459407374) (lf 7822239229252087496734) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 16845537300) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 82472901722126) (lf 16443580645) (lf 16443580645))) (node (node (lf 1946263563) (lf 7822104113566684741648) (lf 1946263563) (lf 1946263563)) (node (lf 130304812884109) (lf 9371729710346070769708) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436416009) (lf 2097307) (lf 5436416009) (lf 5436416009)) (node (lf 17114718443) (lf 17181098006) (lf 17114718443) (lf 17114718443))) (node (node (lf 97316510998665) (lf 6346382606463792283672) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339638579237) (lf 139650057355316) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 1071957876786708536) (lf 14430150867) (lf 14430150867)) (node (lf 16443580601) (lf 129757942218856) (lf 16443580601) (lf 16443580601))) (node (node (lf 100615985504407) (lf 98966515908636) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719541) (lf 1098963530357309448) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 8707538817509052563464) (lf 1827027) (lf 1827027)) (node (lf 3359007) (lf 1153056757825585222) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 2617368583) (lf 2617368583)) (node (lf 125906229436549) (lf 95669054717996) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197695665) (lf 1130533258775068692) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449927751) (lf 8560081961807954444302) (lf 7449927751) (lf 7449927751))) (node (node (lf 774698310208405636) (lf 7379409277394614468624) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91276186993368266130636814) (lf 7896107278036934131756) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044949476249747592) (lf 1130534359360454692) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577880243) (lf 127554355527716) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 109961363914776) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 9371846814931498893376) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 1130538759554515012) (lf 134704470319301) (lf 134704470319301)) (node (lf 1720444884563509310) (lf 7231916401692590342182) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7896026205551489900678) (lf 7379481341585722294300) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564861) (lf 792718755963994124) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 7674638242969750470664) (lf 6510338079) (lf 6510338079)) (lf 3309863))) (node (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (node (lf 126455515504774) (lf 105565196386356) (lf 126455515504774) (lf 126455515504774)) (node (lf 1026937276696404100) (lf 1130533258909286422) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1908841) (lf 96766955749396) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387271) (lf 6715389541134645952528) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715651750) (lf 7896026214343152943150) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1495254455284170764) (lf 1130531060959739942) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 2023543) (lf 127555160834096) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 7084360455804573614104) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508531) (lf 139652204838996) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426781003799) (lf 1071971070926241872) (lf 65426781003799) (lf 65426781003799)) (node (lf 3227907) (lf 8560181059691454447664) (lf 3227907) (lf 3227907))) (node (node (lf 101715094446217) (lf 105563585773596) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 1130537656284774412) (lf 1548349) (lf 1548349)) (node (lf 193520556818512) (lf 8707908112678497615880) (lf 193520556818512) (lf 193520556818512)) (lf 3178809)))) (node (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (node (lf 846763051944411276) (lf 7379472335485979164702) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 1044920335231418382) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 7674638245168773726220) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 3408255) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403915789) (lf 1638472) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 13959913552) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742765) (lf 1153049057888632852) (lf 7315742765) (lf 7315742765))) (node (node (lf 26939175837705) (lf 7379562399781945344016) (lf 26939175837705) (lf 26939175837705)) (node (lf 105564995944592) (lf 7822284277342989189172) (lf 105564995944592) (lf 105564995944592)) (node (lf 1712209) (lf 1071953478740197424) (lf 1712209) (lf 1712209)) (node (lf 140204310323383) (lf 114362497499206) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 30238650343447) (lf 139648178307096) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 1130504670667014152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510157849) (lf 7674476113383164837896) (lf 6510157849) (lf 6510157849)) (node (lf 3457297) (lf 1153030369411907652) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 999886538786652302) (lf 7822284265248361283614) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 1130494775867523092) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 101164599672846) (lf 15906676933) (lf 15906676933))) (node (node (lf 1946263557) (lf 5829873768000938803216) (lf 1946263557) (lf 1946263557)) (node (lf 8707709976289488486540) (lf 98967589650476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 792723704772952100) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203773452463) (lf 8707691947592964833302) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 792713258540826760) (lf 7379400274593406222360) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64324987412517) (lf 105565330604086) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 891820488761327684) (lf 14430134419) (lf 14430134419)) (node (lf 140753999134904) (lf 135255768875116) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 118209782161559) (lf 116558702215196) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526455) (lf 140747891343368) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 96766150443016) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 8781713156148537688168) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3260777) (lf 4765048839) (lf 4765048839)) (node (lf 125356406513796) (lf 109962706092076) (lf 125356406513796) (lf 125356406513796)) (node (lf 1153027620231151792) (lf 16845553686) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6912794663) (lf 7674728318260832927758) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 94567664025616) (lf 1171471) (lf 1171471)) (node (lf 105015240155303) (lf 116559775957036) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663115) (lf 1130538757407031332) (lf 1663115) (lf 1663115)) (node (lf 7852679253) (lf 96768163708966) (lf 7852679253) (lf 7852679253))) (node (node (lf 7748434236364146507923) (lf 1245208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 9371900858127027437632) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 1130517868967493702) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445881521099734106334) (lf 1153035864956862502) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31337759301653) (lf 9371729701549977747484) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056381) (lf 882790748511567884) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 1153022668803866632) (lf 15101321431) (lf 15101321431)) (lf 3375405))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154485291) (lf 1474612) (lf 3154485291) (lf 3154485291)) (node (lf 1468220762355195910) (lf 1130538756467507222) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1621353597059760200) (lf 114359142055956) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11745239183) (lf 94567664025616) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 7822284274044454305838) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966988999) (lf 1130534359494672422) (lf 14966988999) (lf 14966988999)) (node (lf 13798732086116386390102) (lf 135251742343216) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117108525703317) (lf 100065759117336) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633258007) (lf 138005219033115) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 1107999867945271376) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 9076734929752535203888) (lf 3350935) (lf 3350935))) (node (node (lf 828746454143238280) (lf 7896161312436369653788) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 532541) (lf 698139315632504846) (lf 532541) (lf 532541)) (node (lf 123709958095056) (lf 1153055654153191432) (lf 123709958095056) (lf 123709958095056)) (lf 3391803))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 90119) (lf 90119)) (node (lf 253979) (lf 94568603549726) (lf 253979) (lf 253979)) (node (lf 499757) (lf 1130493675953225742) (lf 499757) (lf 499757)) (node (lf 843877) (lf 81373255860236) (lf 843877) (lf 843877))) (node (node (lf 9740205143287027277828) (lf 3187075) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15772000427) (lf 123157516910646) (lf 15772000427) (lf 15772000427)) (node (lf 13490512007) (lf 11141341222) (lf 13490512007) (lf 13490512007)) (node (lf 128108541542600) (lf 17181081620) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10671480967) (lf 9371729694952907980816) (lf 10671480967) (lf 10671480967)) (node (lf 35737416605713) (lf 7896107279136445759534) (lf 35737416605713) (lf 35737416605713)) (node (lf 13624729743) (lf 140748629696550) (lf 13624729743) (lf 13624729743)) (node (lf 16577880279) (lf 127555697705016) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670533) (lf 8265006119719660945432) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 698139315229851656) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553853078) (lf 1130534363923857512) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227913) (lf 7674728341350577111096) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 1409392645) (lf 1409392645)) (node (lf 1302559) (lf 95668115193886) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 1130537656418992142) (lf 8523341879) (lf 8523341879)) (node (lf 7852630117) (lf 8707691942095406694412) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885804043) (lf 5756068777307456864272) (lf 2885804043) (lf 2885804043)) (node (lf 97318390292621) (lf 139652339056726) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416069) (lf 16846258284) (lf 5436416069) (lf 5436416069)) (node (lf 15906717868) (lf 108861718052886) (lf 15906717868) (lf 15906717868))) (node (node (lf 10035389090457605750792) (lf 7896107262643771342864) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12148170899) (lf 7896107282434980642868) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 1130511270958104632) (lf 15101206729) (lf 15101206729)) (node (lf 16577896681) (lf 17181491270) (lf 16577896681) (lf 16577896681))) (node (node (lf 47832447049751) (lf 6715326497336932417564) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 936833943771676680) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 5534689829625983565832) (lf 778315) (lf 778315)) (node (lf 3211543) (lf 1153051260133146692) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1315079681447600132) (lf 9371846796239801221150) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 11806208975238779568176) (lf 882790749048438804) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9003074085041038983332) (lf 129751902421006) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049483) (lf 85771570872336) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026184060971) (lf 100067101294636) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035269) (lf 1130511269615927332) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852679251) (lf 8707908120375079010326) (lf 7852679251) (lf 7852679251))) (node (node (lf 936845489248239752) (lf 7084261376612771282968) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64325255864341) (lf 116560447045686) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852433491) (lf 1130531062973005892) (lf 7852433491) (lf 7852433491)) (node (lf 2056435) (lf 17181868148) (lf 2056435) (lf 2056435))) (node (node (lf 118208171532423) (lf 6420241642551826022428) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526425) (lf 1130485979237498892) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956932425629850) (lf 127552476479496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3260709))) (node (node (node (lf 10134610055) (lf 3244399) (lf 10134610055) (lf 10134610055)) (node (lf 1324114369164140550) (lf 105564793733166) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 11953940565910847266820) (lf 1130500273559961622) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16577847527) (lf 8707908115977032499214) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961448974183116652550) (lf 109960827043856) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 96218744414351) (lf 7084360467899201519662) (lf 96218744414351) (lf 96218744414351)) (node (lf 7315480589) (lf 882796796832153638) (lf 7315480589) (lf 7315480589)) (node (lf 16443662549) (lf 130853024677926) (lf 16443662549) (lf 16443662549))) (node (node (lf 46731190509573) (lf 6641611576436974796824) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424759972) (lf 9371900862525073948744) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 1130534361642156102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249067201) (lf 7674728336952530599984) (lf 17249067201) (lf 17249067201))) (node (node (lf 31337759285257) (lf 98966515908636) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 1130517865075179532) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 7674737322161552801800) (lf 17114587351) (lf 17114587351)) (lf 3211569)))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (node (lf 1269899) (lf 105563719991326) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 1130504671069667342) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 96766418878476) (lf 1892581) (lf 1892581))) (node (node (lf 84122371432581) (lf 3416479) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417261) (lf 116561118134336) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789254) (lf 16845766704) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906726091) (lf 7674638249566820237332) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 98965710602256) (lf 1187857) (lf 1187857)) (node (lf 106114751783057) (lf 116559910174766) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040648847) (lf 891809493645049904) (lf 16040648847) (lf 16040648847)) (node (lf 17114783927) (lf 108864805060676) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822122132367603810436) (lf 109961363914776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669479) (lf 16845438984) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167513) (lf 1130537662727225452) (lf 5839167513) (lf 5839167513)) (node (lf 3195149) (lf 8560181064089500958776) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 4630683653) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 7822230222052832739358) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 698140415546802196) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 8707908114877520871436) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 6641512492847125954576) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 7379481350381815316524) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899512329) (lf 16509747227) (lf 4899512329) (lf 4899512329)) (node (lf 69826438324271) (lf 130851950936086) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 114908697059469) (lf 117657408552976) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308920467) (lf 117659824472116) (lf 16308920467) (lf 16308920467)) (node (lf 123159329702032) (lf 1130517868027969592) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577798329) (lf 134154378182736) (lf 16577798329) (lf 16577798329))) (node (node (lf 100615582834835) (lf 86871887822876) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953542169) (lf 1130533257969762312) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 82472499068936) (lf 1810635) (lf 1810635)) (node (lf 3473693) (lf 1153035867104346182) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 10773348927599370608644) (lf 117658348077086) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1441187619047669808) (lf 936833944576983060) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047274567) (lf 7674593210272011567118) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 6641539514444890226704) (lf 95118293049477) (lf 95118293049477)) (node (lf 25841409253391) (lf 105564659515436) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249747652) (lf 1130531060825522212) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443662547) (lf 107763145932836) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570224147) (lf 98966247473176) (lf 5570224147) (lf 5570224147)) (node (lf 101716973740181) (lf 7822320312737077985344) (lf 101716973740181) (lf 101716973740181)) (node (lf 7852433429) (lf 1098986071620747332) (lf 7852433429) (lf 7852433429)) (node (lf 208914994790460) (lf 1153030367264423972) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 7895918115861830975622) (lf 94568469331996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 1130493675819008012) (lf 516147) (lf 516147)) (node (lf 123160135106716) (lf 17180983304) (lf 123160135106716) (lf 123160135106716)) (lf 3211559))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 127005338427527) (lf 1425454) (lf 127005338427527) (lf 127005338427527)) (node (lf 125358554284229) (lf 891797948437413910) (lf 125358554284229) (lf 125358554284229)) (node (lf 16577781927) (lf 1153003977911222292) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387275) (lf 1179664) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 7084369475098456277038) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315431437) (lf 936839992360697894) (lf 7315431437) (lf 7315431437)) (node (lf 16443547829) (lf 107763951239216) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516071190675) (lf 7822203197156533583896) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 117661971955796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7986667591) (lf 1044949473161969744) (lf 7986667591) (lf 7986667591)) (node (lf 3187075) (lf 9002893910262034235440) (lf 3187075) (lf 3187075))) (node (node (lf 84122774184073) (lf 7379562406379015110684) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056363) (lf 1071941932861472780) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 8560226073697495678984) (lf 17114587295) (lf 17114587295)) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 10478020865789331144716) (lf 1294366) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864795044384964764) (lf 1130512367651176462) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1990887) (lf 129751768203276) (lf 1990887) (lf 1990887))) (node (node (lf 684626317392527492) (lf 3539325) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055082509) (lf 116561655005256) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 16845930564) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 8560117993903508357140) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854089) (lf 7822239221555506102288) (lf 26939175854089) (lf 26939175854089)) (node (lf 97318457409680) (lf 139649654702126) (lf 97318457409680) (lf 97318457409680)) (node (lf 1071978771065159822) (lf 1044931880975925296) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140204310421719) (lf 134153572876356) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7822230220957885309060) (lf 117657945423896) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968418967) (lf 1130494775062216712) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510256201) (lf 5239505895649074839560) (lf 6510256201) (lf 6510256201)) (node (lf 3260687) (lf 1153051259327840312) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074084997) (lf 3277145) (lf 11074084997) (lf 11074084997)) (node (lf 105014031999119) (lf 100066161770526) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 738675560972320788) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 90169483231246) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957921293) (lf 7895891089861657165840) (lf 24740957921293) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 7084360466799689891884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 2097403) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773485231) (lf 8707601875600417259542) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 114908697043081) (lf 6420169582758764707864) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579221) (lf 7379562420672666271798) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309199059) (lf 1130534360702631992) (lf 16309199059) (lf 16309199059)) (node (lf 17248886969) (lf 135255500439656) (lf 17248886969) (lf 17248886969))) (node (node (lf 118208171548823) (lf 100066027552796) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 1130537656016338952) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827019) (lf 1153003977105915912) (lf 1827019) (lf 1827019)) (node (lf 3408159) (lf 8707908152260916215888) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3178857) (lf 4764852231) (lf 4764852231)) (node (lf 98967590576260) (lf 98967589650476) (lf 98967590576260) (lf 98967590576260)) (node (lf 869299194305118384) (lf 1071941933398343700) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449927719) (lf 8707655914397899292686) (lf 7449927719) (lf 7449927719))) (node (node (lf 774704907479523466) (lf 7822131135164449013776) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 91277957943850287122169870) (lf 109962706092076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249731208) (lf 1098968479434702884) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16309182643) (lf 129753378816036) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 116558433779736) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 7896161332227578953792) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 140750642962500) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884026638398) (lf 8560081975002093977638) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7896026205551422750854) (lf 7822203199355556839452) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 1130500272888872972) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 8560081958509419560968) (lf 8523604055) (lf 8523604055)) (lf 3326247))) (node (node (node (lf 13745036271623) (lf 3162487) (lf 13745036271623) (lf 13745036271623)) (node (lf 126456052375686) (lf 109963242962996) (lf 126456052375686) (lf 126456052375686)) (node (lf 125358554259588) (lf 1071941933532561430) (lf 125358554259588) (lf 125358554259588)) (node (lf 1621353597059760200) (lf 101165002326036) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9731956871) (lf 7084324422609508073488) (lf 9731956871) (lf 9731956871)) (node (lf 8781442908838841073806) (lf 100067235512366) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027415751) (lf 1062940778772611099) (lf 14027415751) (lf 14027415751)) (node (lf 69826975260759) (lf 129754184122416) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 117110136283283) (lf 7379508360984463310872) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772698647) (lf 139652339056726) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 1130534362313244752) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260675) (lf 9002902917461288992816) (lf 3260675) (lf 3260675))) (node (node (lf 828746454143238280) (lf 9371810766343270563868) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575925) (lf 1107970729880502284) (lf 4362575925) (lf 4362575925)) (node (lf 141302345490641) (lf 1153049057083326472) (lf 141302345490641) (lf 141302345490641)) (lf 3211577)))) (node (node (node (node (lf 872488965) (lf 3162439) (lf 872488965) (lf 872488965)) (node (lf 990878240020267148) (lf 94568603549726) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 1130531059349127182) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 8560081960708442816524) (lf 7315726437) (lf 7315726437))) (node (node (lf 900803498022609030) (lf 3441023) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 90671650296583557193433100) (lf 139651399532616) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453641) (lf 16846028880) (lf 44535120453641) (lf 44535120453641)) (node (lf 893029) (lf 90170020102166) (lf 893029) (lf 893029))) (node (node (lf 44531361882121) (lf 7822284257551779889168) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 7896071253637961613364) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 1130534360165761072) (lf 6510223433) (lf 6510223433)) (node (lf 140204310192311) (lf 127556637229126) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47830836387863) (lf 86871887822876) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 882790748243132424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054145634328) (lf 1152998479547695112) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3522833) (lf 8560226106682844512324) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 13221601413) (lf 13221601413)) (node (lf 999903581552459926) (lf 7896071241543333707806) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 792718756500865044) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 107761669537806) (lf 15906676901) (lf 15906676901))) (node (node (lf 3020136461) (lf 85771570872336) (lf 3020136461) (lf 3020136461)) (node (lf 8707709974640019669132) (lf 9371756731943835041836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 1130500274499485732) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 1153022669743390742) (lf 16040911023) (lf 16040911023))) (node (node (lf 936828446616682632) (lf 85772107743256) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412501) (lf 9371810780636921724982) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309182611) (lf 1130512371275055172) (lf 16309182611) (lf 16309182611)) (node (lf 135256306679992) (lf 17181802604) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 100615985488019) (lf 117658213859356) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639129) (lf 698136016963354636) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 101164197019656) (lf 2056403) (lf 2056403)) (node (lf 3522847) (lf 9003074085033454960744) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 1026919682631049348) (lf 116559775957036) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1153027620231119024) (lf 738675561106538518) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040927463) (lf 7674737325460087685134) (lf 16040927463) (lf 16040927463))) (node (node (lf 17043571204107) (lf 95667175669776) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318524477583) (lf 9371900847131911159852) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436432453) (lf 140748495478820) (lf 5436432453) (lf 5436432453)) (node (lf 7852679221) (lf 107763280150566) (lf 7852679221) (lf 7852679221))) (node (node (lf 1220629) (lf 139648178307096) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 8265105220901695832128) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364932) (lf 1044943975603830854) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445881521099733975230) (lf 8707908129171172032550) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1677910037) (lf 7084360458003596869660) (lf 1677910037) (lf 1677910037)) (node (lf 1564851) (lf 1130511268005314572) (lf 1564851) (lf 1564851)) (node (lf 1843423) (lf 7674728314962298044424) (lf 1843423) (lf 1843423)) (lf 3391789))) (node (node (node (lf 79791760533807327459983364) (lf 3277175) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7181033515) (lf 139650057355316) (lf 7181033515) (lf 7181033515)) (node (lf 1468229558448218118) (lf 140747891458070) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 197919140266056) (lf 127553281785876) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 96217938911371) (lf 6715398548333900709904) (lf 96217938911371) (lf 96217938911371)) (node (lf 1450033) (lf 7896071250339426730030) (lf 1450033) (lf 1450033)) (node (lf 16040730823) (lf 1098969578946330662) (lf 16040730823) (lf 16040730823)) (node (lf 13798732086116386258998) (lf 17181311024) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 99516071190661) (lf 9371765728147973521432) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 698134917183275016) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951430) (lf 1130538760359821392) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3514795) (lf 8707908134668730171440) (lf 3514795) (lf 3514795))) (node (node (lf 101165338640520) (lf 116558702215196) (lf 101165338640520) (lf 101165338640520)) (node (lf 4094074925) (lf 698140415144149006) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668572) (lf 1153056753664835592) (lf 140752589668572) (lf 140752589668572)) (lf 3473723))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 155655) (lf 155655)) (node (lf 1286299) (lf 95668115193886) (lf 1286299) (lf 1286299)) (node (lf 499741) (lf 747682759824424974) (lf 499741) (lf 499741)) (node (lf 942181) (lf 82472767504396) (lf 942181) (lf 942181))) (node (node (lf 84122371432583) (lf 3219847) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745452171) (lf 1490998) (lf 11745452171) (lf 11745452171)) (node (lf 118210990497927) (lf 16845684774) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 7231862348601457147924) (lf 1925227) (lf 1925227))) (node (node (lf 11745222791) (lf 7084360451406527102992) (lf 11745222791) (lf 11745222791)) (node (lf 1369121227842879504) (lf 109962840309806) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040681615) (lf 1130504673351368752) (lf 16040681615) (lf 16040681615)) (node (lf 16577880247) (lf 129754720993336) (lf 16577880247) (lf 16577880247))) (node (node (lf 117110136348821) (lf 105563317338136) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091751) (lf 1130484879457419272) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 1130538761970434152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260681) (lf 8707746009480191049784) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 34636696838159) (lf 9371729702649489375262) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 1107970730014720014) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 1153022669072302092) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 5829855753602429288464) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 1835104) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874309) (lf 15973179502) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307833233580) (lf 114359276273686) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10035389090457605734408) (lf 109960827043856) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308936883) (lf 109963242962996) (lf 16308936883) (lf 16308936883)) (node (lf 14027399313) (lf 891813891691561016) (lf 14027399313) (lf 14027399313)) (node (lf 16577896633) (lf 127557308317776) (lf 16577896633) (lf 16577896633))) (node (node (lf 84023517438318590189256710) (lf 7084261378811794538524) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953558581) (lf 1130517864806744072) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558297153620230170) (lf 81372987424776) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3277079) (lf 1153056757691367492) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 1315106070263595045) (lf 7896161313535881281566) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 11806208975238779568176) (lf 1130511268542185492) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892455) (lf 130851414065166) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720901) (lf 86871082516496) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189316623) (lf 9371765739143089799212) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455598217) (lf 891802896575283236) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852679219) (lf 1153049058022850582) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 86871619387416) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 9371900852629469298742) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704933397) (lf 1130533261996294212) (lf 5704933397) (lf 5704933397)) (node (lf 2056427) (lf 17181884534) (lf 2056427) (lf 2056427))) (node (node (lf 118209782210711) (lf 6641602571436743295004) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495992472) (lf 10403020812) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305045) (lf 129751499767816) (lf 15101305045) (lf 15101305045)) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3260783) (lf 11208351879) (lf 11208351879)) (node (lf 10847144912193109417990) (lf 109962840309806) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377215173) (lf 1130504671606538262) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 82473304375316) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961448981879765196810) (lf 116557896908816) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 131403384971407) (lf 7379508373079091216430) (lf 131403384971407) (lf 131403384971407)) (node (lf 7315529797) (lf 1130511269750145062) (lf 7315529797) (lf 7315529797)) (node (lf 16443662517) (lf 135251071254566) (lf 16443662517) (lf 16443662517))) (node (node (lf 46732801187861) (lf 6715398552731947221016) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 117661166649416) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653250196) (lf 1130537660177088582) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248821441) (lf 8560172052492199690288) (lf 17248821441) (lf 17248821441))) (node (node (lf 1677893641) (lf 9371756723147742019612) (lf 1677893641) (lf 1677893641)) (node (lf 1466523) (lf 1044920335097200652) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 8560181037701221892104) (lf 14967038111) (lf 14967038111)) (lf 3244337)))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 1279038238836817932) (lf 109961766567966) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058221) (lf 882790748645785614) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 107761535320076) (lf 1925349) (lf 1925349))) (node (node (lf 110510650499205) (lf 3441021) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055131685) (lf 123158187999296) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 12349300792) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 7231952420594004721684) (lf 15906726059) (lf 15906726059))) (node (node (lf 9346855575561) (lf 9371756716550672252944) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751766673) (lf 9371900848231422787630) (lf 106114751766673) (lf 106114751766673)) (node (lf 1071978771065159878) (lf 1130512369932877872) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577781975) (lf 114362363281476) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957885309074) (lf 9371846792941266337816) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669463) (lf 738675560167014408) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272585) (lf 1130537662861443182) (lf 6510272585) (lf 6510272585)) (node (lf 3162383) (lf 1153030368606601272) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3342675) (lf 4630814725) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 98966650126366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 1130485979774369812) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 1153049057351761932) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 7084234350616960499728) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 7822203208151649861676) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259970569) (lf 16510050422) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648378493627318318) (lf 134150485868566) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 97316511015049) (lf 139647641436176) (lf 97316511015049) (lf 97316511015049)) (node (lf 1089971177462849682) (lf 9371909858729212428340) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5839167571) (lf 1130531062167699512) (lf 5839167571) (lf 5839167571)) (node (lf 17248985321) (lf 135253889826896) (lf 17248985321) (lf 17248985321))) (node (node (lf 118207768879251) (lf 94568469331996) (lf 118207768879251) (lf 118207768879251)) (node (lf 1405154423445291032) (lf 1071941932593037320) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 2056413) (lf 6789077433839769534472) (lf 2056413) (lf 2056413)) (node (lf 3490077) (lf 8707908146763358076998) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (node (lf 99517413499013) (lf 9371909846634584522782) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187618913452080) (lf 1130517865612050452) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047274535) (lf 7231916388498450808846) (lf 7047274535) (lf 7047274535))) (node (node (lf 6346382602072256233604) (lf 6715326490739862650896) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34637770711055) (lf 9371810775139363586092) (lf 34637770711055) (lf 34637770711055)) (node (lf 936859236700815496) (lf 1130533259848810532) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443662515) (lf 108862657576996) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 100065759117336) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 8265042170506912530496) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 1130537660042870852) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089087) (lf 8707908128071660404772) (lf 2089087) (lf 2089087))) (node (node (lf 7896026205551489900690) (lf 9371720694350722990108) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516139) (lf 747682759690207244) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 8707601867903835865096) (lf 6510338135) (lf 6510338135)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3539315) (lf 13356032135) (lf 13356032135)) (node (lf 100067236438150) (lf 139649654702126) (lf 100067236438150) (lf 100067236438150)) (node (lf 116561655931012) (lf 1130512368188047382) (lf 116561655931012) (lf 116561655931012)) (node (lf 15503777959) (lf 90169885884436) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956875) (lf 139647641436176) (lf 9731956875) (lf 9731956875)) (node (lf 131404458745999) (lf 7379517380278345973806) (lf 131404458745999) (lf 131404458745999)) (node (lf 1495239061718728716) (lf 1130517866820010022) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16443416757) (lf 108863462883376) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108257235091) (lf 95667712540696) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 9371909876321398472788) (lf 1499191) (lf 1499191)) (node (lf 5839052823) (lf 1130531063778312272) (lf 5839052823) (lf 5839052823)) (node (lf 3195139) (lf 1153029268558086192) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462613) (lf 7822284264148849655836) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056347) (lf 1130534357749841932) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 8707800026287440527368) (lf 1843297) (lf 1843297)) (lf 3408183)))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 103914386137229) (lf 139648580960286) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 936833944174329870) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 135249326424076) (lf 1990891) (lf 1990891))) (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416805) (lf 117661166649416) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 13288824902) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 9002947938064399990804) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898505) (lf 100065222246416) (lf 44531361898505) (lf 44531361898505)) (node (lf 864788446912544912) (lf 100067638165556) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1071978771065127054) (lf 1130531061630828592) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 140204310421687) (lf 135253084520516) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1237015) (lf 9371909843336049639448) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 1130500272620437512) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510256153) (lf 76974940848136) (lf 6510256153) (lf 6510256153)) (node (lf 3375377) (lf 1153055657374416952) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3293529) (lf 13221568645) (lf 13221568645)) (node (lf 122606218043535) (lf 9371765731446508404766) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 1130493676355878932) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 91268994875406) (lf 15638241445) (lf 15638241445))) (node (node (lf 1946296333) (lf 83572547584016) (lf 1946296333) (lf 1946296333)) (node (lf 8707709976289488486564) (lf 7379508371979579588652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028745) (lf 747687708499165220) (lf 7047028745) (lf 7047028745)) (node (lf 16040943791) (lf 8707610882799672016918) (lf 16040943791) (lf 16040943791))) (node (node (lf 114910844559501) (lf 6641530511643681980440) (lf 114910844559501) (lf 114910844559501)) (node (lf 64325255864371) (lf 7822284278442500816950) (lf 64325255864371) (lf 64325255864371)) (node (lf 14295916691) (lf 1130537659237564472) (lf 14295916691) (lf 14295916691)) (node (lf 140753999134952) (lf 17181769832) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 100615582834823) (lf 105563585773596) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639157) (lf 1107970729612066824) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 90169080578056) (lf 2056415) (lf 2056415)) (node (lf 3440927) (lf 1153049061915164752) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617434119) (lf 3211625) (lf 2617434119) (lf 2617434119)) (node (lf 125356406571173) (lf 100067101294636) (lf 125356406571173) (lf 125356406571173)) (node (lf 9445602264933595545776) (lf 1130537656821645332) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7986798663) (lf 7674674275065304383502) (lf 7986798663) (lf 7986798663))) (node (node (lf 774704907278172292) (lf 86871082516496) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318524510375) (lf 9371846803936382615596) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663051) (lf 1130537657895387172) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 135250937036836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 117657945423896) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 8265096213702441074752) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 140754334285892) (lf 134705007206597) (lf 134705007206597)) (node (lf 14093884494345342271550) (lf 9002803832771928522790) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1253401) (lf 7895990175650529263644) (lf 1253401) (lf 1253401)) (node (lf 1548459) (lf 828747552983023628) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 9002803816279254106120) (lf 6376054815) (lf 6376054815)) (lf 3162411))) (node (node (node (lf 40133315338247) (lf 3211639) (lf 40133315338247) (lf 40133315338247)) (node (lf 1035927981531652230) (lf 116560312827956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1630279) (lf 1098963531296833558) (lf 1630279) (lf 1630279)) (node (lf 197919140266084) (lf 107762072190996) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 96217938927759) (lf 7379472327789397770256) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715651726) (lf 9371765740242601426990) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730827) (lf 1130533259983028262) (lf 16040730827) (lf 16040730827)) (node (lf 69826975260727) (lf 130853695766576) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 86321931657349) (lf 98966247473176) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508519) (lf 138000520839195) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 1098992668690514000) (lf 118211661586583) (lf 118211661586583)) (node (lf 3285391) (lf 8560226095687728234544) (lf 3285391) (lf 3285391))) (node (node (lf 84122707067016) (lf 7822320292945868685340) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575917) (lf 1130538755796418572) (lf 4362575917) (lf 4362575917)) (node (lf 141302345474257) (lf 9003074032256896827400) (lf 141302345474257) (lf 141302345474257)) (lf 3277113)))) (node (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (node (lf 990895282651873428) (lf 9371720695450234617886) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523358271) (lf 1130533258372415502) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 8707655913298387664908) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803498022609028) (lf 3473791) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90673421238059478307651596) (lf 1736788) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028807) (lf 15570526312) (lf 7047028807) (lf 7047028807)) (node (lf 892973) (lf 91269531746326) (lf 892973) (lf 892973))) (node (node (lf 44533509398541) (lf 105562780467216) (lf 44533509398541) (lf 44533509398541)) (node (lf 3691421747) (lf 105565196386356) (lf 3691421747) (lf 3691421747)) (node (lf 5436416017) (lf 1130537658700693552) (lf 5436416017) (lf 5436416017)) (node (lf 135805189939383) (lf 129755660517446) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832447000599) (lf 6346391615862070296604) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 1130511267736879112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549285556453179416) (lf 78074452492296) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3195157) (lf 8707800059272789360708) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 999903581552459918) (lf 105563719991326) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325151) (lf 1130500273425743892) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 108861181181966) (lf 16443547845) (lf 16443547845))) (node (node (lf 80999653353768227677749252) (lf 6641530507245635469328) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 7379517379178834346028) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 828752501791981604) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114718383) (lf 1153029266813255702) (lf 17114718383) (lf 17114718383))) (node (node (lf 7674638247921714299016) (lf 9371648634557661675544) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 33538930286629) (lf 109963377180726) (lf 33538930286629) (lf 33538930286629)) (node (lf 1089988771796639890) (lf 936856485035114564) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140753999036600) (lf 135255903092846) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 118208171532435) (lf 123155772080156) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703129) (lf 698139315498287116) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 107761266884616) (lf 1728667) (lf 1728667)) (node (lf 3178789) (lf 1153055660595642472) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 1409068) (lf 1368103) (lf 1368103)) (node (lf 1153027620096901296) (lf 1130493676490096662) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577798375) (lf 8560226076996030562318) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603766799) (lf 98965710602256) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221927) (lf 117659287601196) (lf 131403519221927) (lf 131403519221927)) (node (lf 7315529803) (lf 792724804284579878) (lf 7315529803) (lf 7315529803)) (node (lf 7852564533) (lf 108862791794726) (lf 7852564533) (lf 7852564533))) (node (node (lf 29139004497941) (lf 7822194189957278826520) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460757) (lf 117660629778496) (lf 134702859460757) (lf 134702859460757)) (node (lf 990909030104334484) (lf 1130531063107223622) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445881521099197104318) (lf 7674674293757002055728) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 31337759301641) (lf 7379508363183486566428) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564843) (lf 891797947766325260) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 8560172030501967134728) (lf 17114603743) (lf 17114603743)) (lf 3457325))) (node (node (node (lf 9740205138888510980100) (lf 3309943) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994736874783114616842) (lf 105565330604086) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12027736550504451858438) (lf 140754333909014) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 197919140249672) (lf 129752305074196) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 10671480971) (lf 7084333429808762830864) (lf 10671480971) (lf 10671480971)) (node (lf 35737416622125) (lf 105564793733166) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027382927) (lf 1130537658029604902) (lf 14027382927) (lf 14027382927)) (node (lf 13798700558169410289718) (lf 107764488110136) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117108257235077) (lf 7379562404179991855128) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 1130480481410842632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917328870719638) (lf 140751448268880) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3547567) (lf 8781695110963702595632) (lf 3547567) (lf 3547567))) (node (node (lf 101165338624136) (lf 9371900838335818137628) (lf 101165338624136) (lf 101165338624136)) (node (lf 4094074909) (lf 10403037198) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942032) (lf 78074720927756) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506491))))))
set_option maxRecDepth 524288 in
private def p36029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ec879c5ad0a1d180e2e38474847b17ac11e46018c0616a4300480187a2204440050f18702220e44e87f191061fc2877c5cb089d43b615b82bf05060342817c43b205d08861038220a1d717842fd50e9814e0342873c20d040e034229ac5350dad21c640f888710e143961418018a1c71d6436050bd809e42f2870c37704c9437e2178454a1bb1e043b6c76d103a11f286dc65b08f9436602d847e90e71f144348872a1af0c8c1f850d587b20fac15a50d38cd21862868c265219f3fa43c050cd8bba1442865c66900c209ca864c07f0f831f04863c8870f05216642c87e790f61f9a862c6792187098c860cfe910a942fe44287e2a17b11f485dc07f217320744428780a16f12d424d8ba2a16b0a0417850b39a6e0d0462b50b180ba1442857c88f1063220c41850ad806e11ca368c6190e8a1b442e250ab91321fe2223c41b088d42a61fc8448a14f192c23c50a58f7e428e442881ca1430ddc540509f80ba018c28846cd8e8a1b3284ec5dd0bf51b3636685c4a1370d04311802b0495426631084ab0cf5425e02b837504c61fce1d787cb110a1fca84ac2810156042a849d093023e044472050939bfe04647095091829e063206cc5ed087e1d7a06ac0d5001e036283ec52102453fbe21b8feea0e70814211819b045d41b621987430e061d943ae504f883641f2819c4050d3e1d2a818c3fb0b9e402e2f9844b1dbf211c424880c8423082411e419584061534108418f831e00440ca4e47806a117e320845d86b2096a04fc45f07a6117204ec09f001a0272721c05f01391dc6020846e8edf002c3b8876e9c7f02a40694e3b8be61d5471bc897108138d6184900a8feb10f483847c98c6a11b21d8c6370d0901de324867c80eb012c026804f0092043403a811b20da01dc71f8ea51dde3b7c02382dd0fee3c74137838b072e0e447808c99192e000418c831508860a3420583b107e21fd415187711d9e1f043bbc623049101de08e804b009201dc75384ff1c6501de08e804f009201dc3bb8e4120663caa3bbc077009213fc27e8e4680ef046c08e804d0092011c03b8ef11c823b8416e87618cde09ca03bc07500ee0134024804720621d8471b87770fee13fc72147778cde0b7472184bf209e420a3b0d03120da01d403b804d009241cc71b86490ce61aac023866f20560e2c1cc839709fe30045ff8e3b1c921f2424684f509f615a42bb85c50ec21ddc1d8873f088638d2839d03100ea01dc026804920e638da847c38b04e941ce16e866f008e1f24246904fa0e609d271ac5f70ed11f2625c8e3d0f92413c71a84ed1c623914846c03f21170aac31e8258a113154c2ab85c48fef198c13947778fe61fdc3b6877710ea216c37f86070cf541460009050a10f0cac1f850858dde1cf2841c4bf21031984246507f86460e7283ec3fb089541ee82c87f4a0f3221442a48358eee20d42cf5077851a0c5a825c207209541d60a781d0a0e706ec4a950718e861d82837c8690fed41b6836836f023601340278049008e38fc7778edf05ba09ba836c11d009a01248368ee11c6f13fc71b506d808e0dbc8135031823604740278049206141ae0218018a0d315042cf50678c7611b2832c63b08e91e7e82f867a800f001c000879e90c32214430506389ea13ec2bb85c4a0c3308c61085c4a0bf416442b505d8c86010c2384819907e20623cfc1690f3e167a82dc83320b3221c3e05057874e253282ac15107e1414e01f836103211f263248621000219ec05c885f04921dee3bd87c8815f0834057504f8a96413a16dc2db05ae0fc2827c0010c42192482750518c42413e33d901708c941364348834a09717141ed82228f7b13fc27e82f68eff1ef42f9877f1095412613a86630cde134281cc01703a91ece81c87b2a08f1aac17b5045908217ca821c74304ee19a43368760a08319b413a503f82aa072a81ec14f03953f462e48fd0a077104c10f50399132210281bc18502e6006281ac16f02fe006210fc5cb043d40ce280850d1e3540c67788e3909fe3bba817c5eb0412042411f502d8e8617a435f875ea05719bc13b5021881a116a80dc20720411e8643487a08f3f406c3cf5029910e2052813c66f04e940963d588428fbb22343ee50239116210a810c40d0441407e40c883f0f8d40762cf88152037221c41950198cf6405e40a888710ad405634586a28fdb1fb4441888ea0270a0417950118efa224a807c0b10d2e401a806c8971111402e20584549faf0efc7eb500987ca0bea803c28105753fce20c8ff2a00b3fe42245003900e1eae44687aaa0033fe422347d78eda1f5c13f4fff86463ff6140840f07e13fee10182109ff3222c4034ff7882205e42274ff58442087420881909fe70c7c1c04ff1830207fa7f7c209036608f27f6c63f08e53fae3df8fe9910a1f2a7f3c8a3088e203e3bf880e909b1db4426860a913f227c3f0c86d0fc13f960a780189fc7082411f4fe18a661582445c88d11153f7e4028fdd91321eca7edc8a10f7721243dd48979132225a7ecc0b105753f5e20484549fab182c42a888510993f4e44b889910093f4620982209f9f106c1fc820305fe112c05a880d04261df63be87ae9f9b048c7e5c7ab111a1e6210fc20702f6087a227c207043d113622783c908993f2610183f904213f1e10285d3083a08ba7e2c3ab083211327e1c4d90a1d) (ReplayFast.packedGroup 6 0x1b22305c8530c151ff6428860a8b4f20e42d347fb907a169a3f5c83b0b4d14c6417853087a31ffc1e847e98ffa0f423ecc7fb07a10c863f483208eeb1fac190427f8fb209fa005c77500151dce3b9800a8ed71dac00547798ef2002a8d9c2072365467602a919ca4731724875517b80b645ea8cac4a1232914d63a28534a1ff18a487f50db80b6436a71ac42f1c69423e035908e9fa3081c7e8415b8416056a36bc7450dad1d6e3a1875a8ebb1d0c3ae475f8e861d7a10dc20704350876103821c8447081c11146958e8e1a5211dc2090475090610482408473082411c5237880e1d22820c06b208147562f491d4a39b19ac8e6517980d645e28d1c067234503663a180d8a05701bc815523587ca0f7c1ce52338c9a456c23c52318a6615f2917c1ab003103ae0758018a45b12ac908522b80be07c404d4e4383e2390a914c64f2416099215fc4db0b890ae615c83d7057d48762d68514a3a304bc04a51378b4e0f4490e883ca26b015c8e89135226d48062559200a44f1c4c2c05225805a4802911c64b24164532910c5a920f316b428847cb8c9a1f2c83c911aa43f18ec8d54fff886a3ffa3d7c7af07a2487642487fea4370cc40c8481d80c246123eac8030fa91f2e3e5881d04ca11fc1b7856903a1430e03b82c92185486616490c4a42f1a2c7e152158bca1fd2909c64d0ed948460169099202e4802907c06101354836042920ba18219ea820c399208148268888238a40f16ec2c35205858203921c6c38d240719b4138438384ea09cc1c182daa40318848a751ff8ada2a5a8fec04d0cf6475c8f751fb8d9a17140ab853ea22f005c0c945598ab2445a8fcc2d104c547de32791aea3eb46741689174a1bb193486e51f3821e01fa87bc06b073243da8f8c64d08f947be00f81e7010147b60808018a3d715bc23f51e98716409a8f3c64f22ed479605485c4a3c718843248678a3c3046c03f51df8c3e446a8c2c66d2309477634685c4a3b718e48ecc68b0d4144163c591050cf1475e882878aa3ab1afc3fa51d38e0202028e8c14903ba06a28ddc1f32375473e867807a8a17142c2e251cd80da15ec24648638d12213e357860b10c6221c4274009801203928e5c04108e1219e43e886910cd472620f8e3b8ba238ea43bc6510d12145e37f918f10ed144e28985b50a2d1e3e442878e90cb21ec43250bfa17e0c1a8e3c0a101c9471607d809c8ff322643fc83d0a38746d48ce51c1a37a01f28b1c56f22c546fe3189014a37b1e2c401882708f5458e32d916306ea45ea40ac1e9102945c602d917122f520ce38983a08acf07b404d45638ac616ac2b348158a9600b42cf8833106e221c41f881510fe119430386fea34f016c8d35171a2e21f528ddc033013546e63898582a2c7458c23f51b788fa46d60728793104146ce2e5821ca36316ec2da857ca3172054443805b231542fe85f87ca902700b42a5814908ca06a440987a3910a1e8a8d7c37504c946b62dd857ca35700f423851a985821aba8d3d16d22c602128b9c04f22e602022d1c8150a96221c41985a2a34b0d6c0c7423d847a43f28d1c2dd0fed15d61be857522f6458e8b18824a34318c401e919f897611c28b3d16710394676329847ca33706ec0fe5199809e11f28cbc7030c314656027916ca327181485e519189761a128c7c887109e182a43ac88510e9463600180e4a317207c86d5189a2e601f28c3c01701ad438602680858cb24382041c083000202128c2c38d04e941d60f79074a307196c85e51818f561ed28bfc28907e1431e28681428e03431c40a46fd842e064a304c7010c121bf28bec02322a945ee32d8264a2f3198c84750d183be0dd48688082a2ef0b1c1315175904a458c13151738f1645c6401882721b545be01c9090a2db195c2b6847ea2d70b7c3fb485f90be1f523f9c7f3226d45a63278375226e43048ae5167910a1e0404042ad855a0a941f85165a052207a8b1c83f0fa5458630b86c0a2bf0abc069515d8c3a19ea8adc67b22b3428c42a51578592098a8aac62b0a9211922c2c4bd2159160e2c185b30b09454e2998580a2a31b2c31f8618a29f152c232514d86fa44da42fc80310be19da2bac6570aea11fa8a5d11b009e452642e914781021e2641f8788a28b017c04d51438cd60e8e031848c87430e841ee83a2a28300c409490f8a27f0ddc13290c10cf944f63e7879390f61e4a89dc011001a072a89cc00d039944de327805704c944d63e887a790d21e9a899c52921390db6385870d039d0da61b683d506d144c610285d108561d4c7ed822ea25f178c240857ca25b171c895c5db0bf5409e0379026a25306d42f38580a24f05ec2e58560a05b10f48165125806202546e4c01301a5074e0f581e71ce9073e0e98015039d36de6d38dc9068e36da891c03b04a91aa60a7818a8d4b171c2fd460f8d52183c3525121817240cc34f829f223f22443efc86d0fbd447628b850f015a042a88dc64d0cf54466321825ca22f15542e25115814e033a11fc3d907a6178411f511381fe0062888c437087609da887c435073544360a781cca217183430786c0a2131d9c30051078b6e1442882c80310bd440e02d91018cf61db63b68854a1ff009c14d8248a1fb029c08550fb8bc6171287cc0a701a542ae18f83d121562222877c17321dd43de3368276a1e716a487950f58bba)) (q (ReplayFast.packedGroup 6 0x4e2600f91ef0e024802941c54f25054e1e08690bca27f019c89f53858f1221749c1c64f0cf54e063279098a6ff00e491e8192a6fb028c13087db81c606843b742cd8c46008432780490f061e0482c8fe90eee092c41e924d04ca0c7c1fe82cd059e1fe43ed829ea6f7007c256914ea6f300ec12c42578c82095a9bbc3410489464631a9190a69f190c9a753758c5a0d1c03d93738f82092a99cc03f2671486e317921aa6e3179c7f1536f8286035237ec0390df94db6321804325e94dae1398fff04e94da601f835d04aa104c3545367807e19041b0825a925b249c240892ca6cb00f42375363822a42f29b0c62326394d7e321935d808611d29adc07f26131e2498453598fce0c1a9abc64d094600849aac62326950a2e349828aa6a7008c04053518c4619243cf931ca3e7007402491f2a69f010c239534d803a192408e934ba20a01fa969d2d304954d26168924ca68f12e48d551018c9244029a2c62f229d4d0e317824926830a3487c533f8c6a13148d5533d80864bda7f6c0411fd94cee14a83068a1718d48cf45058a0a142a8abc65522ad4ce631b933786ae096a999c34326654c9632a801d021e4c9299ac8950e994cce316824aa65f194c9975331898a1a12997c01d023a42f2996c6610d094cae191839ea0f741ec1d752d3a5a605a297cc54b25f14ca632a8262a4c70e8493153278caa013408b932585a20e1e03f90cf04c50e0e03592f686a70d4c1c1860d04b609641a582a305b60fc41c3826e86a70a9c1a98254a647007408793218092467485c807ca63f126c33c531780a64c5a98ec027052a092298dc02d26330d0412551af80ae46ba98bc0a3022249f2985c02f092a4c2c12552d7a5ae215a98ac323086a0e7a42cc30710b219f2989c5a90b01401e2079006a62306bc0ad530f806a018497b530d8c6e0962985d05910ae446a984c85d0cf943ee29990faa60f16cc2fd5305805e18bc8a783410ef7206c3bd824aa607017c04a5301a51a1efa97fc1ed01294bf602f8098a5f715bc24c847ea5f318bc124901f08c94bde331863725eb09d4139825b1ffe0962979c64304b54bc6205845525df0f7c15d52ed89961a12975c037098e0262974c64304b14b9e1548258a5cb47ac2b78835906a208a971c05f03e20252970d09b25bf188c3cf52dd806e026296dc06101294b662f1857ca5af416412552d580c6130c04c52d38f421f12968c03709920262967c4c101314b3602e8094a59700bc311867910ae416412492c9851a4502963c6230cf54b16327924aa43700bc232824b0a82486a927c64f249d4b0e02691eea2eb196c02d82c922e94b0633780fb04e549de326849b08fa428c42a9276a57f0bb43348276a57b053c075910ca27f0bb489f52bb886e0e7a94bd29708f147ae02c91eaa5731b0c8aa86ff0ffe205a1dcc3b908a94ade02a919d059646d295ac32306c54ace336827281d30cac29a40e7a02e19f2002c0e9000a039a958c15b00314abe42b8674a55b1bbc3768474a55716e42e18510a553156c23a52a788ee144a952c6130d414a8e218845aa5431bbc2ae529f8b66157a7fac4311fe94a762e3909ca24b0abc892529b86620f1a94cc45306314a5e8268822a3ef015c8fb45a38b46204289ac37d0ae244d294ac5c70abd493e92791e6a527479c7f4867ea52317bc3b4528f90aa4a3685190daa517193423e862122b54a262f68fe2a50f188491452858c3e19ea941c62b08c949de93b8678a503254c54b819d141d1dce3b980e4a4ff00dc934527d858e44f293dc063013549e62188238a4ef186c2385275886e08e2939c0a901a149c6192815a960b2bbc0d28b04a4df00c404c526d80c20262935c32902b549a631a84708ee71e4c3b952678b6a17ea932c2df2195498e1ba8a80a4c311c4237863f0ac119fe42a867d8cfe181433e525f8bc208ea92ec8550ce9496e767856f1d393fb62ad8feca4b3018c8405257998e33242e252558bd608ea929c7790fa549463188684a0f3017c83c524fa182492a8f3c05323cd49363278262a497188433c52498cce1232923c7410d961cfa1afc35f0ab9474602a91d0a2eb45d486d52458c3e19fa921c63b08e149060a79078a47f16cc2dd8510a47b030400c523b8ece027a912c5e11fc548662e48411044148363b18600a4130dbc39051f58b92087289ec0e5227a098a8efc5b30ac1474686d865b058e45d28b1d09d0bba48728a5c2df227f19a413951218bd610fc7f1400b8f42002a83cc1cd03a210dc7fac5eb1fc53fce43286ae913319bc246488da13a177483c481383ba204a443c64f227d2216251914a90fb081c7fa487b8c9e4862437c64f218521b6327920c90d3082490448538ca647d2428c05b22c521262029120908f01748e8483f893e477a41ec04923cd20ee32e8684907301348bb457580b615d2115c205045508c610282308427080c109421584060852107c203041d20de1d38ff284670814119422f840a08ba116c2050459204625592248f6320443d8479d90221e723fdc8490ff520b6424884690072124416477590061dd23c5c8030f151de641f8778905f20fc41b4825907e2092415c86d10551e6e436879a8fd722343f547d9911a1f62414c88d1051169e44c85a68fff21a443e427f90f609fa190c88706411e36443878c8ed722143b546c990de) (q (ReplayFast.packedGroup 6 0x52745e58623004219f442b885d20b21e241258c8f0662075c0f081e717862efc02086a8a93b469408d820d041641ac984801d0416082403a807f03ae07ac0f0804d197e3174a5c8cb6991f527464751a5a6c24164a764c8f810601d40908be281cf039c6454c77809e11fa073d30929de53ac07380230c42204423291550a82323ca78811b00ea01fc0eb8c77009a081c67e91a5187131de63b94f1840e2efc5f8835b031e075c0f7808100962f0a63bc2070412046c03a807f03ae078402794f12866063c1ad8c76a9e331248f48c2ca9df53ac5be8b9929de192c3278bb7230a2e4aa77c0290c42082c103867b245a215c5c2902920b211948aa93a90a822ecc5c7835b007e064aa75d4eb29db215c33e54eb841608348149059102219f442e878929d22df45c293a9171e00fc00c54e9804607ac0418075024252745f154e78a4e0512a72c6210c4634240218cbaa9c7192c33d54e1849e0ad2a6fc85d2509537602794db83d60202a6cc6130d4d535e3318684a9ab0ddc53854c9a99243faa59cc8b2966328aa69c04b03b201eaa68cc97092a327aa67c495223552cea598bc6a99b013c30e84a30c9a4d2aa65c4b50a1a3572a64c7c70f1201d2a63c72f1aa9531602085610f9152ce14c94b299bb33743978cd4a98700d464054c1a0b21f92a5fc38b227552f627f8d72a977082c10481d703ca076465f8c5d29730e2c0e554b7a3ae01faa5ac04d22ad52ce1ec83eb0576297aa53c20d0412529aa58c2cb02220c1aa57d4af05960b1c67c54af8b8616e42d885bf180e0b2483054ad99ca0b1c60754aba19e01faa54c41d0891529e098810aa94b193485e479f8f3e1ddaa51c7772943416442b8676a93f082c1068018a93b02049cf804f177a13fc5ef48358ada20d48b6536d8cde01bc9b6549b817a084aa4cc63b0c721572a4bd0050e9552562f38713038e1602404c7f11011524e3a386910b8952462e580ad014e17141ed8220a91f06fc0e28018a91b174410187eaa8d30d84a34548b850e0bdaa44c4370bce071c1085487886e06cc11c54858bce06d411d54838bce06d41085481886e070c11c547fa8e251f681285f2a8f7048c3cec79d109551e62dd85b50b0151de44b8fdd085650fc11886ab01b61462903c5e3240e1462a3ac5330bc61204897857f28e71bcc0cb9130a8e3100c05a8212a8df17442e98a40a8db02c406d8140a8d71c3421c85e90eb951761fb82ff28b9185e30b86f0a8d3190412e54678bc6122c28c5465887a0be638585e50eb90bd617c83df05e9518e2f181af0b0151860bd91b2a8731044a1c545f8e164752a2ec27b053d510638e9440a8b705ec2af5459837207f2a2bc5c91fed51567e98752a8a709ec1808848a8a314ec0ad544f885e0c52a26c0330131512e217840d078a512aa15c3c52855512e3b38458a8930bf491d544788120efc22c544580ce09baa21d0270a2551060dd839ea87f10ac2ec8754a87b136c057543b885e0c3422a543982f2086aa1bc76727c14f9e0ae93e6a85310bca1451618c2a4582a1ac5c9226550ce1c5806b20794e4e3699392a08f036c823543187821162a17c5c7277d50b63b2902ca857103422c5429861a3f5aa13c69f0e9950962ef87630bf9508e18f94218dc20d22a0fc807283b222c819540d89b65032a0dc269221d506636c9236a82f107c3a943b9885a0ee291dc3c52475505620086e10e914fbe20980cb043605ac0bb93b70b5a021c00c90e527de04bc057541181925042a09c281061603ec35f843d05ed50460618018a81f1d8c9f0540d81de02baa05c32306cd50268008748a80f3fe43a548838702220c3a9540583021582a01c5c91fa2113c01c80c502d600621a4c40106921d22a00c7f10f6d4ffe31f8470a7fb19a413853f988264fe29fdc53702b54fe62e493b6a7ef0f1422a53ef8196086c9f782baa7eb4fb415a53f38b924f529f8c4330eca102c1e28458a7df0ad40bb93ed8c7a096a9f5c4070d2e1d2a22dc40b0612116a9f4c5330afd4f9e36c8366a7cb032c10d53e3878a027a9f0c5290c014f7e2d59132a7bb06041b353db8b8e44ca9ecc06700314e6e29f939aa76318449d853d78b921d9c9eac5dd0bf94f4e036903ca7a317847f753cf885a0eec22c53b988764ee29e6c42b0ea64f2e7ed82308fdb057c7fd43498fda0d229e4c3e5056d4f1e0c3844e88b710bc22d53c58df21d4a9e1c76710554f0618f87f886770cec15053bf8bb617f29dec3fd017a4eee0b38214a77303dc912482b8b8e17f2401c803112513c6448882b09e14ede0658220a76b15842ae93b38082490a9d8c6170d414ebe0cb86f3073d4eb60068272a0fb172411047b98172037c180823120fa1e6c3dc53ab809a128432d8081217211fa9d4c62f26394e9e0f6910ca74b07a42a5802d203a11929d1c637006a09629d0d259098606ec04d5259898649629cfc049022a01ea9cec1e526361f04041501f805e4ccc80f9154a73700e40c98207043217128e5c63523953f960328fe4a733196c1315397a63a046c86453958f12020a9c9c151065d4afe03392bea723188c01087830f0241647f48777049649349c7c3fd04f61f823f4c021023643249b04075810201d404147e18c9e01349268265063e0b5621082d50fc21fa29c6c64f258d4e2e32e83b0a3a7008c0f591d322a9) (ReplayFast.packedGroup 6 0x2ab485d91911aaa4cec2538ccb97ce0a54665533ba3223554105820d003200cc27491c597ce2fb45df91a58c9248426bdc5c301ce2e141f585b907c2198c139827505ee35ec28750bb97c60a547684d559aaa2f6a6bdc3e107ce496426191c5173b0ef40dd8b9c9a6700cc0fc4b8587d60f641f08d33056a35ec5c282f314a6081c4d880bd178d2e168d28b85267535ee8d28b851a66326c0738c8b217635eca568c8aa1774ceca7a90bb196e0b2466850bba32242ec6788ce519f2129c9a850bb859242eaa7acbcf05922fb2a56cc850592329a99dc50d192d469664d80e71916469499d919109d252b2a77cc1b058e33c2a74ccb7058e300a9c6ccb723ce332a99dcc9b191646941f083eb05e20f6469982b501ce52cc8c8933b271a294c14a8cc3094e332a9c6c5c30b724e3299dcc9b1916469408f83e107d60bc41ec8d33056a039c1058207041a4cec00c538da37e145299dd19314cd46961f583d91a660ad464d80e7191652cc2e1820b0b7208345e78bbd0a2a006401b8bdb234a46fc9278be6a34b2f6c8df84a717cd2e161ec83eb1a660ad464d80e729662e148c884e91925464e04788db917a02f446d5191806e527a6bdd4b30d160f641f58d33056a54125c2c4770b8616e45e78bcb1af62e145f34d7b893635de947938c9aab0a546614d33955a039a620c03500312ea61f583e1041a0824085850d05e52e9618382951da22ab601a949e916b11dca75481586862952073d4b31916039c40a88b5155a18c48ec94ea970b46fc2874b7d99a234cc99c8c54955b2f9c5d48d6d1aba53bc027849d003a082c10684e91a8641ac6659193272d22d60738c9f296622d4496c63123b122d6556881519160fac2dc83e10b7e2e145be91e90ec2409c8c282f70b024204960950729de24b46388d7b0ae207841de88b4925b123c5d28d51125a31a25d2cba509d22fd25d2c48f09d22f0c496c57112592df65c28815174a2df45d7c4ad096634fa5d2c815170a2e945fc8d7f09d235525d2cba5170a083410580190036322c5d78bd717b653a43c1902922aa1cbc5f84baf974a2e14106820b0032006c40a8c8b175e34fc69594e90f0640a48aa872f1aed2ebe6458815174a53bc5c28aad09d253dc96088ec974b20545c2950697430ad43074b9d8e260e7a5c9c1eb18812e3e07d88e4970b2ab4337919096fb2e942528b9c955b469440a8ba1174a2df4105820d155a41ac99d4aada9662e14556868b0c620fac1ec94f4955b2e845c9881516fa2e1464583eb04160f641f0820d05e62ebc164950720d612ec15a8b8f052a2ab2a83cba516fa4cee2748b9c976f18c41f385bf0d161864399872d0dad2e86645881529de2e14a598631176e2f3c026933b1742466403f87811fd2455c8ec8beca9fb01fc8679156a6772edc40a84b317c52ede5db91a5970a198424791a4a5734cec66151cf809a473c8ab51a5a4a252ca5dbcc8b102a53bc5c294b30c622e848ec801d176e013403f87811fd2455c6b990bb89d235225dbcced176713a46724ba1970a2e663309190970b20540738c8b07d6082c1ec820d17ce2ea46b68cf102362e146c184e91a8641ac15a8ccb052a469446d4b85809a046c00e820b041a0b248ab87cf0fa61f9c3c4830700fe0a542548ccb20d6350a5c0c13b11b920560738c9f29fa322ca5983eb07b218c4a8382b521762df4a88951917422ebc329820d041641ac5ce802907d60f84342848f236e2e04a8482f304ea0dbc40a8bb70e522eea40ac685091e15b495c8bb30e664d9c5cc8815170954465d7820d041641ac1f583e10cc6198432f949f17260bcc01f82c9170a2edc5d08b9d0b7216c42df857d0abe152c2b68b0aa17742eca7e85c30b7254443308518aa2342eca7e94b30c625464a88551b979e33e467491b7180d546625f8684a17752cc85d9517891e545631892a50d09466600e802317b542ee27f820d04160f641f59507056a41aca7e8c8b1926325c5e38023009e046c85d8ca709fe325c3299198aa27324c24b8c96aa23170c2dc8518aa1f240c48f950d85fe23eaa85c6532179542610682090a4e042aa83c60f2965540617b8272a9fb52cc34594fd2a02541631886a2aa07008400e8bcaaa03039c64f5469807e51a2a7fc56918ed53f6a59868b07b20fac15a94b18c7a1a82073d4b307d6082c1ec820d01ce52c4a7e94ff20d60ad4a7954ff89fa53fc25784a3293953fe5d08495173953f6a5994b10d16039c1f5820b07b20834a7d863b20d653d615a86a6a963039c105820d29ea52c483594fba9f612bc25a8d3ea9f72e942538b9ca96353d40738c8b041a082425b8b7d175e2e3c5d2829526c2047c3e187e729620c1c5c082c1028a042aa7ac0e7096e53d2a7cc5c30b7216c42df925729f2358aa7ad4f519162df45d78b8f29f3192431194a126c153d60738c8b07d6082c1f0820d20d653e45d78b9d092a2e8427f8b8105ee53d2a7cc20d041641ac64584af094634ec27f94f79a920fac1f082f7181e53d61658a6ca9e718ec80a54f19a764d5c66154b7a96e492aa77c12102362f8a9abc04f26ad53b603f804f192d53ae2e185b90a1d52e602d887aa36f028c08892b6a34b143409f4c8f80aa46da073cc8b041608340738c8f16fa2e7483591a5171d323e6478c92a93b13f469d4c8f9916082c103820d20d6)))) (q (q (ReplayFast.packedGroup 6 0x4e74a5f8d269adb53c481494a5102231225c0cca3040e0834686804f17022f1c03f87830f12416442e8be701ae539488d4be799460a34158877719752f1e103820d178d2e060278207041a04345c0801b01a12e060868207041a03440868be68edb15d43b68b8097cf1934103803b197603541468d6c8edb04341038be7009e19343b690e701aa006c01d828d19a235b63bb90a508f91db632682070eda439c06a801b007a00ec1468cc30c461e7a3b6c64d009e1db48f14be7840e358c87394b701aa006c01d8d3b051a331c8f1905f0eed2e062ba820b040e08245c08be71ada52946b1864921aa478c310885710ba40a43c4846500fe020c2a080470096075c63681cb0716349c0f2916f18914356651820b041a34ec01e801919e2011c9aa50d1851a035a861c207041a300c06880d7025a360e1588ed09adb328c105820d0036000c0108ccb19e24adc9ec8c0299e3170c10385b90b6216fc1068bf124ad332e103820d17e23342601c207041a2fc46014be78aea328c103820d19962f1e00d8cf0970315d46518207041a2e043278bc71a1a2f9c85e8cf1804232ec5f8c2b101ad2f1e5e38b8097cf006c85e4bc7994e193c02690c2970315d46518ce926ae542465b45759946039c556804717022f1c03380651ada43545f38575179e33a4630801d0c9a01fc3c08bd3a14647aa2bac0e7178e019c6b68ca3170243545f38065008e2ab43278cf1003a2f4c5ef8bc30aea2fb4a5c90d10c3e2f5c3938bf099e3193c0738047155a01fc3c08fe9249a33c416490bd1a1933c63278aad217a358a5f3c0e7008e2ab468a8be719e2360c00e94fca1ab435496f84a11ab94b7e25194f89adb2f1c28080e7178e019c5c08aad1ada4b7c6ae8be719e200748c152df97022f1c6b68ca30d162ab496f864d217a4664a94c63b0d414b7e5c080e7008e2ab4a944d6da5be35b42518d588aeb2f9c5e18bcf17ea128c2ba55299aba2f7c6ac801d096a4d6aa7cc48f095e417469d54f38cb620e2900c68b21c5435686a9201094235745ef84af1a7653cca7c5325980646746684ccba402343468a8d1b0c9242f25e3caad00e604ec4764b81955a039c0398069170204fc4764b8181ce01bc5c083e100d20fac1788047001a328c27e8d55178e33c465b8cdf179e332c6724d558972490a5e3c0e7008e2f1c68d8d8319a22fb46a48ccb895e1fa25e3d50321aa039c0238aad23e61f4c3c4807f178e0b4452993251aaa12bc66553259a2a12bc68451f38caa455c13182d11815306e6788cf923c633925f1c4b920b92f1e60d84af181d038e60b8c7117c633b45e3801d01460b1c0714bc7a3e62f1a5c0c0e700d22ab40398b811a2a4c946889191096a54aa992cbd301ce01a4605806f19be011ca94932509fa346aa94c48f095e41746844b8181ce01a40378aad00e62e04a7794af2a5254ae034848509fa04fc4725529a95e12d427e952799da0b1c60b4b8187c2039c03483eb00de0bc4556807317015496247905caa37546c66f5523876e0f0c0e75521890a133aa84c03b2a11422e1be8571169141a6021908a801300240d44c5d8c7612dc2e1820b0b7216c42df820d00824d6400c925700d6193462e81e10ade47ac411904d20d211d2902d2050ec1547e07d813caa3b00e409e5519837607e2a88c66324a1542631e82b104b1541e2668098a9f71c9c2c054f7825204bc07354f5825e1442a68c035211544de318932c8e03170c2dc909e84531c048f74227844e08a489b54cb83ce2212969c62d068e4b4a071c0e30f01530e16381df06ea4e7c8678260a98320ec28c54b7807a439aa59c3eb07b2081c10680d101aa00ec15b54ad892e11f2a53c13524dd4d66105820d00de00629a6c62f005e4326864824888bb117412d913d86ae15823b5c2d10caa44f2071c78f1fd2098407181a10ed54cee25a864f26a94cbe2ec8230a5bf1274a6552b9a9f652dc69f527d880e1d2a908cfdf0891480668a84a31a191d860378760a38b201c2225193896a188c9a651918b8616e428a5185a6c242fea608306a17712749974d7b859242fc8ab4d438c6220ea005c00b02d12e160f0856f27552ab60738c8b178e044408d8bff00ba2e2a073d4b301ce2ab45e58b849883014c93e4bcb8c7600dc2638470970b039ca4f803300362e1464594c3178e324c61893610f8e20649004ba5a9a2324a5c2cc9f155a039ca5985c307d616e41f0863109961a1432e86630cc20bcca538518955b52cc5568bcb170a24b46b64b8581ce082c1068c4117962f8c6458b85155a44fc60b81110cd209cc16080e71da24d843e187e717492f6e96f93609797322c5ed80e723222f2c08f83eb04160f641068019006a0ad46a184e9006a081c6aa919314b5350e2538d5514bd2f6ea5980e723222ab44968bcb09d2350a5e5caad29662f2c4968be69797322c5c28aad227e039c105820d188246445ed84a7177a0464105820d003246445ed8033177e2f2c8c28bf50c9648425e5c033177e2f2c1ec83e717ae0d8c1a08a75011e237a556cd7b01ce2e1464583eb04160f64103820d155a42ec5f18d6d29d61d8400c82c1006a0ad47689361135e1f0c05b9358a177039c105820d1882322c0738b851af64644a4f803329d61d8416090bb023e13a46a18cc3257253049b050bb97ce2f6c25391c4955b) (ReplayFast.packedGroup 6 0x42f4302865317da418463a939701464c943b7825b029209c41988b7d06de077c1d74baf88ee546ca5793989753013c556807f0f023fa40738067194e455c64247038b720f841f385bf0e061d7439786d69703170c2dc9201020e1442365c4c524850bb6645800d04020fac1f086cb0cc61db41769500907b22fc0f291470f8d0bb6103800d01ce00f401c82ed0eda328c10086cb107a2e0406a828d0076006c6188c8125f2324a5c0c5c30b7204b4287483d8cc6123c928476d994624b410046cb8eda0bb46518201125a0034073803d19ca33a424b801b19f21b2c3299363180d1db61768ca30402545c496825f00360034365876d182645d4610476d809a045403f87811fd2428c8ab90db1ac51b2e1f583e105e6039c106820929d604b408542ed801a039c1008ca305da15d40268661007600e401e801b194618c45d786cb0eda30d4626812100fe4d343c0828d1fd2455c8df8c548edb00f45d7804d23de1e0c3c090291fd2455c9bd803b194618bc4968cd08d972ebc0268ca3188a330c69f81e7024247bc8e793750f0235246a68fe90d1618643658d510cb220e42868c0e85db08043308ca305da0b34100800d01ce00ec01c803d107a04843b687351afd20f6100800d01ce00ec1668c85007a006c41e8b8103ce020c3c1902920b22ea46919345197d2ea600680e7007a00ec00d8ba919864a0c66e4ba9917e4ccca638d4c972718bc9ce48bf8c5e4c6a456cb93115a058445f4b9382ce058c4524b818b7e16c400680e7007a00e42af866119460fac10383e1176e409c3b082f72582239c45e816102ce22a41da88de907b0034073803918611db669f8c4d1da24c1469545758cc20bb625f9250859b0804247866124a2328a100c201096e327a100cc9f0aea328c103820d05da2e04100801b004600843b680d7107a360a100cb8105da15d45c98201180611dc9ac803d293a34fa100c57505da2e045c9820126b200f401c803b1a7e3424605811509fe303a100c57505da2e045c982011946082c10682cd20d620f47688d731a2233b43118bfa859b33945d4804d1a12303c08a82cd00fd20f631d9346859b3424a578bfe8403328c0588201040e0834006804700de01a406b90e7107a0ac40868d55198601fc67282cd181d2e4e5c082ed0aea328c103820d08c22e4c5e3800d008e01a441e84fd21ce035c086828d056201fc9a68cbb29d22ffa41ecd11107a33b25e3cb9317020bb45e38c0389fa33b40268c0309fa143441ecc17022a52ac41e4bc7972618842308b8105da15d45e38cdf009a527c01c938918792f1e5d494af178e01245ff8c1b822a01fa5ffc7810f123fa442e924d18352f1e6038bc717f7013443d4ba980e6036c5d48bc7021a04b43248ced009a4ae25c9cb8105da15d49ac80391726322c08a8bff189a13fc5fd4bff97fe04548d28bc697ff143427e8d1117cf045460b4b938aea0bb49ac803b007218845c08b9317ce31348f184fd18a92f9e17693590aea00e401d862117262e04039820717fe1e0c82c8be70a1a13f47688777051a4dba601c4fd1a212f9e1f583e117ce0bdc3b04be781b62f9a5ffc1e701052f9e8f18bc78b8616e42d885bf297a41825c0c2ed0aea2f1c5c0803d007200ec6018be717fe143460586210cfa2e4e006820910ae217481490590f12119403f80830096075c6138c2d297e2e4a613cc492975302e1048cc3188a188c6a486490cf2215c42e90590f12426c04194d31a46075ca5f8c6897ff00f45f3803b0072328c5ff8cc3188a303c311804900fe1e0c3c4905910ba092c33c83470c9619246a68d51181635225ffc03d17ce00ec01c851b00e6328c1038c27028603541468bff0f061e2482c885d0eee478c9258c350c964a0c61c4bff80fe01245ff4c278412206c814878b10ae01fc041924b0092012c0eb864b17fa309c1cc913a9893058c1254c3999a2336466a8c0b8d161b2c31c90d297cf081c0868121022e3424605850d1a361924925885720b22f9c06a4c03970200341768c03021a048408b8ba91815300e2ba8b8100722f1c601807f010601340f38c38980715d45c0803b007200f45e382ed0f1221746018c49009a4cea624c78910ba1e0c8148ca319ca306c61c868b0cce4a0c9258cfd0c9618e468086cb0c31300e66192c5196d2e061769359178e15d4103820d01ae439c146810d17021ddc3e3878900fe01346424b81a1ce0434651820d040e035c158828d26b232ec65b804d1af601fc66887811fd220f45c04bc785da15d46518207041a000400d8021178e4d6409080d7051a0ac465b8d7b19964a4c5c0c50d18051db6a848cc285db15d40398ca30eda2e04176801b0046008400f8cf11892146c103820d01ae0ac466184d3243d31266518207041a430c06b82b1198630d431d84750ab6317466a938d218220fa176c207041a0bb4624810d01a1312662482ed294a328c103820d1ab2439c09680d718260a341588049198e01fc3e0877698930bb40908c490f0653b2624c1211946170c10385b90b6216fc106905901ae0a341588777294a495a176cc490076003414680c905da41643bb8c8085db0bb440f91f1192d0bb61068209009e01340248ce918260bb40854c49807600e401e8207041203540868d6d0f0601fc041804f009a012c0eb8d3b1892331c6748c6d0c42)) (q (ReplayFast.packedGroup 6 0x8c21e7c3fb2066212444a83cf101e112a8bbc43707e145be3ef945ca2bf065c0fc514f80764b9a63ac41118e9451e0d285d7045d44660c08562a2031864873d06104d60e7286ac3e5057943461a782bca1871b6c8c750c185720af41408318a0c31c1c3888618853f02e414f501986464aea76fc5e30a29360e24085828f73109c3dc4d7f97fa4fba6b9c02b26e935b6248921294d312545344169805605a2429c4b710a5358e327915c9abb081ca484d5987f6525a6a8c04d29b5353625094dc9a93009ca644d3f89564e2269dc055238534ae24d91009a4f18bc9854d238c9a4c7a68dc4a7249d168e25585a29a2b12ac9434d11892a4a2a686c63f08d9061e2e581869a1319248ae4d058c3e538a2dcc62d0b713406181950c99fb013ca564cf988725102678c53b28c533b6299945a99d3007ca694ce58bb24f323f6c3ff0fd901d600e807499bf12dc9614cdd80564dda66cc6352661335602c92fa99a301bc9604ccb809a4d22663c02d229d330e01e915e997f014c8bb4cbb8806526a613c5d9184d303e2128c0e975f17a45d747db80c61f6a65bc05b2731329e256917c993f00b49414c9783de50ca645c05f274d321620294269903104c9db4c758b964f1a638c431244931b632982cb18d31a243574c63881a087a630c5eb1805097631e825c8ed718fc3b54c5d80864ba262ac4c924fd22660378898989b010c88c4c4588563f7444b8c44989310c4a414c458bb2309c11786f3032e160261ec4492006526a61cd05d243e0ad261ac44f0442029c81b4c2d830a088a613c42b0ea5308620387ab11163fec9f39236982f0584609c4071ff5303e2ea93c49817177c21c875c980f17647ee8897045e0de43a94c03887604241204187830e1bbc2b04bff8826500a5fec0cb28712fee0cd8fc697f31c341cf4bf5838e49d25f8c411043d002e051802500152fb62eb819d045d2f9e07c813c97bf17ac5ebc0f91fc52f3e71b8752978f17b421f875c97871bbca024bbf9dbe17ca5dec1b3086e0e6a5dbc2f305ee029c9ec4bb3881e4f241b24baf8d721c243ad4ba98d6618625d2c40704252e0605b821296fb10cc5454aad8e12465a12ec03b05620972534c0230c42221432686212236008c42b88552052428c232858d18ed24960108623110905a62a6834702d11bf601c8217230e1bf245ac04d2499214e310901922f91f6e26094a68ef740a482c921a8ed701049544703898649fa380c02f0c5e11922e1c05f029e07b40e845b9868e092a176c3752451080631084ab10f5038e0718b8b04020bb402e94f685db328c10082ed0e02018402f8063021a16e45e587028b7316e42df857f07c20fac178848f19461dec90f876b1ab2170c638856f14d11dae023848f194612642588c1317be33a46ae80a31a861dac6b1477b8ef635642528d3a8ef7124c24c8d3e8e07324c2498c9685db080417687018ef6527a176c3eb0b720f842df820900c60224030805f010e0bc42bf8a6725020bb2100c77b0402439c073420184021dec2dc85bf00c60184045805d00be15fc38183e107d60bc410488dd1152231c474819d05db1f6c631420199460fac2dc83e10b7e0bb40738aad00c6018402e805f05e215fc10088dd10a634546868c630e0215bc492485385da039c55683e100c20fac02e82f111ba08040318ca329de1c0447247db98c20b1c5fe4701974a2f2c25885c284030bb40738ca31a86018c10042ed8ef602643bd82ed0e011b2e317802f0d951dee006803101cd1db602d88528d974a0c1a3877a8b87549c68842ed826a439a166c02f0c5e0922100c5c30b72017428c40e399460804071848f0c6220ec16694eb19460bb407182cd04021b2ca894703a1ce2ab2166c2cd01c7322c1768ca30402082c103820d01c61b2c45a870326b212fc27f84fd0032011c036876d21ce035c086828d05622ea23b6c3e107d60bc4a5783e7155a01fc3c187811fd21e3c3b691f3179e301c6308d050fb61cd41cd8aee8edb170c2dc85b10b7e2fb467c906126fa31d2071c0e30e071db464b40e385da0834105801901c6080465191a105da4d6464583eb07c2011c03482f10e0654245be47038cc218c43814b7d978e2df4103820d19a23524868934c96fb081c10690d11af632dc9a68ce481c7038c645876d01ce2ab40238ca3040218c45ef801d00fe1e047f492ab00ce33a48ab91d91ac5038e1768c8b0eda039c55680e3008e328c10086310cc24d640368069233e46645d78b7d179e2f0c5de94c317ad2df65d98b8116fa13a46344baf99462edc8c84b8189d2348a5bed4c309d2303a071c0471ab24d64036806901c51c0e34586c10e0618623b6c76d16fa4664a81935f04022df43b6801d003e2efc0278aad2a064ce45eb81eb01061e04851916d17ea197c3c3904d1fd2328c17688b501ce11dc64585410b3e15bc5e18bf900ca01ac5c08bae96fb1db40108c812a12328a45ac0210046081c10686cb23322fc4661476d809e0bb41008ca3040e08345be876d116a1b2c873812d01ae043414682b100fe1e048519325269a303c8ce8d48916b1db445a4bc782422f9a5d4cc93269a32025becca3040224b45be47db81461f6a5bec04f155a01fc3c3906f0f02428c7f4878301ce322c1768ca3040218c42e183eb0b720f842d885bf17520bdc5d7866300d6) (q (ReplayFast.packedGroup 6 0xcc0c551478846451a807cba5201e1d2aadfc65f0e4156f63d58ffaa5e7010c9795401834a175c1c09401045d115e217830908ad56ee0088015012956e63758618a66b101c99a8ba4ab6f13042bf55b5807600e41b155b3822e36eaabed57d1009470e35a91c2ab631464240852cab5f00340c655ad86ce00fc1b255ab802600340694c07884a301c3d455a98bb210ac11755a78856301aad2c03124d94cbe215932e8cff3fa4247867eab47104440155a1ab1a00d41b1480382f24de4a1c44f389e6200c81954c3a9862a3a6e4c0311b920262acfc1eb1bf1111620c8444ab3b164c5ae559b8c6e18cc1b45599890253962f194e4ab2f1aac06d82f4a887510c17a46a38c721a8a129c18304a60da2acac06b05e9516ea2d8754ab270a1ca1e559189b243eaac7d43f085617649e5558d86c6560c12c558b8c7a1a8aac4c3230dda1b9c880517f8e8e45fa630c6b70d7a18620e1c897038609e6355943e8387108c1028fdd112e4cbc1bd80db0ff209e417b41bd838606f400c410982123184ac3c28b00d60bc2aaac0b128790dee21285d9184e0dec1174da1807200ec1b4428baaaa0bda055c0ab051536666cc8da1021e045c70d558587ee112aa74c43729d14de6ac1937906c54ebe2ec842b1fba225c9d7558386c619041b355818c1e3bd2abfc6f30b0d52de2f594b6a2ef0c8c8bb43d18f760f42abec897184d55ee20f844aaaf301940e5557782ea0d9aabac4332ae71d94a2355719ff2112aab7c3170ed23bf2ab6cff9246d55ae2188fe2a23f1014642911f053d55a62f58feea66b1ec499a5567aa724acc1cf556586e21fe2ab1c5bd0b5e157aab0d0030891557e2968f309f973f2c093555da1fa0034874555b83624952aacc3f902c23fea136d43d0d7a006413682faaaaf017403082f0aaab1af413a82f0a83706dca0d435187ca0d4415b4a6b94d62a3aaa9c47526be00f415a5551881e093ca7e554f88621162aa6c6690d81552e2da9549818a02baaa3c407170155163778474aa87444c92a55418a721c1437392e8aa7f036439591cea80b10ac2ec9405287d54f677483771e153f6e2158fdaaa7714342c153d9880e4f62a9cc323073554de0ee8daaaa6b08440328fe2aa67103c0c180cd04353bde04a8e010066086a76dc889112e303a728cedb1c720b4477b4e01806202526e9d113047136866d08e01023a39426cccda11b32044c6e9553180be072aa97d09521fa0aeaa96c4810bc6143aa95c031012d4b162f192c4aa4f226c6075303a2764c0aa8dc53f0b892ebe2a6800a8ebf17a45d78ba90ebd545e2eb842b181e0694a025513869e0fc2a80c1b32a022ef2a81c15d03f552962f58211294a3f8aa80c39f0cda09cc033823883a3017c0e854fd80620ad23abc6f30ead53e6035914a9fb70a04178901301b61aac7ed932ea9ef09445d954f185ee0bc433494ef80c209d27edcfdb287d53b637986ab0ea153ae3868bc6a9d31c4c0e3839ea9b7066c1c053fda7fa536aa6ec4eb0e950e361c694dc830f14cc0c354e5a47e15fa901d20329bb40ac137806b0b05536e81594450a2552b619193c71ffe1d14a5654d388320eac22454c98c3a19daa63d4bf03a1530e4ac83ab150921ce43986e2a97f0c940a78362a97b0fec3a454bb8e3a41c2a5cc6f3184d52de1ee832522263f8aa57c1971b0552b61918fff086a1d1c88054ab8dde06041b450d5881e43541b154a58356444a144c28925bd4b16962857e8d2b13643598694a93f1204267549da68a2e02a4dd1d5258619b41795043887e17b4821549787be0af2a48c3f91701518e2d5857ea8bb017403281f6a8b7465c45154418902144aa19d0270b05509e0dc84870b0550167ed822ea75f309c9d7822ea807201c22553c5883e4f12823d43f208e4cba9f7c1b518c13e162768f84a7cf40445d253d991161eac5d2874b01621a5c80352e78d7e4b9a9e6c3a10ec246e29e4c747050a0fc29e3c40f04a21bb41b252838bb24a0a9e2c889112a4ede6039196a45f06c491753a780ba02629ced3451ff54e6612886ed06d1444e0829112a5fb07fc97e81f8a72f14cc893538d884e08c28f6c10723d93ff610583251ff94dd620393751ff5040e34186ed0e7903f608180fca713093c0be8368a6fb090c1b1537781be109c8c35375a02248da9b7d0fd001a43e29b1c5ed1fdd4d562e685c4a69305c40c18018a68b400c225533b83663182998cfdf08954c9662e8562a5133f7c1184a23883610745115043a086019c944531f81622e9298dc669261701ac13952fb87ca0f5c1b240fd81fa006297cc16d00314ba619386d6a5cf10f48e782810212318482082faa42b1c2c90a52df89b21a5239cc32500311c6e37687388e2f1c6c38b52c58b76143a961c2f325720bda960c03d09a94ade22792b704414aee01d930ca573019c13a52b78072034a954c221089e00e487c5293a00611321e7c305079d424e8498e0d1de2044c71c528b823a3832943c2a906d54a0e06f8230a50343541b5527f87e20a1430c5275a42241ca927cfdf088929ae1818a6aa49b3fac125520180c209ba8f9c3171df9473e2f6843f20e1470e35d8618a34b0d2c15e51a18606413a38bc7170c3130d62e58c34853f1a7c14f519f8e1a47528ccc4192009465e4078448a323057436c8562a30f175c1184849883a) (ReplayFast.packedGroup 6 0x5b1e035910c9fb330845d283e51fb142a620e90a8ad8b0b2c997538d81be4e326cdcd99022a044408c8d9aad8716dc2e08514ad83178c2bf52fb8ed64bea6cac121023e3652b26c5b32c995afe036848cad7b311482247b38f6617cab17c66f0c3137fe2e987a90f563f744218231023217ca6cbd62f1b2e367c08d8dfead373b7c24648b1ad3622c271cd0410af91ba671c86e91b3e04847205281a50211bab5dc5d120155ae61fc900aad6f183424656b594b222825e7cbcf0be55ace5a9859516b55ac61ee83d306c946b68d68518ad5f013444356ad802e004406956ab89da384a0a9c15303195aa62b69232aaef16dc2e0850ea1bf102486f4189881e55dc1b28369031252daabbc40f020a03fc12791130e7255da29ac3270a6945de1049176987b100c61e564b881e0aa4b5448b1ac9622c2b54c36104355a9e9a4844ead4b17442f94351881e093c9c4835106c55a8e1fc8212ad4300f4068569f82f207faabdc3fb2af55a7633788992a821862b4dc59b0b2a22cab4cc9450b3628e2b4bc8af0b2e2472b4ac8dd2d1e3bc2988c53b26212716b4a89c906062712b4ac30506022742b49ccbb2d231ec444a90329c570a5c14a8e2aad1f147429088e4ad1b417423687710c7e0da2b45c6330c6e0d92b44d66708dd260e4c189810b222d524c1c5970b12260ab43c41f2ae14a06021928086a3103c1a85685914e165c46a56678822060c01e821aa517599c945551b864a0fa4193951aad07104439c934906cd5a061fd94a8acff43dc2be499f816e267a116c5d30efe08b2532c42714c94c461929310a9b31834a6c565d86ae5972ad9c0d12b651ba671c81150232370a29ac6e90a6959f662e855f06c21572b3dc00f001a042ab3cc0b7017226bab39c5e9239e10fcb395677809a464ab39d1cd042149fe207927e9f0b3e147c856718062050297cc03925f152ce01992f90135365e08a81111b2d039ea5980e6ab6756ccb3896731c2559d60f981f1256159ce0878dc2ace3044c08b8d96acdf018cb36c03501311ece3d9822eab6739046ff811d1b3d38e671c95b31de159ae01a93a685db015c176566982fa05b48895281881e00f40209280accf599c709811b1b85599e08f81211b2d4a2e778928b1b75599624686150a7d598e0da857eaa7301940339538acc30c14502565f8c761a9a529c53321f613d42bf48dd91ba294ab2ed05d06b2158ab28c73907e13b9616582c71dc9296641685f294a72994b288a5891bb294c46e557187f655c4a5e565b918e283450cc303140d232e4658a1906062322465c2ff060a232ab2cc5d3083a595e2f987b30461595629088c6aca7484411856518602238ab27c5ab02b559362dd8518aa1b0eac47048ddaa1a2372529c3050606294ab25c5971245411e44b8fdd05020c2c21a9046ac93172c640564781f25212b22c015001a064aadcc0f9290d1b9637295b8ac8732ec8019584ac8310dc5ef563f81f244829f6c2bb007e4fb2b02d03503fd4a8e20387ab11162e943a580b12c0902ae05592a2ac7b17ac2188bd6ac7740343a556398c72185e30b86a0ac6f0c7cb065635836e09a41d0439387260b6ab19c17b0445536e21194da99db172c676483d804620f2b18c5cb0441589eb139578978f03341c7c177043505561ca815481572f1c206954f087e17b4108838f2a6a448406c82070e8605541f880ab055a086c17c9074ac5f38346dd810f1c7158b60f88210ac5756ec0e85629806a0252b13c017002a042ab12c50d0a021332b11c63f0de105560aa86d38da60cba16ac27b05a9500618f842328014eee1ff93baac4309bc900806b03e9587e2d5912e9fcf3f9c607561d87f60e9ca0a84479ff2111ab0dc6ef27b958660d290f0ac2f06e402e81fcac2b065c37980db0d5651e4ad84c2d8b96104c0668c2ca50710a4941561388164f3aaebc4352bad513ea278458ac23178c622560f87f61d2a29cc7050a7215f2aadd1132ab60062368c66b0da1536e3db87f129b5583613d83fd0fb14a8e20692a2a9b70c7c1d494da8e9b10043a655b18bc656c476f52938e261cea404c3ad25261fb21bfc31f0832570c404837eac170e9c9274717887217a438b86b320e158263859152ac0f1c3483856058d2e0ae29e0c42127811c5e2f486190e2e1ae483856038072062ab00c6d50a760cbaaeac309085e102caea521d8b524872a2dc41f28b557fe26080968a7b14f436b55fd802e004406855fb9fba225c82343498dc2058c1a455f98a5a1442a4ec3f9293957de24084d2ab973fec91b815d2b9557d6ae29011282957ce203889b1146465e1739196abe31c4c39f53f788624fdaaf7c03101a157b630686c0abd70ca41cf48378df220daaf4cfdd112e4cbca1f80db0d560beaaf3c0d905c64482a5dc43929750ce63308618853b0ce414e525380b6494c65b55cb8db23f82173c4072b9502ae17380aaa1e3109437c90f1181d579620e844aabc70ad4af0c63d2bb1577e13482f0abbb18dc12d55db86561b9429a42d785ae48d2aecc03504b5575e7ee8897275e0f9482355d58502403c44d87b5208d574e38981bb2799574631b82b8ab9f06ecae6c5e322a5572e3d5888b1ff657261a29236a573198c95c55c78dd61d02ae2c3ff02ce3feaa10c1672841570e20c8448a01f101c3d5888b201d411e2159046ab83))))) (q (q (q (ReplayFast.packedGroup 6 0x549464c84a11719425e85b8ba70946356a0a3d525006a051caee92f329825c5c6af4bc3826a04e415d4147828e01742db95250b821444a92848f07da0f6c5e1809d026a04e464c9253092a325462e8bcb05752f0e0a3805d0b6e54943a385c10e8a530484b8d5f0c6e2f0c30c5097828e017ca928c6f00c233ac02e8c15010e075c19885b707c60fa4b88913d04820e941ba839b11c2282c06f9096a983127c929513daa4a123c2d785bd2e2e5c849a78e472279494e650814700ba549424785c10b6e18dca604bc38cba14620a3c48f006a02641f685c1028e2f0c12ad4a7026202ba0a3c035091e026c0eb80992a4a0fb41ed83e307d216f400c81472eaa2f0ca53813104aa0cc4a59815b03e206b4ad0828b057658845e5925319d62f8460a8d3d1896014cba5525389262f746088ce71a16311c01280a3058e494a5e1c48f006a026ca9285af0b7a5d349798bc3269d5d5e25884991abd5d56a92848f02724174ba6d74d094a124c6ad574d9a7a12646a0425587da0f6c12a825b0c7a0aeaa92d74d2a4a32529a3c2c914d93fceba486432c5e33cc9a38c5c90f31bfc3448ff310f15d4e42f91e6ae8f2ec45ca83ed07c60bccba38b96ae9b12acba657518faa099aba7c3ed0b820f6cb3787db013604e405782bb00324c4412a574dae923282628c3310136075c1f685c1026204d460e8be9015e014c00c94b3028e3144ba5c54b00155d2631b8338ae8f0b245314d8f89fa363aba2d309010558be3a387452c5d0d862b6847884bb0d8412e57438e8a1d0c33683990e41484e909883eae8312c45d3573f904a47c260ccd1323ce455c60c573d89fa352a60ccd751ab6143460c419983321dba8ebc67923ae3e5a9a3c28d2496190c0268d170cce3614b9e8be9268e35bc0908d7aae7b492c3338d85051a013468b811b1af50ce63a3874506715cee01d82a92e7304ac87c57378e8e17041f785b70b5e354c3688d3cae6b18744425733803a007c5e0573180ca1f2ab97ccf71e76013425b8886ae5b007408e807eae57128c0269212ae53193c94257278e8e0aacac55353895e4d4ab92c6f91a72340c1ba8c7aae475c8c5cf84a11a795c8e24984ad17455c8624f8d28ae3f12ac2588d40ae3b12c464e571b8e1e15f2b8cc49f19315c5e24f84ab1a795c565e58d8cae27436c6b4524b8e8e1d143218618a2bb1d1c3a2915d0c32191c333924b00ee352a922cd8b23c6351a8aec63d0c824574327924519fd45768ae92851b195c46326864f19d55c3e6b08bcb1ab55c366988bcb1a5930066438c8d23ce3002b85c6210c3e353ab84c65b197e3fac166570780b64312b82c29704915c0e02982c7218959b6030966cae0318fcb7454cf8c42533ab7fc40d04355bf62b686570dfd5bee1ab9122a18b193c862551d80665472b7cc41d0ba6402ab7bcddb0cbe1a12b7ac807032b1eac4458195246d55ce21f9572ad6b17842188210849b00ac316824c8acf017c01985669f375ad47cd8deaaddf416499947c18f824ccab5ec29714a93e6e2568f9aad6b124c2508de2a8ab123c23851e1803a478295dc02100fd43660f0856f0b3d3e5e026807e9f270aa495d4f8f8cb643627c5c7290e5a3c2a749c3471d253e261fd939c9e9b107c2ea94552af5376e3418a9b0e5218d478c84631bb618d431b8725153e52ac4ad96ef0b362a9a6edca7b0d06376c54d4e278ba25ad4a0b4ddb9bb6389a7a5c1390131376e31a87290e5a18c4b5e8a911f123d2c54383a71bb53d2e394872d0c6218d43898f4b0686376e7c58f95094a124c2568dda9e9718d431b8f4b1e9a12b492c8dd09f135af454886350e4a158c3798f89074e0eb4543895b0e261c340bd8aa3155627042ea9237201a505a7c4c7290e4a1cb47cb4e278e4a1cb431a96bd1f122a7a6edc4ed1bb63e4c7c787db1c4d3e263708a9108c63e242c583a715461c4c5434e378ba617cc71b8c26ade71a7c56d56ed8d3e23eaaa7d54f013e102c18a5645ac8a5132b6dc963017a24f24ccc9912db626625e7c5d1179d34ce699926cad7b18d434187250e525af2ad7c0152b5d5af6b7696f315362a7c553851d0b36163c4ad8aa318921c2c29996d3142a2aacb5e855cade72a6c2ca8aa6addb2a6cb768a9f08c63c62b78c4092d621162b77c95b153e164c2e3855d0a662a8ab76c5c72dd95af62d496bcaddb15742d985fc9e9b3d342498f4aadd710b41dd8454add3171c7f051a5881e0f948d25499801e00340489604a3bb5264350874723b95b9e6099181045d5b96292909ca7bb0c8c1da93dcad371a0426655a580ce1fda119c42b0465564eb4d8512889b203c2264d4d80423532a3bc1332b4916e6206954e8a7b00ac2dc43eb8202564a196c32d0a790a2635b828881c70fac071869707b20aea3e5c05b0f95089e1028226a68700bc9a152bd8bb251da5a6c065257925feb728b4d0b2e25fab72c59b0b2a2602b71c42515d95b361fc96ccadc303e40a154f78c6653da0c6c18d01ad5b7e5498a7f2a2e2832b6ec41f0836106457b495592aa166c2cb8a9492ab2554b6dc59512a55b667f68362831b005c0c656d78a2a136c06b56d5837646e2992c1810dde4c94a5556d38ba2174c50b56d1a78a40caa55c3c329555b3e009800d01ad5b36ab08212a62305b498856cb8c7e11d2b64c5d10ba623625f6c41d17d9) (ReplayFast.packedGroup 6 0xfbc2db85af09a658bc36897591b0d2f0e89e867300e6146c003924b0906134a22ec0070c86010c2d785bd08b9299e99b856090a7146cabb48358c9e04848eb420185920e1a003c835000e0804ba48d3d2e9a139c6b04201800e080464c463d8b8216dc858420190a6299c1008bc3194a20d43a387452a1218f430c866709d22fba5e1c7470e8a351c6a5863d0e4b199c30c4201906a051c1008d472a1218f4b93872517ba58bc685828d19ce047c16488588403192441a81470c4219d442b902909d220441008c0126ce2f4a100c1470c9220d4310867510ae40a4274915500023294a84863d2e4e58bc5ea820117a1299e42988351b023514a8484e917d121be16e96c290a732542738835906a001c4298d5f10de1cd46b5486f800e494c31b81470e8e1d1430c8d2907c60fa432f86631ad242846754853ae92328441ac83510a6327242dc05f25fd214e0038c9909fa32a241acc9d10de18740a3864910b6299c62788351786342c5cb8d070046302433c902910ba1e2442988111aa2355c68f4bc3993a216c41a8c4f14ce19244378bc3181240a4665886f0c3a001c0a38d090cf2215442e8fe90f1230946a786412c5e5cdc8708ce6984b13b40a3802303d620446a893530092355c5f9973b1849355e32093671b2534266928d3710224d9c6214ccb993a21bc3248c090d12187436c85bd0b5e15748614c098c9218740a392ae97872e7c43785af0b7a13b45bf82a9229e19045da85490aba5bca41acc4f14ce19244378689028e2f0c42b885520523fa44308c8d106a332c6048b9f176a13b464f8b7f1a122e1a665d1a90ec1302641a902910de051c6048ccb19ce33fc2768c9f17a230ec684c2a92df530264378835028e302468448358e8a19049b388349a1313fc6124c09a052192434486d918121cac6ab4c098c3a3024614c6c3231d302627f8c28978721bc30e975a94cf21bc00381470b5e16f45338d3d1a1e342442b902909da20445f08c4b05524d9c891967d1ace1524b794a6794ce323242dcc9d10de1a5c627885b006a018c260966f02622f0cba796b704b1216e64e8c4f05fa1924437861d028e0fb41f18c09173e19e442a8fe918d2216c6734c69859222d2604cc9d10de051c2768c4f23c621544308c0918d20b04164876117a131a63248c6910dd30260a391e310aa218464e8c4f0c9221bc3448c090d5e314616082c90ec22e52604c147193a21bc8f180230d56313c42e878918a223b408a885510c219243448c089b2758bc61d4c0985fa0fb41f186af09fe1ef41648c0898a30bf41f683e3021a04b47cb807f05ee0124604c7611811313e0038c9890df001c437974d1ac121be0a387470e8a5d244378d451b02542431e972717d258bc30c8d17005233cc32386671b0a0b241c38bab006a018c260966f18a2096a1c3c11b009a0e1a437c4fd2c4221ba611d155202e4262533c4c1027259ba437cc23028e0fb41f18d471a96342c31e962f19ce0bcc164886f14ce01342608b9e9847051c61192450c7a58bc8ae4c2398465d3468c4c2390aa3fa46278d8b0c7a58bc67d91e709fe308a627c8572052051c3248a9b09825d345d6881110a6364a5e2c3ed07c6216e3de87608e4b1d1cac545658b82441a2a7c05523e1001e0038c9486c31974abb400790b6139c6278637178a05741b081470a9e558c3a286f10e4a1ccc1988d7d1a5a152c003454f82ba16bc2de85651af2153c54f4d6d89ce35ba627c36108ee051c2668a9a90b70d843a3885b296235c242dcbc502ba0d8423b81470e8e1d14ab18c4f0c82152c42d8a94989f2f140ae956306c211dc0a384e91802153c54a84cd2e9a313a688d0d32aed30066c6950917e52f165e2836119392f16600874709ce13a45e286370d42313e31b81470e8e1d145f5914f1a321864331865d19ee30be8ba8d8a978b13a42738c2f178a313c5f48b7f009e35b4a674bc58ace2f12617c36108ee13325e2cc4f178a01646174c4faa123292617cd1117d130061b08c4f09ce13a45e9cc532a122f0242dd69b0c310d860a3974b0c9a216c9b38c95213248b442a90a323d630bc1b08c592082436c61d43618c9a0d8242dd74b0c9a530423b81470e8a16bc3a185bd0aba5c2c5e98d4f0cf6215442d8fe9214641bc8f58c6b18021534623962909a22e7cbae919518ee0cc41ab8d530ad21634692975f075e18349044c019a9e16f42d7855d028e0f6c1f48a9509a200d4b148c4718025da46924c0187da0f8cbb392e3026204e46004bd3ae9629a42de85af0aba19340a390510a92152c5da8c572c52426463c8bd310a94146ba581470c9a4144688576986ce0d1453b483586b2558c378400783d215b40038834ac53017c01a83db0b5e07b4b149091026a0882bb3c06125c60e2c098813905164802972c1e325c9430e8618a9eaecb0dbc2b485c2aec7193467e5761809e007c0f28080aebf428c3a387450c3219b486d8ce6a317462c64f575d952a1b8453a575b828e19d2850c39d214121b602d886caeb333cc37983e307d234bc1ce8377150d55363a3874305be5532baac1312cd55d363a394b0a66f00fc99b574ba9823282b10d7271949549609c809ca98344f4929c6370e8e1d148bec6810c31364e62993671b19355e6ab917d1b2544f60a38a9aa16f0b245334bc387da0f6c5e14147828e)) (q (ReplayFast.packedGroup 6 0x376c3425139818e48f273acea11b7a076473a4c2faa3a00645aec0c103152616617894c9307260c4c24003991e000c85e4b57802244e24c2cb5716ba16344c2563b8a4e1352b15c3b5262915ce2b985a6ac53146c52c562181ee521aaf6c28106160bdaab1c3f52ac5562e5df8448aac70eb422455458bbe1d6a69dc3f91a75394606d8e50a9eb0c2415a544f885a513aa69c3b320fd3b967738f3f05a23922728cee51ca1530606582b4a9631744834544f87664caaa15d44f013d4116afd90449ef30a6c14a8f78a813001c662854919ad4f9e0038ed1052e344a9a3c3ed268d493e9278beca6e31484798535d884a38ea9add63b287d385627484e71c2917fe3b185fea6b3106c2254f299e1e5aac7945347800e0ada97fc09302854bd6ba88826841f0574058820ea583100c14c82129fe70c247f952af881a1152929cbed1fbe52a2925c3f92df149161fd96f8a41310cc3b2942aa3af10fc17c51a9800e4bd28cac43703664caa88cc6ef223145f63998562a19310248645169887e520a5fcc32308722fe28aecf011b7a128c782513d892e3712891c3fb28114006200900128293fe67fc9414a20f179cb315103812607fa870d0031ff5432619183b306cd430e1fd94d2a1770c8c1d9842d073542d62189430a1633c642a58e84a133210c4459414a0d314842f950518ba2505a824c6f10e81405e2189370a00b0efc86f4ff3885e42d2752c5c90bf9364e31497049b0f0a5c1664d858b52113a6b5c64929911ece2e984230f65355e9b58ee29a97172484e4d3b883e1122697c4eb1e25347620387ab111653745d24d11a02249f2665d3e724f9327601892c098bb192c9164c2f82c6057c4dd494d94ee26cc0b0894c984b01848dd4c09821e01ea600c049022e12d403f4bc380962f0a5e9c04f004243225e1c02103be02025c1c0a3021e34ea533d049086a1fda443c5e10bf921c615c8ad48dc71b8c75285711e451b8e2b7856d1d611b463688e770a923a02368c54d0a963c522fac55f27fe15822abc5571e4e127c78d45578962126478e45538c46348a1b0c63908da155c2a991dd0d42183c2fa868f0a5a17a43b4830f081630e21acc68b2bda1a820a3c02f08c9042e021800726b24db2003c10b193a001c97981470c86010caa24201a5e61bbc9a74147800e051c32193370b5e16f42b0935c828f001c9af800724964bcc19881470a8244f426384c5097208045cd8d2f1a6e34a430f804f06b234e43368ce32e565ca2100c007227a12e426284c707b64bcc1f4836702ea06042a0924b0c8e051c10086650cda32841b08bb517462ec45ca861f25ca1db45c4973117050d860f5895a8403001c89e84c50da1042e003924b021619ac28d8c088217042c1b082010ce6001c368d08525e5143e203900524f9042e1b0810b000e190c2d785bd1c8e299a22ec5fb0ed10d869af800686b31b0c8b688710dc508060858007227a1324650410b8216001c22e935e82170d64003924b0c861d1c2e083ef0b6e0f8c2d783e906c2042c5d18b9b2c5e1b443338b95073a2ee41bb974682170d64003924b021619bc64c410b86c230941ac800718ba0a34925810b1fe6357c6878ceb0cba01346bd8d6482170d8461283590216001c9258647028e2f0ca84820117c2343c6948ceb003a0e1c0268887059235a43328d64840319cc003924b0c8e190c0a387470b820fbc2db85af0da2199c5e9850f1802341c69a820119c5300633e885d0f1207ac03a4bc3800e3174146924b1ac2346467b8667009a35ec6c5436186b2042c00386430e8e17041f785b70b5e41a46b08bad1a625d24b1786d12e5e36021acc359000e41a40858ca486b311dc28d8747000e1d143218d110216001c925835906c22f0c68c8d172a1219745ea90bb1a392f0e0a3800724960d641b08c250216191c5e1865d0cca3604a84850f21792f0e5e180070c86051c3a3874522ea36148be905c86c311dc28d836117550d660a3835918022e5c5ca9175176130060858147009e2f0c9848c2500fe00746009509185e3462612c10b0242047468c950917a930065ea917517dd2f0e0858cf719f6542485d8bd086b319cc08580072496051c3328359009e2f0c67b8ce12a120484287935a9787001c027924b0cca042c6008c8d009e051c0908bc31f2d300633980070c86051c00f850f2a123cec6298887266e34c25e1c14721b9143e0038643028e0074b99933717a50d66003924b0cca4bcc0a38b951772016c4438b9b06b22ed49478d048217146c003924b0c8e190c0a385c10b6e2f0c6008c2502162eac30e8ccb1746143c33491031729332e5cb83ed07c658bc3338853972a2ec417993468217001c62e869707da0f6c60082bb0a36214c665800724964bcc02185c10b6e0fa42de85110d7a017409480a70216025483596691a1348bc0ad485390a6332e0038c4f897a4172612c0070a3630949254c018a36001c9258c01184b5d241b04c01800e146c82e85c10b6e300461294f509a53096600800725e6146c9af905d2496010c0a383db07d21174269961b210a1c4438792db2c56324462d8ca122d2321a604c6652aed3006003935f25e6190c3a385c107de16dc2d7845d0da242125e9cbe917a22fdcb578bd89787001c28d935f08ba41745e1924b0c862f4cba4865d10a52f4e03987470b82) (q (ReplayFast.packedGroup 6 0x15bc66d8d5318f61fa48478bf70c1a46aa2b2c49f174509563958c2504aa32c46198c5d1929117622e8c8c84ab309403083ed0b820f8c1f485bd006e4bacbb382552561117665a827d2d5e117422987310e56159431484b70d5a54940f881f31962316c89a8c328d5b193c3a38bb517721b0c24f84ab17462e7c27e8bb10d5a416442b94c92a522eb2356c64f0a7a2e1c0208d55175a1a247ea94c88c53193c33d885710aa217482c8fe90f1218a46588b8d229a54940f88c5a8c53013401088b525761ddc160810d20ed159665a827d0e562a6c2db85bd093e12ac25b85650d5a18a45d146ad80c2549409c81f125d62074b8b456599d6339c5ca8063006e3d2a13eccb5175609f422ec731179109f65eb8cb510de2ddc5d58be9190e01341d2800704fa4e0c42b885510ba41647f48789116a10843958cdb16f60084125877701020c7cb0687ef03c20e0213ecbab10de2ddc64395df08ba2eac4378c870c9e416413e918e88bb2ddc5f487430dee2a7213eccb50aca21bca04845d16ee2eac5eb8c870e862a7432780070cf6215442e8fe90f1222d4356827d1aea334c5bc802104961ddc60087e097d32f5c5d58b77196a50242b2886f08ba001c5f48cd319f6188c026922897d32f5c5d58b77196a001c632804d183e2fa43958cda98cb21bc6434c1f8c92001c02682651fd221546828be90e62335a5f4c62324512f5e5c68bab16ee32d4a04856510de11742e085b717ae14525f2c2d100a643125ebc00717ca2f5c646845318b6321c64180570632188c16090c497cb390c5ebc12f19192eaea048ca096ef5024b8e8d6f094a12ccbab8d451756018c01b91bb1839117622e8d171a2612c422e8d131a2e001c65e862319c2193c35587310e5619ec68f8d2110ae215482c8fe90a7a453461f8c650ace21743c488551fd2215c82c8d17000e32f43118ce116ee2e5c01088b518021ddc9c7824a8fc310143f0445d8b6e16bc3a1845308b92f2600386230c3e335a56bd3830cf6192c6814871896e5d02437c56510de5534646486f8aca3234abb87e590de1d82314d1e90fc915962b28871006e490c3144a1ba6c2193ca50463dad5e32a46509351179118a62b28871006e18f450d8629184a307250dc0370b6e0f8cb168bd7012d18a65f294090aca5abc17e881907da0f8c3a1862905820bcc17886ab01b6143466682971b02358467b86232e0d18a6a04856510e25abc31e8be5006e0bf440c8be92d8618a4355862314360a5c60f970319ed286e311874315ae286ca1f88a10f764cbcb818c8697d32fa45e68ad4999b2b5cac78a1a8c7b18f44384be590e217042db909f196a50242b2887117ca155a60ec5af0b7a49825f2c03705fa20642db85bd2456328440e8c1d17ca5b0c9248ca58e56160260ec4b119dd20762db85bd103a1f962c088988c5335bc6c08629052e33cc60e82c700a6046418387e50fc641643c7918d04912f9617e83ed07c614341798be517d316dc1f1812929452f965e68ab10592362c6ba84eb17dd21c62b29409000e21c45f28d4117d23b446668ccf17223324090804f299a006c93b4be997d2425c33e885710aa41648518777000200848f88ba2983319349634be99ade36045d58d5f024218a424e8bd297cb0bf440c87472cbe0bf40038ba1174e04845f28ccf1b024d5c6b04be5974e2f3401e8007052e3334664804f24ed2e9e0038b91052e2eb2438ccb5281215946a088710d3e32925d0d3e71ae121c6003887117ca3b445d3862300421ddc82c88570cee192c5d04be590e20bf440c8b8d096a2b52438c8711a82001c6668d6f1b022eac3148121004209243e187e7060e00f417e881907b611bc5f28c1d00d2029c61a80d697cb0b04163876119e521c66a088711ade36042758be890e335045f28bcd05fa001c2588870979b001c60c8bcd199d306614b829517d52f9623b82fd000e3b445d38be502364d848c287bf05823fa460c876119dd30660268c189a830bf440c87472cbd206600383ed07b60ad490f93468acb50246508d6d05fa001c3a396fb1da2350401785651aea192440c971f0d4e18e46118d789033001c7688d41005e0a343bb905910ae5c7c8f145659a8215945d388192ceb0a343074ba18e5635f240cc0071da200bc3a387770f8e1a8440c8639194e35e22b2c565000e0fb41ed8ba08acb18f41f685b707c616f4b5596750aca0bc444c881d23d21602b3ac03107d216f409480a72cea025a31ec0630c795bee2538c94ad5f001c64144a7894e2a6ab55c74306b1528e04b962d21f935b6a048d6d1a8a5c7c0038cc51a8e0a5c1f682fd07b60adc52d4d6d85fa502465a80072d56189cb7d86452d5e35b42738ed127ce00bca5156af8e8e1d14b5756fb8e6232d23cfc627005e0a5c3cf56ab9ae2360425387311b02001c3a387450c8a3634b5596af8c8e1862b55c007199e00bc61154098e6a32d25e6c299179942de52d9409052e42dc67b54098b7a16bc2ae8007197250241648b02a98b16bc2de8635298a11c2b4dc00719a60a5c6c5567d8c7e58baa95c1352a5559be0889184abbf215c9c150a187c60fa437990a09bff10741fc82130f5637fca0155b58a661572a9cd1a11fbe4a0a7ffc43505020c8c7ff8ffd041a038cada80192a72577ab31c489240d54761f283d706c5461614a9184a47b) (ReplayFast.packedGroup 6 0x12dc5cd439b896e2e521bac00707d20f6c36c836507c612dc5c88343093e286c5d191cd07362e241ba8a708fa30bdc12a83af1922001c5c68c87190607ac49290a10c46326465891cd0fa118a61d395c2875f0bdc12a8cb5075e1f8454d803707c618a41ed85b70b5e1d0c2de87f3102a15fc031809910be115484e8768902b450cb8c47f38ce61fcc39e47e184aa32d417b83af0c52001c3a383ed07b620543918a5b2e2e5c7c3ed82b50d461f8452f4a5b8e862a741f183e907362a042db85bd0b025c9454b481584aa0f8c1f48cb505ee0ebc314839b000e0f6c2d785bd06ca157440a8a812eba34dc67f837518f1205612a82f7075e32d41ed83e30e865c5cb8f8063102a00cc04c885f88aa14a43b44815800e0fa41ed83650fca29ea314c00707b616bc1f485bd0ace0d8c40a855f0c521f9453a8a772e2e47345bb46298ace16f42d788150abe001c1f483db06c60fb42e087450b6e1bc431c82b70c5200c43f0904b14aa297452d89af08c6059c623462987b616bc02f85b707c61d0c04c84550ed214a42fd43af85ee095465a862910be159c39183af1a0630ec325922d19ce00dc60e43af9922217c2b396af1866193c311909b03d20d0491687c520b241bc42b83af27060ddc25887231afa354c5e594c91e75217e6438c9118b60dd402b8d15192a1fce01b8fed183918a617b8255000e2f243148cc11972193c3f987e50ace317c42f91f68fe7001c6608cb916f2317c0f183750fe52de60038cd707d20f6c1b286730b8216dc2d785bd0ace158461b854d1646127c39e91cd24ad18a612a82f70ce618a42b387e50e7a473417b82550c52001c1f483db06ca2c9cb8b8815806e45140f68c1c8c53095417b8b79192218a45e487d1990e0bb462d462980c616dc1f186290a3604e427e821109561f446718d351a4a319cb86864f00ae532442b885520b23fa487f826317b20b0416890fd18191f466438c5b0c9e078c1ba91af0fa23fa48378855075e20541a18bcb29923632314c06307d2001c1ed83650e8e1d0cb8f80370c52199c3608853172e5c7c9218ad716f52e5e185809890a712c44294629ae3e00dc33985c10e7a450c3148ede96f712c46b84b7984aa0bdcb8c8c991922321c4288c5a9573127c43742f784aa32d4650872f05ee2076b57881d192121be6b383431a510bde650886f18aa0fa46508cb505ee21bc39482550e5e2ae400383db06ca16bc2de855d16522dde1f483e3073a001c1ed836516ee152469b8cff29aa36425bbc3e907c60e746928ce729aa354a55cc00707d20f6c1b283ed0b8216dc1f185af0b7a198ca3b94ef2a221a1415e839f0c6a159c2ae87e520962b5c6a38beb157215246c64ab9957202f44f04ad78d3e2aea437cca1196a095400383db0b5e0fa42de886f17362e44b7b872f06ca2ed41a18a1b0cc61a1431a855d173e15245944a1b97722e6c1f183e9172a0e74a6a486f994232d412a8007190621bc5cc8a9b09423262437c72f000e0fa41ed836510de32ac3f7c34314f50bde65082f70fdd214e69683431af1205669283431a9d1fbe65a825510a61cbc00383ed07b616bc2de8a1b0c6a18c42ae82b7102a347c3f78b971a1615242568b22902b16f42d7855d000e20544378ad719ae3314256975c90df16f42d7855d1a6e21bcbae4ad795ae0a5c6a38d8d095a407a56bca5b14aa0d0c2568d4e902b001c5cd8b91174e20545da4a1b8e8a1d1c39783390c32198ca62883b10a61cbc3a397230d420fb41f182f3000e0f6c15b8b270fde296c85b969a90df34942568b9a90a7001c1ed83e910a50bde6508255196a001c1ed83e905ee214e397836485ef32d412a8ca118aa0f8c1ed84550e5e214c3a187690b7a16bc2ae8c8d192a32ac1f183db08aa15245918493193216bc2db85fb000e0fb41ed83e309fe13f419c82f7226618c415b88dc90a70cc439787e5006616bc2de872910a607b40a7819118aa1572429c72f07c60fa41cf86f7000e214c40e8c8290a716f42db858107d20f8c1cf8c6719c6422c69c481d868632aa3f7c0071a0e32f41a18d1e8fcb001c3f28cc119ae0d1461b47e5a1660d0c1a38c428fc3001c5e68cbd17aa0a6c68c46f78cc653ba356c00719b60d0462c463da4ca1f92314c12f274d1596a2681f884ab2eac12a845d896e2a6a13ec04d2575095612a845d04fa502465a856509fa1ab431487db09fa18f2356c2fd07da0f8c429462989fa001c398872b179218a43ed86ad17ee340c50d8cda8d5b2f24003864b0cee215c37b90590d5a32e237bc64b00c62f2427e885710aa41647f491e7229a1f845e686f70fde4d841248bef0002455a3f7c00719a6335c3448c288fc3001c5e587e1263a13fc60247e189562f7237bc00718e6333c0f893612a562faa314c2fd07da0f8c1798bb118a229b22b2c45d04aa0bf413e8cb50c521bdc3988bc90aca5c5cb888007006e127c6648ceb0cee215c42a90591fd24d848f38be1182a04d487c46f790325c5a314c45d04aa09f465a87310e562f2456b8855214618a4b898d028c5316f42db857d0c5216f42db857d000e2b5c42b885520b23fa48ff8cc919d64d848f3914d17c230546378135006201740f880968d5b4d845e84629a3fe2e8a12ac45d196a09f412a872b05fa2f145c684b70b6e16f42be8a971932013c0038a690ada)))) (q (q (ReplayFast.packedGroup 6 0x5822602c341213607a483d4bf7821e37325f9c1e31b590a6614d82991d952fbe1d3940097d736646cd8d951b46046c7014be980ca01b4910479d824a1e742f940d1802600340684be1a42208ba5eed11920ba52aa5ecc323076a0d9a5ebc0b72d992f569e186f097a3106c17f9642971b1074181933127191d6e3b185df0e161d6ca1286010b562e325e6c41d07f2226c45088a30f561eec4078213265e04442254bc98596392a5e2c0f924a92f0621d80f704712ee620e8bb58d3e2e6a5d8c5212df12de621d8b7897571724a12422b832e08aa5d4d4e50a26065c35594048bff177c2ff4ba7a83a210a5d1c60f0d3e3cf25cfc40d0b9241f45cf844e97433f8ca9a8c348e3314ec0df85808e2b1c6438a8618973f5ad44388c7097370feca03844a972f1204b604b9585020314080943c97230f0c0fc4b8d89fa15f25c4c3f921c234ea5c3c7ab1116572a5bfcfdd1f8d2dee299912e8eb717943ad4b798bc248947f2821096ef14943004b5d8d722ea255cc38b240121d699986c30f7e21d437f4a9d8bd241b254ac09101160062540d23f225d296e014846494371884026938526a521c605380391fc921be7f1885f87a60882429c613076e0c8c30a860d220120663868c0a902b0a0480983d3056d1e960248c1a8e4b1a2c39246cd8d9a422437843218092007460441a99e5e392408b8dca8297052c1b883210f4a06a2005cc1300162e923f9c3e907b6001c1b186f08fcb176c91847e1a3be20aa096c12d21f11f46327804d0c4600843e882650fc202041d492d727051f8631191048fa3193c3dec62324151e7e15797388d5b01349c8827c8cdb04c49d3464b806e12f4238463d822e42f21f6c3b720fd0e6e01f92f6846b01ac11a839720790d860909744845308a49bd42f785ee37042498dbe85ef12b42508f0c84ab00dc2374247a5660e7c137414784aa051c1b082f72c5e18fc00383e907b60d941238a752c5e18fc40e43758042012c04042f7828e091c1b082f70ce6095400387470b821d142db85af0b7a0dd492b864d07360fb4198863d0cda18648a8861b0fca446c0208855214647ac63b847f18be2e44023805521ee0e640a781ed180a03f481e463d8b7a170400385b70b5e495c1cd8cc10e8a1cf431f8fed0de230dc2a081e9252e167a1f6c36106ea16f42e080070b6e16bc92b839b04aa0bdc0a382470ce60f6c1f483ed0de615f459296d90e790fb61b083750b7a170400385b70b5e495c1cd82f7048e1d1c3a28cdb0cda186430d92328737001c2b4856d0ade336cba18c5e86eb09540a38247000e0f6c1f483751fda0d8c53a82f70c4609541b082470e8a1d1c0a383750c7e18647f6866d07365aa4694834118950e6e3568d3886eb0bdc12a8361028e19cc3a3874506ea18ec30c866d0e790dd612a82f70c460d84123867306ea34c46b08d8d0c9a446c1a1885710aa4164851873d049647ac0008c7308fe15a4ba14375800e0fa41ed825506ca0bdc3118361028e091c1ba886f0fca193488d804110ae215442e905921461e2487f91eb19220d0c6a68bf318f22ed4035814f03da00645ae809686eb001c1f483db04aa0d941238a74828f091c1b082f704aa32d41cd96af0c46051c6928d3d0c9a446c42b885510ba41648518789213647ac6a68c4718d6159c5cf41479922188c80f83750c7a29a46b383ed005e188c3a2902920b2051c166824b0a820cc437886390d3e358231ec6230e8a2e8c5da8d2722360cc442b902920b2051c16685410de218e434f8bac86eb0dd464c43ed90ae538c3918d6886eb4c1480f86230e8a1934693911b0662215c42a90292146051c8f585410c7a315c39183ed0de251dc31c83748c7b0ebc62d43ed8e8a315c5e086f109da18e462943af829e07b4019877a87370d8444c866f048e0bdc33982550e8e16dc1f187430b7a409c3b08a9d292a1c4c507873d188a5624372888914ea505454a437598a630fc62c864b0f3d091e1b082f704aa001c1f683db07c60fa41ba86d906ca1f44123971f2e2e13fc25b84ab173e331440a8c1107360d0c68587bd05962baa123c25505ee0d841ba86d9000e0fa41ed83650c3e12dc24f84b1075e332455c8ba31ab62f2c6b0863d1aca1924a64885720b243fc1238be1052e51dc687463d800e3324aa68d0f10325af21d7c4b1096e0dd436c800707d20f6c1b2962f0c761fcc1d788710c7a1f821d7c4fd075e2ec23f9d62f0c7612dc3f98bad075e2dea3f9c649096212dc3e883750db2001c1f483db06ca187c3f98b910686532442b9059048e0a3456b47f3ac5e18ec1ba86d9000e0fa41ed836507360ebc3f0c81917423b444298aba8fa35c843f084b107362f14696437586ea5c8469b84ab2c5e18fc6924375896e0dd424f84b109561fcc3e8885f143658bcb879716943718fc31c8d4690bf35e4b8a8d4e8fe712ac258849f0fe658bc40a863f1b1e35e240ad73d2e3d1fce3a387452e2e359c6b2863f21a51f4624f80070c921f44b8b8d6719923fb462594c920be426a3e8c4b1096e0dd4b1783af1af218fcb8f43af978a0e6e44c863d204e549409c81bb1a650dd65da849f09562e8cb3e8b9e86c30bdc12a8cb5000e0fb41f783db07d20ebc3e8887107361f841ba84b717222ed42558b9f0c7e3fb41b091ab06c62e1c5d68b7f057a0d0414d8a548fc3) (ReplayFast.packedGroup 6 0x79c356c4a122e50b8e32d80d31df609246e5811d093a4e1a131c14925a504760698efb04863cd41248dcb004212cc026811d0f025cb40408d0f1c2d04760698efb04863cd41248dcb023a12ec79184b3251904761218f3501a63bec1248dcb096618d4472811d2356385a124c05d025e4b42121c0d31df6090c70b803d025609246e5805d04c6123c04c426380ba034c77d812b007a193c311867910aa4a346908f228493090c70b80d31df604ac0538cc31e7600f401084b51ac6215c82c93410eed090e06d80d3195a090c6e5804d096a04748c986ac8487188c0698efb025e00dc1248f2300b634ac79f82e3108e3c8c24d80d31df6090c78492991e8d090e327885125c2090a124c03701a63bec097805d1a41090e74181ed1d61034e1218f230492372c0698f170e063cd41318e490a1a3cfc16487bf021a04a48c28e168f7f034c78b82491b96090c7918575806e3492131c2491b96090c79180d31e2e1c0c79a82631e5e12f416391e72cde04643e78e170fce487c18382971e75098e1248dcb04863c8c0698f170e063cd4327862304c65d4c72440d381a615d479740d381a639241218f230f7a034c72482491b96090c7918655094a13a470b80310252349a3dec50d1e7d15d60698e4904c7090c27f8f2281a7090c79182491b96018c1318e170062034c0868119259e3cba069c2c701a63cbc68d8f350aea1ef485f82cc8f7b0a3414b88348aeb090c79182491b96130c031866100a6036c79f959309b235ec14682972a0a3cea069c2491b96098c70b803100a6090c79184fd026a3cfc32a91570f9a4164166828d01a60284620426380a6090c79193a90f7e3fa4274915704c509261218f230042092478b87bd09523cbc27f85751c911ef63de8f3504923c5c010804d04863c8c2ba8e4909fe3cbc0908d1f269a3cfc273828d106b46fc79d4575822a15d23dec2491e2e18bc010804d04863c8c257887b106a098e65f8f3e849301341218f2304923cd4327826322ae479c79f850d1c91098e01087cd1fd2416469a93611b26123c70b921f1e750926010804d04863c8c25d82490f7a392416387a50f061e0482c8fe91b26098c79d8605243e4c7470b47bd84863c8c27f850d1e5e347c79f4249896609247974575858e090c7918d291b260b3479d828d0f7a3cd48df85751e7e3cbc2548d188f7b193c25787bd116915d612185751e4534a602687bf0f8e3fa43c491570f4a3cfc2548cbf89fa3cba124c2431e4613fc724933f1c2e092414cc4fd1e7d092632a93168487090c12484a11b950926121824909263c5a124cc551a6d090e69b82fd048609246e58d331e5e132c65f8f1717964cfc79d82b905322b5265fcd370492372c6998f2f099632fc23b8d291a62390c7844249804234f479782491c2e046c8c14d3d804234e609091828493008469b933f1e2e18bc94687bf1b260924b3a8f3a9a6f3cd424f8d769a6b188c92e4d339a6635dc79a4d33a3a2392402e8d331c2e00c494681290f7e4d0c9688f169a6745d479f84e91e2e132498080271b26350c79d4cbf8cb604d40988e171c920a540138cbf2e121f3478b905918aa1ddc79a4d319a5a4c147414d2d8cb6016c1d787cd103e0994bb28f8e9a53160c3718a969a4f4b2c96a8f349a4b018c690c4bd0131347e0908d1984fa433ca5a4d178c92048425a950b26963c8c02591e91d6134560978d138c9a533c91688551d06428c42d91eb1d61343e0f381e11d0621c47584d0b9bb6571a279c69f09e5217e11d82390b52217a683c4ad23a5341638995ce9a070fe440288071fba1eac7e381dd1ff533fe7bc8e1a86ff0fd41bf4cd3876e334a641c5b519051fce3a287f299f7001c9b6439b800e0e6a67bc409216933ce02691e08f73174c3dc4cef800e4cf21c1c007070533ae00392f68bf3171c2fc4ce78b8e305260dc3bd1835216e019885a8e33179c38c44578816115a671c42d29a533862e395b497f30edc5fc454f8936153a126c347049908ce2ec823299b7001c98748198ec6206266bc6372bb10dfe1d3837e99a710d4ac4435182fa0d42667d0672501333620896a699970f9ca8d41098876042214fc405053d33261db94ac86a7001c1a94cc598ea5a22660c63129ed1b5e1e1961a86570cac36b4cbd8a662e5a17cc4330eca0be2532c41d14c932e619481ad221d32ae1e98bde995314843d94ca1816e332a64cc43d07e1325620994c099234cbc165943e991b12342894c87883a582c8a3411387f210742e9924b0896044c9444c838b76140c2be4c7b883e5aea63cc3ff17012a062408a8098ef42740da948509fe160a638c2d11e5531be1de95d298971b646254c6b81f2319e294916298cb1c4c8974c5f874e0fec8cc8748879b54f47a342998532382c14b8e0c869330341e6834898b70c7c1a44c59aada112262bc3f92ac25562629d32f2b2e50fa628c5d308925b34402880d01623f7441682310be6036c28d813e8bf3176c2fc4c4b82ba5ba2623c8970ff20b143aa4c438ba64e323d7c7af277930fe2929108987714ac8844c1d9db23c2c1a08c1c986f418c8d64c338c0644ca614c5c70a6653ec7f04c1f863e5082606cc0d282930761a19374983706ec4194c158bba14942fc4c118fb24712441c57d0afe1bcc0cb8882981b22544079562981712f42be4c098bca)) (q (ReplayFast.packedGroup 6 0x7c8fe8ee6803f02fc79a807f1b96188c0018efb02163c8c0968f0904923a0c0f384b7003e47a475881f712a61d8402584b905ba06a49a542498c9e19247738f3f00de452a096c10b1e4602fc79a807f1b9612dc0018efb1d0604b476b87d125c23014773864906de3cfc16f902a825b02fc79a807f1b96042c79184b71d0632bc67d8ee72612337a085ce8300fe372c05f8f35096e013c0858f0921ba5d82085c0bf1e6a3a0c03f8dcb03ce007c0858ed70086117c7a1861f1109042e0f3892480ff01fc76b812d1e4602fc79a864d0216188c74192e11e12456c05f8f350c9a00dc0018efb23d63ac491592e3098e04bc797854f1c9104b603f8ed71d0602fc79a80031df600dc08584bd025a3c241a08a750e7a1bb4325412d80c602640998e17025e3924051809b0c4600ac9158eb1029201441de876f204e215c9c18ee6821700dc0018efb017e3cd4247849f09623c8c79780631e9501fe0018efb29a23cec321914f1c2e13ac124400382163b5c9af80bf1e6a000c14a84c71e5e01fc791849f0c9a042c76b8643008604b472382591e860a3430f867510aa428c66a8eb125c6043442c82c115720a5e86d8ee6852b042c31e412da10a096a03fc0030216313c76b40038006392405f8f351d06372c00f8295025a3c8c25b84ff1b963b9c0268f351e5e048403f87811fd231a43de412d9b960a5477380bf1e6a3a0c00f84a3025a34e4797412d817e3cd4251812d1d06007c05f94cb1e6904b605f8f35000639240858ed71d06007c14a8ee7025a3cfc321861d23b23cea096c64f009a010c164887b070e187470b8f3b056204b214ac0031c9220d405f8f3502163b5c14a878910ba4174247867c852b02fc79a810b1dae3a0c14a8f2f17c64174791848f009e47ba14ac01f096a0484a858ce901063c8c75881e523d23c22085c0031c9202fc79a8e830056034c3118ee70216372c23e8f3b0c760a5442b905926c21ddc84d8e17051a3c2401e812d202a3cbc68b8f3e852b372c79a8297052a3c8a14bcdcb1e6a0c84286829688fb372c0698ee71e6a00ac6c9905910ae0a547918321258e192441a4321896a13fc797429589463062085cf350216416442b8321052a11f479142959e763cd428682948643188c31d8bcb1e5e348c3258f2282174d843bb92c91c2d000e05f8f3500063b5c311810b0642372c25e84c71e463cbc2a791591a450c86085848f00063b5c05f8f351d0600ac3d283210f061e2479d905910ba18ec3bb828d202a0a5e79f8649258d042e0018ed701a63b9c05f8f351d0600ac08582c105963cfc14b8f3b21960c846e5447d8c46193433b4321817e3cd40018ed71d0600ac6c987c70f1212dc3d2429780063b5c0698ee7017e3cd4741802b02160b2c79f8669058218ec9d68470821759bc70b921f02163cec7918d93052e1f0c82c87e710ae0c1c08c8f2f09fa0a566b58f3e82171934311921f1e7652846c94003817e3cd4741864300060004012801f1c2e372c0858ee723ce1f4c4128c4f1e46153c79784c72355042e3218043195e0184085950923523c8c79d86691e7e31b482e886b091e5cfa001c643008602fc79a8caf0006372c14a8061021646a4791866900aa3cfc82e848f23e246dc4108e1710ca54246368f3a852b000c6e580bf1e6a3b9c8f387d3104a313c791854f04933cbc263905c8007190c02180bf1e6a3a0c08a811d03ca07647848eb100063b9c8f387d30f1251547cb4003871647a4035826f04ea3c8c16086470946000a08ed05d091e047479184b906c23cba08ed05d091e4e7c3c090a3009247c205fce83023a39241248efb08fa3c8c05f8ee701a609163368ed6817f1c0c6e581150092142c336803d1dae385c14a80a3240a028c00f87910f261e3482c8785017e09140af832088fb092477d8e8308fa3cbc99f84c51c2e315482e8dcb108e3b5a31ed05d1dad11f608e8e4900aa092477d86351d06046431e883b08ee32bc24784c91b96007c8c181e71dce01f43c1878120b2428c23e847b0c0a1b8c035917919de3c2498c8ed68c7b047428d92a6893b127431e4249849231546e54249823a3a0c00f81e70492392431a86ad267e131441d8b991c2e3cfc79184a126451ab672480731e5e06a425986ad17323c8a356c04900fa1e0485190db26423b9c8b58f3e84933a0c0f3801f023a3924024807304923ac4036806b1e463b9c25086ad03524622356c635267e131441d8e1726463cfa124ce8303ce007c08e8073032e07dc039824900e2198425d895319b212cc79742499c920124039866300de336479186e3035212848e0411d9d060474032805d00d2019c7588dcb1e463b9c00f8b84823b047476b866d04923c8a336c0430a15092608e8ed70492372c6578cef1dce3a0c0f3801f0d5909266578cef1dce010c38184c9049219b47918efb1e5e12643818f23099218d48ba883b1e7d0476741811d1dce468c77d87bf1e5e4cfc27f84c51c2e3c8c4238dcb006e19b2423c2950056046c0f3804f1ae601ec7a1878320b233743998f088f7f3a0c08e8ee70f7e468c77d884711ca4b746e548e5824212cc47248479d06468c77d802b091e132425d8dcb1e460484a858835a27e3cfa3dfc0fb2b4904760698efb0f7e3c8c25d84ff1e5e04740958e1709d644dc79d47bf81a63bec1248dcb0056) (q (ReplayFast.packedGroup 6 0x1fa072c01d0ad2132c92c85670dc502b60018f170e66329c7a140838e663d0a00ec01d004f1cd47a3401d81063924013801d1b963c2433180a10ec24c2c1388f231d62077c0018f17092e2a5c63789528143198c78480031e2e32bc0508f2300de0e6c76b84ad00063c5c3428633203e3d0a050c66324a23cec0018f170046125c0508efb05be0ec479f86851dae4674319881f2dde3d0a050c0031e2e125c01187a50f061e0482c90a31b0e467476b938b1e7d020e013801d1b96198c0018f17195e019c8d1913f2b4a0e6c77d8f3f1dae020c79784ff24a23c8c79d8497009e194c6c390a508fd020e0018f17095204845c740279e1232bc24780271e4601bc1cd8ed700063c5c80f80779e86011e3978f46804f00746e5804f091e3c240018f1708f6207c41390290f16329c6a68f4326ce3b5a00ec06100661fdc160801d0ace053c42d848f0986006408680ed1e4602847248055236a11ea00ec0610fee0b0433194ef086a00cc78480031e2e3ac498a839f03c60ca400c80a1003a123c26584c31e5e3c8c02c80271c92029c021c4e91c2d009e23d882110461e4c82680e50a42168200ec03300c2198ca77832900320f940018f1724da026c00e8f2324b2573c9bf940c803b11dc2498583152d000e00e8dcb0006315479a401f891e4e0a001c0431dae007c791801d1b96009c2638f2f0006209442e85528007010c76b801d1b96009c2638f2f091e007c791864d000647ac2a78eb11c92216c09781291df62f6c70b40438006010c9b38f428087009c247801f1e4619340218eb123d62094a6f40438c8600746e58027091e007c791864d000601046578cb1029e017c0f6906b0142010c773809504b2096c9b4810d21ca0d3c1f88397046a480472482c1191d010e00e8dcb004e000c0a781ed00863d0c30f805f091e007c3e58f228087156c829401f803a372c38184bd004e3cd200ec01f1e6a010c76b801d0cda3c8a00ec003003e3cd40218ed726723c246578041008e3ac41c18ee7029e07ac65884a100ee392403288711fca385c056801d00ea4eac3c085691fd245ec1b781d5046e15649af407780863b5c00f8f35195e000c02080471d620e0c773865b09424ce478481eb0eda3cfc32e80771df63e4c66c8e171e5e007424e4077a9e604549ca87d2808f000c00f8f3500863b5c99c8f0903d601cc0cb81fd008e160c3718956808f007c79a824500870084001801f1e6a18d4020850b08e23c8c2628f2f00863b9c32d849d05c63922021c003003e3cd4020850b1e461dac7a180431e1218d4238848f22f23ac437181e1009e46f41ba40438c5a00846a6834326e5007e0018027091e007c77380431e4619343b58f43008e3b5c492883f03d6078442a8f091d62428c035838b29fe41d2023c003004e007c77380431e4619342478643008e4cdc9af806b1e1215049728eb0803f04740268027091e01cc001801f1dae09f403b84b91e461dac9098f4280ef3cbc12181a8803f01dc00f800280ef009c24780031e1201dc3e88efb1dae04740858e1705523134a348f430c3e0bb47588871010604dc9af8c7501a9020e2478073035207ac041411d8c9e009c247812d0005042e00e848f1aa101de013848f1e12000c03b8e17023a3b9c32787d119e63b5c3c493670215047600e8027091e010c791804f0fd23b5c023806700d6392475881df023901de013848f0006066403b804380de010a0cccf091dce1f4476b93671e86187c17697031d6221c472440779e463c2403b8f3f227e0662023c0471df6010c791864d004e123c0018643266e3c241248e17003a046c85e42499e461934013848f04923ac4972854126bd092600188710333392408a8f230c9a009c247800303d6020c096c7890ed6042e42e92851e8501de3268027091e000c0f5807710aa2174851878923d6467403a8eb100fe3922023c04722963cfa023c0431e461934013848f0006010465780471e120d4c76b810b1c2e04b475881e123d642e41ba412d800601040a78c97071609bc16080fd17063922085c027091e000c3b58f43107e249442a8d0f214602fe8ce8e48808f000c0f589251dae190c8a7908d1c2e3cec00e97348087009c2478caf09723cbc0218f3f0c92011c77d8cfb1dae0084963885d0f12300472482dd0ec101fe4388e16808f009c25c8f2f008619bc24782fd06c2000c02081eb03c23c24758814f192e0e2c00c911104ee03f4a454043804e12e4797866f091e000c8a58efb06c207ac0f08f091d62325c1c5850922224afc7f14027804e0e9433980031fda1cf2013c0031e12009c00f8ed6804f3c240238ee7004e372c03f80030082010c75891e9192e423c035838b0c1a41d423985e70aaa5c6a03fc1d7124a0ef48138f22808f009c6e5802100063fb47a1861f009a011c0eb84b722924e0a023c0d31df6009c6e5804d0042000c7f68f430c3e19cc25b93832452215c1b7873720b2114c94d824a808712dc0f08952804f000c0208c25245646ec0f98ee71d62011c02e8063013a034c7248f231df654940998f2f1c2e126c2a780a3004e254c40f819922e1007e32193368007000c77d80bf1e6a3a0c657807f1b9612dc0858f23025a3c24124801f1dae010c22f8cfb1e863b9c30f91fc803f02fc79a80031df6042c791824900fe372c25b8e830c46) (ReplayFast.packedGroup 6 0x3d0c7418eb103da0ebc0a790531dad00a654d801d1e6a000c78b8029005e385c76b95091e76139c79784c1026a010a023c0031e2e01dc79d804700f7139c79740479536007479a8003008e3c5a03bd4d11dae01dc79f92651dce007479a864f00063c5c01791db18463d0a03bc0031e2e534476b802f003a3cd431086490cf2215c42a902920b2428c43082cd051a01dc79784e91c2e00c409992cb2b5639248ce8be51e463b9c33794ef25b609cc21a8c23198e0b047a18e830d5e18e40f983af0d0e1864367839e80ef2a6c00e8f3500063c5c2608f231a2a02fa023c1390982010e6898f22805b29a479140278cf63c8c00e8f350c920a62011c32928a100760018f17003a3b9c0118dcb008e3b5c0698efb004e3a0c01681f300ee0274a92813300863cba03bc01d1dce011c76b80d31df6008c6e580271d0600b40f980031e2e132c79784e71e7613a470b8133224900b60138e83008e3b5c01680231b96007477380031e2e3c2403b84c31e4621446968eb080ef00747738f09004e3a0c01680231b96159c9318eb0804f011c76b802d00063c5c01393051e11011e0118dcb00963c8c9d1802d003a3b9c0018f17008e3a0c99c936700ee3d0c2b485830c5615247c7805f029e216c40f9411205201fa023c047005a000c78b807b1e123d0c31593a50ad201f203dc0231b96012c791802d003a3b9c0018f171c8e01ea03fca5b1c2d01f60118dcb003a3b9c0258f23005a000c78b80771d06011c03dd18b1e8501de784801d1dce008c6e5804b1e46196c9d18cd7081e00b40018f1719624d9c7a1854925ca3ac42e18c8b246a45da025c6370cc2130c342402d8046372c0018f1709263c8c2528f2f0fb6385c24786610141008e072801d1dce000c78b8023005a012c3e987891aa1012e00e8ee700063c5c011804b00f6206a033c0031e2e331c27384e91d063cec12e8e1680970074773804d00063c5c03380771c92012c76b8ca71e864d9c74182290c0a189c41c8f3b1df60aac8df406780ce3c8c0258ed7003a3b9c0018f1709fe14347978f3f296a045c77d4067803a3b9c0018f170046019c413807b8f163542033c01d052d012e00e8ee7009a000c78b80230c5e00b441e8e8300961e0c3c0902920b2428c166824b26660a34199833f00ce3cbc03d84ff21b63c8a03dcf430c660a340018f170e02428c7f4801d1dce18bc6568e4900ee405479d82910d3613f4791865b196e3e3c42682cf0a5e200436440779dce3cfc772932880cf000c78b801d1dce034c77d802309d2139c70b8f3b007246fc3cf8f3f264e3922025c01d1dce000c78b802d00463542016c003095a3c5a00ec0031e2e0074741807f1b96019c76b802d1df6468c724804900963c24256883c8097019c76b808100fe372c00e8e8322f202b43998eb1102e3d0c0a487a102d100b60338ed7005a012c03f8dcb00063c5c00e8e83022a392427f8f23092e013c41e86cb01063c22033c02d00fe372c65780771df6046c08a8e171c9200ec0338cea80ef00b403f8dcb23463e4c724810f1c2d00b6025808100fe372c0018f17003a3a0c016866300ee468c724804900f61e0c3c3902920b241340568f09117e3b5c1d8848f097e3c8c2a590d926423ac4a7c8f3e80ef020403f8dcb00063c5c00e8e83005a3bec03b8e4900fa206c3c5939e80fb01dc040807f1b960074741866300063c5c03e8f3b24a202b42478f0903fe2e4c4548ed72a1204ea03ec07f1b96007474180031e2e189c9bd40778096020403f8dcb00063c5c00e8e83005a13fc7918497009e01f43c19029193e01da025c08100fe372c0018f17003a3a0c6578f2f0952042c0258f0917263b5c08e819900ce33ac01d814502590666797807f0216012c08e801d0102050c096c1ff1151047600e8e8300063c5c03f8dcb1e5e12a4085804b1e122e4c76b81179f26010a085cf2f1b9604840d491a31df5012e03f8dcb22f23ac402580031e2e12a4040801d1d0600b403e87832052327c041408180fe372c00e8e8303ca076478491791d6101fe03f8e1700063c5c33180811e5e132c050d25109da3cea040c00309d23c5a03fc0031e2e32bc66d8ed70c5e01843fb866329de10d41b7801d1d0600c4050807f234644fc1728129176e4b5493680951e46123c0d68eb100b20202050c4cb294d01fe724803100c2198ca77801d1e5e01fc0508f230986026c1de81f881433ac402880031e2e32bc66d8ed70c5e198ca77836f003a3a0c23b849101031b8c409407f8062000c78b8caf19b63b5c33194ef00c2007474191791e124e84791849100064c1478b401d8cc6000c6578cb1003a15a403f80811b960184a77803324b21fdc21a86e3029e07b442d8c8b072200645a68fe3050e16cc2d485b507e202bc10b8c2f06be4242040c07f1e5e000c78b80811dae139c2748f3b2a12385a040c0811d6201fc79780a101cb009c78440a180063c5c2548023014201da040c07f1e5e198c0018f17029e45e4035930b1e120b040f580811c9221c4021408180063c5c25480230092045c27480811c2e1e0401c878f238e006203fc01d00063c5c0728dcb00fe12fc79186e3009e45e47848d0700ed02863e08bc280ff03946e580031e2e00742b488991e46125c33192511e7632bc371917900d64c2c784839b014207ac76b8e491a92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182e3bc860a86f71eac7ec428f881e082419181b3086e521c9e49669051d09fe1bd827f0ff91f068c094708f7f0f143b2954e854f0a8c15383f08f7b05e40fc47a582ee0334b7f476d8bb210741fd8b9b2ae2112c34e8699100a225c3b694168f4302dc3c4479f8d121944361869d109d1d163a290868f27107c20e8a4e8f231b0c28b43758b920dd20dec2830379020e0418f2885cb0b94941474d8dc21d3214fc30104f60a7a3c6c1612dcd1e267e68ba48f0f07847594785a6ca1dc48fa4783875a29e23c0c41b16251dde26d9548889b210c42582e708991dce21496368edf0eac93a476da87e1c063618651109d01f61fd807c823f310c089cfdd0e0104466ff81130222047cb2c407f87f60c0c03f475f8a421d765d385f28e0710cc3b2943085cb0b943da4675876619d2380c841296102ae3b280aa8dfb5114137806b24f11b3ea2796c719c51b3644b94b88d971d949f140d3aa663fdca1c81790b56031491780d307ba056caad46c9a9b641ca356c3c327311a9e3b1902c8d470bfc827437b885608147ee889706f61fe233ac4090646308433a469b9142036c3dd932e8d174bcc2b146878f522224960927c8cf7176421583f50896201444b87550ea61944ab88b9b0dba1b7c431467986120f0486f467788565b3460396a28ceb1ed444d8c272b521bcc0cb944e871f44e41c7466f8f5221044448ba529ba17ca336c63516b919a637790c88c9f17a454e875f1a161d72195c32b0c31193638787050c311926299961087c70fe40d285d717c10b2620d82c885271754a2d4185842e06141f18871186a01a414946438a3a17ca31ed68f0be518dea3c8ede8c5f122cb60462b843e0f4ca41462184b200b4a3996c08c3f078cb404397872e15f230ed0af0aa1181631f84752cce1bc22d9ccab043d16163708c5e8acf029c0fb945d006200622adca9503fd15560bc9311287244e40dc808703ed0b8e3a987550de61aac17143db863e220a10ec5e718ea14cc2e582070aaa3f84227855f043a1bac1e983db08d21b3410880a9291d15562f3853302e606141f18d5d291e0064243829287c7179c29985cb040e08ec7f1886f291e0f8c8f2455388264f922a7c8670dfd150e38e94bb0a06161a285d5332225111e81982ff088d13b629d81bf02e249c226ec413043512e60d681b7227112a642f80eb81e203aa24ec431294908e621d80fd047111fe078948088fb40dc8d94473881a10c45d0446580c65adc2c2445f80c64922055ccf701550ebe1db932a87371d9c7524397a2421434b39439191161eac6098c4b246d0e2e2b88c26870f051c2e2438388e233821bac4131fa2031422780cd16f10d86237846d001a5ada1afc16b2ab50d4e240912f0e52134a1a7c52b24190cfe19194e886670c8c1da8cf8864316acb6042ed8b562e5a172c7ab2a8d09e614a80db046233943dd86f3114209e429282e389020b7e8d8952c859f17242fd42cd8e1644ba164c30329390a66049813c852f024c0fd429589022ea2149c5e727d10a4620490d6851f0c8c1db958320c24caa13ec41f04f60fdc60842719fba225c6484263a96209768128c78805b019c2e58207090200b212cc0670bc6172c10385330afa44bc016c48b028e43ec26c84db0059092e0349080814338ac67f408381060282124c16b2271091602d849322da459438042438ba2174c5254237a68a084a11ac303201508a66ac8b50844f0a1c05741e58032062c0c880c52c61077e209822083b30a0417d41a987ba40220ccc7632a8905a628d8c7a82a3016c97a90da825b04b40a8893b02ce262a0a8c15f02c627da096c9df12ea0584591411d826a00c402e90e917fe54aa08cc34710e6092a08bc1291c01042e31c868d0c31039610d821d07a6034e2d48210817f15340158262815b41cc7ef8fc481470fd464340a19c2a383a041cf291c2a34ba040cd9d053637e203fc52118f501f62e98b8c80f7065cabf402d8dca00b203bce4b17ee3862033c5330bc61224b8d4047951e2834021c7b314fd00b62e590371fc100a68138e38804f093c39c401d80a2028c3b94003803a3cd40018f170956007454d8003005213540148dcb00063c5c00e8f350c4200b43c0878921462174bb18026805b00a46e58a9b003a3cd40018f17005a13fc24084851c92012469f93531d06075c0f092411d6100b60018f170052372c00e802d1e6900be6c282108053007479a80031e2e00a47739381153600bc79784c11e4600a49478ee6805f00bc79d80471df600a477380d31dae007479a80031e2e13a468d8e171c920ac48a0402f803a3cd40148ee70c9e2a6c0018f170c4219e442a928d1e46130403d40299536007479a80031e2e00a43268f2309823cbc01784e71e7500be00e8f35153600a43268f2309823cbc3248f3f00063c5c345867d10ae40a482c84e91c2e542476b802f059a455414686a31e8500a60018f17003a3cd401486210cf2010c79784e91c2e139c79d84dd10ae40a4232854120b201840238efb153632bc2668c230a86331c3378f431d06019c76b82cd04960ebc965828d05260a3c1988eb11c9221a437e811900ee024c0f988c71e120ccc1134077859a0a3431c8031243605448138761086a45fc353404380063c5c00e8f350c42215c81484650a8221548518a9b09823c8c6118cc723d6) (ReplayFast.packedGroup 6 0xf6e06e88d107b61bcc243d4272c3e1a6a1edc5d119ca309c06d88a12c520a52120c839043b037420982410b9630b40c383db124222e448783fb075a0874b6488d921de113c20e81e517c2121c0cb819b237224621edc241030e30b42e580dd0826142c877844f03ca121c12c85d1030e14cc38985e30c42234446788cd083e0e9c1ed450b843a090606e96970a160904b4287eb0de62ba6a57841f0ba20fec2f795a917c21ed41d2888b297a1b64471c7690e751fae102841f0ba20fec613913111362284451888b105a203cb0794bd0be6112426f81e30fd61514459450b9172165c495424184822ba412080dd2d2e107c2e886f30ea6228c40788e284830374b4b850b17ea090420f85d107f61bcc3a988a3101e1124a8688b6909b160c55c8487109a077a423c91d282a241a120c24112ca104c423961f0445090638c85e7082609042c1947915720f7c243861f044602bc9a44ae9832244ba572c61f03bd2a7654e8cec8d37104c0bc93110d352ae62d59312953b4ffc9cb4a798b56077a53ac5332d8129a61f290d091c723bc46f88e31152296e20f9562949f0c0c5374a399a1a333a4fbd3c724fd277e00395129323107c21496e2908f060c4234965818a2592423c1c5037e211a4c5cdf103c23b0a4c4c6810d0618624bec59b0b2e2d924bcc487099a25d6394858292cb0334a47493ba82a2d62492c5ad015d231e29c8618910b46c426895f880ff249403f48798bde3f7444b932f2b52309cb0a943e90ef06ecb15423587ea08d2314c3f50c5100b6299802d2d8121860dc8860902f178c2e885ef239259642f988410d56036c62285bb2b611a6e111861f818a205a1e6c5e315f652c42ca8841079a2be22a7c1b90afe018c0fb40fd852a1a6c17140dd81fa03742a788770ba62574834884110963f74407861f1f8d0b764bc82dd132521de2e98207131214842f9884110863f744458c4320e62c0459e871319920964590941516b51886299862090e71944a5e960f0d8621e22a7c0fd04fe153a0c8c4130b5614ec0ef844f019a06422a7c0fd0a9e1484435c5d30be61924420454f81fa52c44208fdd112e56a461386f310d5145ea588841112e50fc3558c270ca21bcc7ee95a9032e4cbc06d8843111615a428b854e90d7065c06e8583090225fa36ec0632bfd153e4b992070902166c58c4517880250543a4874b1302189436e86990336145a06ec0fd01ba153a36fcb730db716545b4454f90ae1484209821f0ba617cc421888b14fa505455042dd8a4221ca06ec0fd04fe0372089c5d32392044c2f9427f8ad21484a5891c902272104421884b1116203c44b8c27297a583cb4086c30c4a569c43b40dd81fa215c3e88413043e0a340898c43265e036c16e82810eee037438983bd2c6a217c00c40dd822656a40cb932f01ba310c13f43cd890231142dd92bc84ff10ac29094b11c76210442188971116309c37986510b0609fc58d859509022c6213fc401282a1d243a58b370dbe1b7434c827e85bb2b944358afa81fb0b7444280fd14a20f3463a8941083e52c4425880f2ac628ba1e6c941079a081ca58884b101e231c49d82c12962210444b90511096203c421888b0a4247242b486512c1e52f486186990db6153a463c8c7296124ee51690c3199228ca463c84b101e596cabd43cd883e558c406882d29610b764428a3f01fb231c49d818501fa0f34a9982dc879b20f416ecb2b0b2e25e207ec1852912179c20982070bde0cc44b2843b050203f47f180cd0436077c01f85af056a0fc416e8a870ed24e4c1e383cc92cb5b744b28c0d16e525964b8899312fa0c0cb0e493b918e0614a44893b2a662594817807e92cb17bc5438769074e255e1e38f0a9277231c07e893b01fa061441e807f92ae165c03f8ae892af01fc4b2495387f631ea49dc185124b21ac1fa841f0a4252c463d884b0606203cab1896c918f231c4929533163d24964638b1f107b179c276850b2a8620f4472c3df2a6a439207ec5e708763f8c10881bf01f9231e0c29489130e2a1c4278b58910b20e4528885714121744209821f10f759545088873a13217ca435d415204652c2434c48b0b05219e2ca8a3890c70064a13872b10b121860d7801890bf06bc0b581f890af54cc42b485980322a54a2c485782f24c44a1c80c5003206e45c84851a02e142c62489770ba2179c2188211037e405c2398c49291221444b3896d084a505444488970b2a1d4c4b591130de644bc06685ab203521462f384731892264421485d10bce10c410881bf08e6405c62485ef282a222444b87530de6444c06689992c3e406a0c2c4130b96077c0c2844e909f0ea462d484d818a3332423d48f21ca1dda41ec777291d142e276850a90731f4441048358fa252140da85830e3244a403485ab0032029c0ef4821a9060f74a4281b501fe556c1af94508eff174c3bf8c4290370de43d9423787f208da0b4c2fd02d10a763ee83f5083609ec14e960c902f033400c4813876e4c523fecbcd184d1fa61fd82e7295108e6aa39025296100be21d828108261f44017823901fa48bcaa58fe2805f06ac0b5802e8fcf1cecb7b87408fb717243e8841317fe113c009835e8fa754e43b646af8a42402a2a7c54f0d5d1e0620f87808fa3104c5e347cb878a38d23e3d00d28291f0e06285ab1a12556a3bcc3092009)) (q (ReplayFast.packedGroup 6 0xb76385839684eb5a3caaf4047808e01bc48689292bea23120d3c5d30be61ecc4208b7f122105460a881a7092a44f20d3cf1d095e37020a8cf0d1e22128c6df4077806e01040fb405987a60ad2023c077034e1204b6a8047034e120403b806f051a15a40a88b971b0614ec24781d71e4a3acc02c847b103e208c826859f04ea3d1439381fd03f202440c94275825a15247428f1904df01040c94151834e178c023807700de17bc6598cb502a215e49aa81af0902178c29c84d909b619344c48a9510c211ac268415180ee069c02381b509023c940dc81af0bc614e424781d70ad244bc001865708f2208c413904d0faa167c2908f250006195c0cb848f1e620544137964d23da024413a8683098a1bc485881ef0e7509d639b962309a109be1608c610d7a1a0c13a873f1e6e3ba40f888b51b99054613783191dd23bf4b2d87b3045a037c0a84047834e120403b96d50a42069c2f780471b061c2c3b440478bde0b740234265968e1ecc52540478bde1da42f78077034e12042f1853900de06d413281b9032e15a43a182cd0e1616ac2df83190a06011c8388c3707a60f7cb3d955d27ea54ba023c5ef091e1acc5ae89890c361cf431c8641057202c4023837d2cb60c0c6ff89b08a0717bc03781b50e160b342df85ab0e86065c24085e30a7215a41d281f10e6a1344023935f0a062d7423a967b186d140e247861b08d618ec87683f306fa596c2e98a6517c10df677792331de5099613282dda8be1da2132c1b5037212042f1911d0ed2120478d81b90bc614e424782cd0e161acc35c8b5d0b76000c4c482770c3619b47938ee103e221b478140579d4e15a400185832056015c77041a78bde14b4b478f310bde01dc03787690bde14b4b4785690e9e1c2ca2f8003034e3a9c2c180570ec23b8202bc0570cb20df430488810faa099213fc3191de1069e2f785cd22d214b4b4781470376069c2ca8b0d04fe155c3fd8f1a84ff326c2f18577205617142828ee10a0631c472041a7832e17bc2e681470bc6069c8d8851101b655741168e13016e26a20d3cc9b0bc615dc81585c50a0a3b842818e4120e23cac1688b7d15ce2c0c4e98aef074e307a03bc06f0bde063c4238077114d04b68149059193e093478c935f1db101fe4a38597149101de03785ef00ee04b42408847031e178c2b487130a7221fc001836f091e4a44792865708f2207c41190290ffe181cb7e407780de17bc0968481108e1da4792818f1d0a123c2b480771d6605240ee805908f6208c3d381a70ba60b7413f851680ef01bc2f785cd025a120442387691e4a32cc65a85e30a72123c2b4807700fe072c29d857d0b8a136432689890c3648cc79b407f80de17bc2e6812d0902211c3b48f25196632d40c78e85091e178c2b4902f00fe1bec7a390f70af23ba42e290db09b2136c40f864d291e40a430d846b198e3c6237dc65708f2207c41190290ffe181c37d407781a2019402f8076919b2fdc725407fa05e01fc459cb590b2e261a303c6070d86331c7a296231e31229e453887f8ed23a12423c06f108e04b4240848f0e3a000c2f194bb0d660dbc3a7818f0ad214e4304898910fe20944428e7d214e39e2442ca9f129a26140b38930908f04b4240848f00de063c2f785e3051a1c2ca2f8d83225e46c429c8157115a448454095b10396146c3598b5d00be262430d8885108e4d7c4538e6f1cf22f4c6d348adac4e473c88985010d662d7423589890999211e3858d83225e055c0cb84810bc614e48d8945f031e17bc89095b103961acc5ae80d100be2624423888526be18fc45688b1845a1ecc06f8af4915b28bc6db81e7128d229e45688c31166057c485412d80de04b2433c3191b2d211e7188da7021e3812096c5ef031e5a3c2968e7b025a20e62f7859b13311fee3e484931e1d1fae26984cf0f2318d423a469b8e860a0464c44878826006430f84868cdb1204a96949f0cda134a243c177044505ce21388fe80df23b40378413090e172c6168c0902e605ec43080c5044505ce604870b0bca14cc2be806d0b96061c61684130d3605cc0f2469b8826113a243c06f0e16087467884870b062ae42458ae48a87174cb2b448780de1c2c10e8cf10372187c2438a79225d121e037870b043a33c40dc861f28be17bc24381ed0a5a137618c928a890f01bc385821d19e206e430f84dc867f219c51d421d953e165c4ad41858bca150a06eca6924fd01be06e88ef067e087406e8487030a01bc6168a9d0c420f6e469859b114d01be45883db0e2606ecb6a8c1b157201bc6788ae487b71a6c1ed83fb0ba24f1435685f30a3a248ca0a89088d5b107c42093b7109518963128790830b061406e821d107222c2243c5d1067e087406e891b0a3a17cc421888b108e121c31088d0890f037419f85d1043a246c28e85f31086222c0c2884687b724542ca8912867f08740c380dd10ae22c2120c3b7067d0876209821d043e0374477821d01ba09041ed850b123e121c574869b91aa233c2c288cc890f1bcc38985d120a2228441685f31146203c44d888b083e0feca5e960f0892121c10284df0ff6151448583a71229121e46a941511990f6e10e83db090e05e435683c30de6193482882851136228c445880f262205e420994bd2c1e55ec36c869705fa4e2415d80c510c22a540fd43db87b60872285c4812da9) (q (ReplayFast.packedGroup 6 0x231c2f986451086118441484ee81bb010c33c848b0bc646c42c196270a22146c536877f142901d62f1844f06c60da42d587390e46122c2be406f8bc6010c1e08207081608842d5806f06461c4c1ce93c7279244bcb4e857c80df010c20582210b5e16b42d596ff2a6620f442b85e32a8219e410382f90bde00fc387806f091615fcb1395b106b2442c06e406f90ae54cc41e804308160884b7f85ab030e40f45cb8954807f16ac55c93d30af900b6016804308b600b4021840b279e00b4021840b007e075c1e287a510be480c0d38ee9091e216424080c51e4a386411096ff21b616ac4138b970f1607b403a8dcc807f178c0168207007e087429985cb04b24774685864d050a524c96f403f871a069c01f8533032100fe2478ee909023c9486d882510ba44bc393872d0a9100b61038043081600fc0168281061210bc71a96eb0e560f140aa85e3225e01bc0a383f0845b09a40e4883282ab16f4b0083f0825b4d74543402d808604b42e5901b0a66081c2f1802d04b24774391872b02aa1574116840b08aa0f7c97982b6845b1144156881d14f5079600c861f015d05ce1418776825b04b42908043007e2c342058173078a1e9442f81e510c6031414187770442036c2d58b97032e08b450341e58b2a2c1a0b9c12d02e506fe32686d3279105ce54f8597129504b6290803f0efe010c17c96d310f629ea037d6010afa1604245903e80af090c2f988411fba310c524403f8086102c2f3843118920844a9a8965037e5bfc0f2803f00ae0a04a7a40578086179c23980570b2e2a7a02bc04318920be4428895c80ab12dc2558ddc808f14cc9504043825a247c02180570a6604b42908047147e069c2e985f302e62e5c42081971fba1ecc6218479205a2bb2023c5e70a42010c02380570a6615a4a4481a71e62123c240857d1e4a01544118825209a217424785410dde167c2a484cb1f1607ac6e6405780ae04b448f405780ae010c8179465025a51bc29085f31082210c3d5804300de40bca32812d147e21e41b6411f880e0e5a02bc12d123e04b402b827f07b628fc08f83cc84ff011c037812d00ae22cc1e1931104fe1204883833f06b2593407f96690ab50cfe240812d0a42011c98883c3036a441c18c83511ba6444c20b964d0d5638ec5b0427f867e09fa02bc043025a011c38581a700ae155cb4b4057808601bc02381a70e16015c2abc3c30ca509fe13f8b528087010c9484479ab5211e2021d45f00850e5e0ca889a867f16541cb96b285bb2cdc2318b34808704b448f85ef00861da20e2c4cd006e134a021c12d0a42010c8b48a3f0ba617cc4208fdd18862bfa021c043008e01bc02bc70b2a82155c166853b0e16360c24095410b7e22b40e580d100be219a021c70b0e9e04b429080470bde14b40e291690c0e2f7402b819700860cfa0e2c70b0bca04b4023954100de17bc4bf82dd181209042ab81c48fef06d4a42966917211e9e20c841b11f91c5e89d9090825b04b4476465389023c942478f0b00061cfca1387f7234e3ba2303c3330ed1155e19183b7278e1c5a2a4cf45107e3cda16ec2dd0ed111ae28e8912848b120496242418a6615f40369152825b17bc037812d0482517c3b481a7048a0fe40888b810f56294442194b0848b148450186072d4909060968244838b14b45ee846a825b40bc096806f05ba155c329806f008e090409685ef05ba1da42ab83f92dba1bbc2998549273a112c0d3815d100e2e5c2b187ab037e071423496a321ca006488995548aaf1484320895314050b762f385330e1615f424082dc825b04b42ab811114291bee20f8419146d09162ab811107f209142818a24848b155c1228806825b40bc0964657860629b2096c557025a194e42182458f565242096c04704820914b6e855707f21524096844a8a930c0ca588b14825b155c40387ab1f92222c122804704820a342b485ef0ed2069c24784811e4a015440f812d29790916023824120861c2c8e79121008e0904aa08b5d0b7e143428082510dda5a3c6678f1b1da23cb478780031dc21524122464186062762303c5210c0e205c4d646079406212c40788411fba1c2ca2f8d83032e3f1c8d089a08b7f12043859121087e517c6c18719290622b22abc06f1381145e9e582e28a070c0c9ac44c596b62c84ae289f489474d3c15c44798f662cf21edca4116020e66290877e872f08e44f7436daa8e27d213fc23913d909de23484d084eb00dc921417389023c94247836f225e2e5c1cc91711dd1011e02385330a8201bc2b48173034e123c240912f172e1c4c13a8f2500aa208c826859f03ae44ec13b86a91d09015623d90db08f2015477486531c964afc7a04277904641342cf81e912ad09d6299912f0e262e5c240848f00ce15042b49107037e07148178f2504ee3ba486d8823209a167c4ab81e903d63a14ae08dcc834f17bc13a4173808e14cc2f78173059a1da20b9c5ef0bc6011c1b6819700de0e5c0b981bb2d1e14b43b4945f04fe069c46b427f9162596c13f436d98121da20b9c5ef2d1e14cc2f181970ed20db4a2f857d09460f6c2e985f310823f741178fc702e5128e03681970bde14b4b47846b2976143472084a301be174c2f9884110863f743d5822f1f8e0f245c089d0894728bc4d69699143220244a3446ba276589c0e58097002e56ca1cbc5330ed2) (ReplayFast.packedGroup 6 0x178c7ee8897046208bc06d8197288248fc35587570b0d015e29085e70a3614745a8891f01f2120402b94410a22199464140bb838e15a41cf814b0176044c50385d30be621044218fdd111641cc53791c91c4e1944b0794bd0d321892089c9710226250a05dc14b15fd02ce91b86c3174a49f405d80b30d321a74305414b8296071c1b985d10be6210450a827112a515262078d3b074a0dea1b9c39f155506fe38981be830b0fe47e481db2951052e30381c7073e51bc2f988411fba0dccad48197085238ec2a182d101b6052c839877f179e1bcc355884311161eac2f78769123e2cec0c29663240e1d740a3848b159a152458f87ed282a27cc3108b588c0f0e7c5b0454999664dac77441858902149c95581848297071c4c38569029625021cfc5490c0e174c20e839f0be621044258fdd101e08bc0cb896f17f6558c5318bf915d50e7e2a486070ca6174c2f9884b101e10744208fdd17f608bc0cb870b2cb208145438439248a0fecb4082c310020e9418e839e8ca715a40a5c41d0ba617cc4208fdd045e212c4078843111659640708205248a0fec3a496810586200436383370295181e0e38a148c0b106c302454995fe071c2a48a3f084e174c2f988411fba08bc0cb8c0917f2174c2f988430b4b222c49d8b1e8a930dcc2e985f310823f744c3907316750dce0e38a3e8597149ca2042c5934e1fb451541c78ad22a44162802d06e6071c165836f079a15242e891c91c4e17cc81188728a930f3c55943cd91e2181c48242cb8a921e9c48285d10ca5071e0e382ca86e752241b941c7838e0f345fa43739522106c162802d0a923404188d6ed17350b2e162831123ad0b1654880f917ea0b14b1f896f162a2bd42e88bbf21850b16548963f058a03e42f78769059647245e489528597166c2cb8b6916e6149c0338056858b58fc54880f917ea0fec20d85ef0ed2266c4bd85d12392389c4a985f3058a0b2c420884b1856203c3fc8373089113c63ae90330d3e16942784679959e5a4c4fa4653805a152447e88f111560eac1fb958a8c9b0bfc4b1440384f6100a303c5d10eb9181617f8bb48b7f058458d45b9ac3a2a1a223c3fb088d167e02b870f150113b6a4491d72c7e0c420c1c5e709da060c06380c101d6523c11d41838bce13b40c184a9291e03ac2bc44038806080c18f87ae830710440c1821a8a9300b418885490b3e47ca2a4c02d062215248f9459f95fe0c0456645799fc60f7c492886e8aaf550437686188a9334041828ab086fb442c39243118bc6155c2a48539091e0c4401685690bde1da438582cd1b0614ec45691212c9a072ca9886b316ba56ac4c4861b1b2e543c1be4549862217bc29685488ab71cac2c14557890217bc2968311090215260169694862300b418844f78b2e24a226bd02b09ae5b021bdc88b06f513be01a80332a3a554226cc03708e90dee9f5837a805b00b447644d7a05659fa23dc7472b21015e24092ab00ad11e682e8c39056d015e24085e328820cfc91f805688c321845cb410f9ca637540878e1c88b70d0c7494451a0e62d021f4c6312ba10f6e9af92fa879b178ca5d871d2a750e5e299836d06a2025a1c6c283015d0db601b80330abd0d4602f806327d106162f1833f0a26144491f8587030a1c7c02b433f89024882011c1c100450abe2f185130a2246c426c866521c509fe391856084cb24f42cb89fc8487090c3a0415587e2055436985808487133410c84d2843b1c3c91e4219806e5b2a0e9c1d31b4e07a46de41c98c1a4a920d3c6150d0906561409557013200d4a7e412d832a1ed2021d32d0b0500b6021802d05f204b20c8d10b107504b64e082391555049e105905481bb1a3476f40cda48e412203ac4f70b8901c64b6859512d5016e81e903f1fc24f243724057a9261b02016c05b008600b41e0809f00b6010c01683c1030e19e420585ef2a66115441e83dd07be4f1caa980dd024e14b4240805721fa01bc02e872909a1015e2f781270a5a010c016867900b6102cb7582f9078211541ee83df01ba120428d80c5278e061caa99533107a215c0388ef700be21345cb86f32c9a1aac03a859700ad01c62409533107a215c0c384d10e5e1ca4b41884d2362519c0cb86ab00e2165c0664127808600b402d83c1081611541ee93c7030e0f7caa98857024e527c4aa41279dee027402f897881bb102c1e09533107a5bac42b85e30cf20be4978822106b216ac2d695b12c4e15fc24584ff1dee4a2a02bc05715e203340cd8a2080eb01d43bf8e3712e1033602b8265280a2882038c0750efe50144b8406fa1fa0194434405b80de010c01683c1030e550433c840b0ad201c406682a9034e215c9e784591db25bc4247848124060f743028f251dd20d8c78c805b08f605c43bd881e80e3010c01683c100de16e42f181870cf2102c42b93cf1c320884b7f92030b5600fc038962710b6233203ac12d129101c62f78b970a5a5a3c51c809d10725bdc6f88fb71f42262c50d8f5a80df010c0169533107a215c22881870782081c205806f018a0aa403a82192692122c03881c9237101c615782a90162010c17e83c10cf20be4205920301ba1c8c394836507d201c406d96d30a4251ec2f940718916064403894e500e6146c093879b108a17cc2e885d30486165c4a441918e1e122c2f185790b8a135c26c96d30a42)))) (q (q (ReplayFast.packedGroup 6 0x1e543ff8609083e47242cd851b0c0e290a071c05728be03f402b830b0226038c425880f0df6558c5288185218626920c2c84b101e210c2a48d3b075628a2071c11301fa015c185805b1096203c42185ef0ed229440718cb514b602544d14113908603f402b830b00b60b1204ac3b7012903f602d805728be174c07e85f30b36146c0c2814b0226070e1328a02822710742cd85d307f213b43b787a91696044c59f414b82962d420c2c59b0e2606140e1866f87f213b468194a90f52078c5bf418596a203ec54040fd8616061438980fc81c71eac3f696a31f9202c40718cc9146207a469d42c58f56269c9ec82c4830b174c420884310963f743d5880f20e619bc7e38185136919be1408b3d13d257ec310c3d3201d13b67e483f91a0607a4a5443afa08e11ca07ec43506162104421884b1fba411c3d5880f01fa10747e39563032e06141d789e681fb1eac4fa87ed201e103c590405b80ae10bc186805b081a408495796eb07821cac07e84ed04b22a1c517884f149113b617c82590ba62a1c1e684230b2e17cc2cd87af15b6146c31040fd861a0a0407e42cb81f60b2a1e6c8411fba41cc543405b80ae016c4d682f90387280c2cd826480b70c34b4981c3143a0c340e182f91066102c186900f1086070c21785970be629242cd851b0a66290c07d848100ce2e5c8978ff3067e4aac035871300b5070e203969305f210bc2e983cd15c611ccafd81c307ca2b141dd93ae88e7101c33743cd8ba6165c17c840b201e57543da884316e641cc2f98533169631943de433b880a1a7c65d80bd0f521eb499a87f90fbe0cea180c1972dcd03f620680cb192a4fb4b7f407b8a3a148447b407189da1ea202bc05700e2146c29080fd051a01ecb4788b7120620a42f19693111223147ee830111ae11cc27b407b81fa01c428e80570eae2c1c24090332c7a2224512807b07991d5e07e807100ae1d5cb1e851d0a3640cc4448fdd05f22da41808a508eaf03f4038851d0a36015c214963d0c43174481988891116225c1b982e314850c062e98427046208bc06d81972b3103f6038852101fa00b447d40fd80e2147402b80fd160e25bcb1e8a2506020f3617c8b14860351d43ab40fd80e2147428d805705f203f45b48ae32c7a167c52880db0ba6109c11887af0f6a3474b248a0281fb01c402b963d0852174428e851b01fa287452182e3113634744d6964900fd03f621485d10a3a146c1b98d1d04ca188407e895484cb27e4a3a826480e30c040388123817213c2038c12300e200b402b82f907990c060918071005a2ac2091c07100ae048c180945305f200b4571430182460be44974123805a174421485f3179e210c379888b101220a43bf88250bce048c11c89cd04b2165c56d41238be621143cd83010172048a414d03311f5207605c899e8fc340cc50f407180e220743f0805680e3015c17c881d00e258f441485f31067174452848299082225c52885d10852209a412d0331439208e8198ab2903b01c402b82f9103a174c2f98841112e3f74411882512ce25c421188278a4e0b8a412c5d320e6165c57b947515e1208e389896f0b2e2dec586481f890201ea40ec5d30be621047ee8071084e150c11780db032e11423fdc71307764f32228c5272b3101c6038805708a21f86b1e8a2480e3015c22882f900e221ac4b8859b1611114602b82f908a258f43f044518ba6109c2f988411fba08bc0cb881d0ff6178c8a987131336174c2cd8450903b174c2f988410c92255240bc9490b362912404d03312c501c6038859b0b2e2c0a3fdc97d131e16544c947e19486166c4a347bd8a3a2da23d7c99b0b2e2dca03dc8971fba178c95e95a9184e16ec03d47a7918a32ec47d478b8a4224ba091c12301b655aa3bdc8430f561dde50e8cbb13591d5e2cb8b0c8e8f1124a2d88070d56487432941e5a1ca07921f1c42307c50e3e008838e823b04748a0435f82ee0d7a392c5db18510d261d6834886fb45841be435d86ba277a38fc3bf0f791c762078a68852310b414846fb883a1bea387c5c92dc91c0e0168aa288cb12f423246d388121c0a363c4cb2ea9045e02e81168d1b10d44294665884a220a329c407170d18de2f18a528b0f0fe462c4517883a2f821cfc4072de909b68f6826c8453171c3f040bb83ae261204ac40f1ffd015e05d8057012a08a428e898d0c16290c28e85d307f61dbc59f87130b2e2d8c12c839f13f108a604a80bb0a3a015c4c6968f160e03e420d8bf5167e0eac114860509d62b54b66859713f259245b140958176015c28d8587012a189428d85ef0b3e036c28b87690c0e174c11885971fba1eec40288a12ac60b8c5998b73073e061c4e1460794a2174417183fb1136228c445880f297a430c22486d9146a0e949494517928e266c2e985168b0f148428d86070e16161c07c8a808c0f148428d859f01f200b448188fb0c0e24bc35185d109da2012312c41b083e1074513460b8836107451246078836107c4824587805a240c30288fa89db225c171439f87f6347468194a90f6a078c7e3437391361ed4613943f2b524cbc37986ab032e036c31b40578176015c0e3c51d16a1015e05d80570a3602540a5ca3f116651d45b040958bc6120429c870b059a360c8d88a810a7654b433680650d6626240e2801901de025202bc0bb09da015a089c42b0902) (ReplayFast.packedGroup 6 0xe3e1e1817928720e3ca5b8553806207fa1c7c4110786034c40141c18386261a0d8c1b101e207040e189390bde001463a898283830f040e1893d000a10c495784090bd655ac108953501fe4d24b7f973b256a531a0d8c1b101e2070cb1e89508363070c0e08239116d03c60788a7a835703e42f58bdf178a0f4c0d581b122720e3c2bc955a853f278c2c489e083a3154c64087d102d616b4409416997be0f7c5e28be7281a211a078c169053e21fc43980f10efe58fc0e889d70b1227520e8c1d10efe0f0c5ef83dd07a62c4461088a70b122c3a453c89b181e1624578487f84760012326cb15181e2bd21c0d325081e0c9a0e8c43706460ed4a804169853e58fc326829f02d2103c5ef87ed07ba05f412783c306c505a60b481c1838625720c1c3f9046e2e6c275900a82d3193414f887f114e0e040c18553019654cc6408171095216a407581d103820fec0b4813c914f070c498487f853e070c00285d12c8225ec43f89948c9b0a7c32688a701e33fdca1c80c7018203c2453c29f114e193211dc23b02fa08ec0da808d03ed229e5ef96472b720f741e98605114e2b8436b858915b9229e4d785d115be21fc562464d853e19340c18c75038618144b0858912bd193632681c30c0a24ca326c3fb0836110c0e1864d0896201c3d596db2d45220e0189114853f0a7c53647078e0e576a14fc29f11d90c9e1e186ef0dae4f743a0873b064e56fa43fcc0f112e11ca14fc29f10fe1c0a188c41b062121fe20d830306231484818429f853e106c22188dd062121ee4958c0f12290a7e20d8303053e2ed455d429f90f221ec1e1829f02f250e489087dda28207fa14fc30308360fec28188070fba0a7ca4e89cc90f70c0c22185ef2add1dde386877690f3070c4ad48738386252a437c1c312ed21b620e924e90d702340f992b090cf06b4af545c3802200340ea405590ce01542e14867894a12c42598dde90bf371c0f38e7e90b7399c0f08da690af37b424f8de490a716642c98b6a90a301b40e6484fab3a2d3a426c09329cd0ee618783b88477521498880ea81e348bc2d585a9042208ec1ee80f101d64be40ad4847811a48ba422c89b0f6a3242194c32902de4fea41fd57d1a7520f62738eec90731dcc44d4833877a466a0b2c14902ca0072366c7ed011a1b3240bc76b2c7503de185828101ed204e06580eb095206c40f2480981ea00623ffc52725fd1fb65ef8bc507be06ac0d8922f282250323f4c41f1fcd1ede18f83a72c311b365e280f9035606c4a08813a817b1b3405e47af825604dc90e4695850a1a523d6d46102f612e40fc40f7ac4203da21cc4392c0d1e5604380188f130c8cad1477f97ba0f0c3bdc0931fe1022629380888eef10e483f932b263641c2115c0db045607da0b6c16d02fa006214cc52705311dbe0cb95028eaf0a0ca06474f8a4a1204879912a8e8f100420389368d37093c00c468d978a03e45f4921d24924882343c69f206645bc448464d8c9a261a337c5e12785199682b894e8ac3171c2b042e9912e3f74afd95d718a60ba4a214271883e1ea43d5827128050a1e1eb8287256d18261fb96d084fb0bfc1d3831f04f90f8e1d383e28c0f122430c45c39f3a12b46f645978ae23af22c8c9391302059c4b9454989aa198426744f7816e036c3c4400b8292002a1aec20708261a6a0c6c41f2be650fc1fd87e908961ed4b6241198c5a046201cc039031906f62078209086e0edc191940b2b5a0d949e493c706ba41840de44edaa8e273223fd03315990f36143807087972b1c3518af681ef10ec07b43818196104ca9981df043611fc2d7817121ca45da1b7c88b10510b1630289ca837b06f480c426587562a0a12cc6d92979094e47a8cbb1181070e2c880051545070611d85c3027503de07b95871781022607a8088830b20143439584812b33241f7809482971c4c21a820708220edc34683232a82204c116917f0c320704669958304a600641b2828706b9048e28d837280af15ec39b400580ae40bc002406780ce1b92044c08902850016002895a81fb0c141fb8bb080ff1a7c50e4005800a517c02b4005800a03f4b2a80fd000a00b403f8a1f0246236203fc005005a174403f41139086222c41240fd800a03f4290892f2d1e51d427b40fd800a174c2f98843111640cc0168a5e817b225c7ee95a918a6065ca19407f8eba2812038c43521ad016e45d80bd11910016002805700b603f4038945f01f6178c03f81130a3614745218a8714a20b2c24083ab0ba21aac91f86650796516a089c7050de6389c2cb8817146e292c16584810a4e0eac6308f8b08ce133207ec05b000a1c4c03fc25900fd038e07680f30031016e002805b00ae174c07e814b0be6146c54390730336108c3db87f101c60eac3b783cb07021bcc089414b81fa174c1e640fd8ba6001402b80fd0be6146c389811381f60964540895481fb01c420e80571082212c7ee880f1f8e558c0cb8713102629ea038c05b00ae01c4a2f8b6080e3016c3a7859b0295001602d8057000a03f451f877b28be20cc2f9859b0a3629443bb8a43083e01c207ec0e30b3619bca2f81c281c7166ca2f814a800b016c02b80fd01c6517c51f80fb000a29442e889ad07f21bec03f85f314a228d428d83ab0e8d001607d8a3f021a0b042b485ef06de10d438980032bda1da43558e4b000a)) (q (ReplayFast.packedGroup 6 0xbec35594052a82318419f86ed0a364bac3d986d1168d0e7e48f85d30bde14842f988411fba225c5b0842b2b521d545e79615265d0cce564858915950a3e524858914990076088841d0039047e4c4873c8207040c3268103139a155c081828f10f20ccc47d8adb083a110c2e985ef023e0e7c2ca9681074a2b8c56a8c270de61be22abc10315b61624a2f8ade8667040c147887911f650a456642cb8786550438592150d761ad48e185572b361cf2081c103205e2924817828f020616242ca88d7149a290c43c80932a820b2c29384810ede527a081c87902065a4c14788c5285227cc50189fd0b12280436f8609150d040eb49887907860ccc4fe81030b12280237cc09311c6136ca0c428f8df20a3c4e681110eee517c5518589285a2b223bbc23915c50a3e14786f88edf134c31a8c608e431484a3f46f9a05e287481789ad2d2251c2373c3050df6561236fc71310ed040eaa0870b242a040c8e1464da05e2812308c1a50a2d148e191941b079a05b2032c0652b29013e027916719f90f3610683cc8a0b50e4b5695ab03a909864ff951713d50136026924d04c10dee8bf8cd2859b0c1452f42a186160a0420794e0842718443068720825b034c4a0412394da034c1098123149a109c2e9840905421c0c18782cd077e148c1dc8fd707ba10cc36b8a0116922dd45b68c21023e04b44228c27045e0de477542a194da034c1098123149a109c1028409059a0efc56f827b2d2628040bc81f5a87202c481984050d3e0a82091ca6d0c9a174c1098005077e102406986f903ea00b418785231fae0f7436b89c10a0a0dec42185f302461b7a0fac4270ba600141df86e703ea1dbc992969315b60c042ca8ad48edf174c4e68a030eba40cc37ec51b11160dca373c60f073200141df85ef2dda1b9c7fb8c6302f250e42d68e7f26de56c4355910b172207fc0cb84d9280a3c4c2a5892a8df30be410946e7805a20a480887a68cdb5bb4445927d118919361098005081229b4069864d0cda0be4373830f1fae0f7436b8a490b2a141452146e7935a5a4c50e464d842600141df8a6d01a6148c32681f5a62205e4a1c80c1018e44e4430808703e91b5604687948da721c40fe42a1911222443fc87df063a4df41504671805a2304b4988f48a472ff4381412d880e04b2283c3b72be1084e1098aa2859b070c4ca4223a2be3f1a109ca6d01a6148c20d80050786285410285d30446084c2078703059a0bf463789c1150e0fe4239837b1fba201c1188fc721520b0cab242cd800a174c1e193110836413c402880d1fba20b41188fc70be6036c0cb851b08a253945ee848b066650447c4875702ba141a109c0d314da148c1118a150ba60fec5c682cd04260bfc52f421387f6174c00283c32622106c82796f9100a201c28d8fdd0f5608c47e380db032e1144a728bdd09160ccc7c4821302ba02c40fd808d003250341f283d72b190cce4fe859513f10b3668082cc8447285400285ef0aaa00b468083170c1e088c3b48f8307325bb2111c0050aaa00b40bc83c30bde1c2c11183330a5a5a3c5438f5f10363dea336c02d0c9b235ca298a1c8a4728fc2e98427000a148c2aa89f308e63f74118822f01b6065c2288b5117ba167e2ca8b588a4700b448f87b915990b3601683172dda5602111c70b0822550416681030b5616ec5ae822326de56c2282c5e307864c44aa084810a4e167c049850509a603d4a4f876b131250449af921721a9141e00c808d03f5141624085270b3e024c26780f501de4d7c0b6836889b722244498fdd0efa08bc3b78c1283430b3429385bb03410e3e29985e30902149c04984cf08d2118426d838181de144218ac897104d0c06881809302ba0c040fe428f8ba61d7a012c41d0ba621044218fdd0f5600920d0c0930cd900967e38231004a3f220b2c79109a500960b296a2801701440058ffa803b174c7ee95a71f8e08c4b668b890342009400e4247848e42ea078c1111269034e07880d3051e58f457f428f81e2034c18a8aeb15fe31245519573071e0a3c48185cf0a4217cc42088970c990c5643980d3862a58f40694363a0662aea069c0d301e22c7a18ac315005a0d8c07880d3163e2a8c1e2849d0b12163c593949916510c5618a80d311bd0cbe36a832e862b0d8c1c08c4901a62a8c2e782d313ca1484a3f8aba85a70f1418a82d28703034c078945315690d8e069886e85c7321491b89c685a710c495740d381a60b4cab980f115210b4e06986d301e207020d8c3b70eed034e07881b101a658f42f7876904760e040c4c77f16bd042e6078b3a81a706c40698aab0862511c6248aa307860e3c147849d27121c8c00186f9150d034e0d880f116c2034c0168aa3051e247c2148b3b0df214845e740d391ba034c48f84290ba22b3413d947128fe0b4c3d4851b0a462cec44b8b51181e0b8c55140d38312034c218944718920efc20482090bde0e3c14786fd093a17ac007801102fa4e241278fe327321b9c37787230e5e0d8c0ff87f30a7e1734af78ccb0a0a4354283867102150e3e21883151fad034e1df8ff702f250e406985a90fba55aa169c3b505a506261c788c10786200c01689f10b1217ac4f786ef03121fdc7f14803a8a627223fbc7f713e20f741e986d70b1227ba169c4290646521c8ca8bbd01b61bcc12f8753113e0b4a3bfc58916b1) (q (ReplayFast.packedGroup 6 0x32f437981ab04ee1c4c2e8899108d61d4c44d88a30f56203c314825284ef02d40c280e5154618ac2f381b522a61bcc0d58e270ce106ae0c281ab0487312455141ab8486061405a8aa30c564fbc0d589cf159e0b2455941ab816a061455193ef0c56090c0d594710f62225433c82c91045098618f83a721e109760bd85cb224e157c37591aa8487039447741f584ba17ca0c2c0e5016a17bc0c28c630ed207d49b8821f07a605ec29685eb294a11a40488fe30ac607fc27f873304ed07d60c280b528c202c463180e511f6247c343902f120506160c285cf01ca40bc06981f504c62b8c3c5947e83eb40bc0c289cd28a627620d5d45313b506162f580e5205e3fbc06988c5040624bc47d890303ea245a089c01101310396b1f80e52b722a1a072c0b52c8e044c81780d30b6606140d58adf084a080c06980e5067609ecb1e8afc8357080c570839f162506164e589d72c7a06ac4f84113ac7a044c607889b1116061423f4113a05e034c0c280b50b66044cb1e8203159e0e7c58041858b9e02d42d9902f01a60fdc1d38419030a18a4b66850f101a13ac52c4185939e111c4ed4113ac7a27d2072c4250595033e1fa82d4816b02d40c2916926c603940678aa3022640bc2e780ab04862374130891528a62b02130c42104c21484a2990311591098647c81ab1239090e121890083570e9c2234185a05e033c05a82d3030a02d40d580d9154506ae072902f0356174412180d32ad2514c5648ac107f60c0c16a42438ebe2aba0d5cadd28a62c3a0c2c0e5019e24a2072c589154602d406cd485036a208400881770ace0392067c1ab016b090c52e818504c2090c81780d304fa036421f85ed063a02d45ac83c50eca08447f18e19014e033c4388552863b090c4dd40d991f2230c48e83fd04064d8c06c891484fb40bc121818515b624a44fe8fcf1619090e121916904c30ccc2018261189240bc069827d04c610445ad427d880640bc06983ff04c231241018333030a240447c892b123a10a4351827b04fa201c3ec8915063a10dc5ce426188060ccc81780d304c2098c5b78add0b9e1c82130d02f01a6100c1018333030a2404474826111f1104656e8fcf161d100e19989ba87971c4c4c84333866640bcafa80d286670ccc1218c4913e50cce81780d3058a0fd42218185118a27147fc844a858b106c20f89da830b58fcb208333205e0b14b1e96470406034c0c28b6f16862b64585827d16a9061610183cb030a2d6a1e5c3cb07ee2b045e88af087ef303c7e98628866740bc06982c513fe59044f583332c8e27ea199cc0f1146203c314833287972b745a3841905970e9c61e42c5a05e034c16295c507fe1ea43d58897100e0b2c2c480d307961e041fb844903660e942ca84028797520c20b81b5290a5224069862908920f2c1d285d1282e1bcc38c81fd011a03aa201c1fd01262a5a1fbc62915e61a8c56142c5ac7a40bcb23858913e20b144eb439f84f6108419d4185a05e590457d8b37030a549a199d63d13dd0b561d387e8859758f405e8589059640bc5ef96472c82105c5658afd08062ce2165c0d327de2c7206cc31f26c6245489080db0eca4f8c06c82fd2bce1aac16a890084c355a44958915107221ea121c589154507d63b99526830b2b243b98b3682f3170cb67903901ad044e81780d2817b21e49928331017a048c2c4811301a62922089c879022605e420880bd14da109c10283c3030a09ec0fa4185830a044c1988879078602f4091858f0b12090c5f8969f01262b42121c331017a048c2c488790ad229b4992833300fa23e20c2c33110f2044c0bc80bd0786048c2b480d318c61e242c785890e3e14148818b6282270cc405e88790246297c0c2858902264c944fe418590f255d452f8331017a29b409181850b12044c3028879264a27ba089c331017a048c2c48a6d10f2075c203811310f24c945ac41138d46400c089418594be0cc405e81230486163c2c48409066221e419186d7017a29b4091818513fa0cc443c840906461b5c05e8a6d084e0f0c09185cf0cea0c045b24185925206144fe4243866202f409185890b1e297c43c83c314da4c9421385cf10f209840c28b63060224a20c2c7c126ed040e44488931fba1df40814113883a174c0c2800b16fd040e117800b9fba002c11840bd90f24c9481780bd10f2040c0898555051d044e81780bd02260a3a0a5c5891491044e8178879020605e405e814b0bde044c50e844307865504165876904860e7c403880d111620b42f985d10fc10e7e37388d6822740bc05e887902060f0c0bc8a3f1fee5bfc05895ab085e07fc8a0803101322874089839f0be6146c19f439f8be213c205ec879020602f40a5839f150e2a8c8a3941d0f690e7e56f837b8b122b6a1b7d517150d052e0bc8411040e0c8c21a837b17b102f61cf84430bde21e408183c302f21554aa082cb0ed202f41fb85d3048617ccb7c8843060a0dba05ec39f088617bc43c810302f20b2c3b495410aaa052c1e185d306362b8c05e88410be6090e28d860f2d1e1204144898904850e7e43c839f28522a421cfc879020605e41cf9209059606221cfc879020640bc1cf8aa30efe10be1e181792dfe56acb56878903aa1c7a1cfc39f10f2040c0a583c302f210447fb96ff085e1c7c2d585a926f256ac0ff819700520f948a080310132) (ReplayFast.packedGroup 6 0x1ae437280e9023d0a7e20e85d3040a0fd4b2c96f90be60b0c421884b0fb2222c40794bd066e52a214ec833150d01361da85228043008402642998b36214a146c007054d096629496e08447107419441c381920a820d1c40b07710686146829882470cc4091415982b20cba061c0c30ead04660eb81c281fb0fe462840f785fe0a7201fc5a9007d00ae015811880a303dc06940458a4251f4aa34023808a0a6401180fd18c6014450e85d30446210c3d584ed0cd901460d082590ba603f402880930046318c14c8ae303463f74ad4819704fb0f140fe41a388e62732028c0fd004609f414c802301fa318c0228a1d0ba62b8c21589cd15aa11cc28e8fdd0c9217cc71d8543179e56a456f88430ca20144059c1a30f56222c05940a181423b4214cd693004603f463189c08343008c21981a101f909f621981a1878a1d9432740fd8342297407e81a1004609f4904831d15c650542c488891546165440f8ad484fb068418e95f5139903f607e81a184b2174c0d0875f11d909660228a1484671b4c0ff422d81261b4c88141a1804608b42068045017a48241e2943b04b2024c0fe819703422ca45b98a49161a10142158205206609ec44487f91fba0c7c1198299150d06861168023078a096404981fd081a50ec9048045017a16240d0827d040a10ac14f83fd05c620cc543831f282a22243fc827b14d90b8e1fe842b040a065c588941504f622243fc8fdd063e08cc5a4829981b612e414c429f8856174405e8b2d06c60c54444427d817a0114011822d241210341e2943b04b2024c2c481a10ba2440c0bb816b02ba183c517828f144a20941fe885910661a7c13d842911120304543889720360c7ca1187530b5616a43fc837709ae33d20d0ca5116ea2ccc58a820510660ff40d04259845a008c20683c52876482402280bd04b22ca45b98a4916c62c34202842b040a163c819827b16da2254400831f150e06ec3fd42598b2a095c5938b6914861744a0a86fd0eb9095e2ca858916cd08b654f822d2bea2702124c58f16c508b60118045017a28bc11685d3078a0be44f28b33165210ac2ca8301164d08b605e8045004628bc14f84050ba6075c1e2822d0eca4f8c1868a6d084e0c043f386d905c6040c2c48b2c845b2ca42e985950b122c94597842b06010686543842704f642aca0a40c7878a50ea052c52d191901ee2e785d31479008e54880c70342174c01183fb063a0294551822d049217cc290807b0a1623ca124c023063a029455182571086222c1bf8259272d08b620e85d3074e18a428b8805101a065c7ee882d046217cc06d851b2b3201ea052c0230342031c2e98223017a0fec0d085d300460c7420e820504ae2104421884b1fba222c4078fc7046252a42258197074a0dfc0bd81fb297a583c36c8337068a0d0c34c85631002313462a80a505861f5c74488550b1e19f2111c5f30a4223ea063c2570046088c11682490126031c4198adb0b0a295a124c22304ae008c12e8ad50b2a2972116c0bd00462aea111c3fb04ae06842e98023044609241168ade8493024c0bd910303ee0e9413e422d80460dea111c2570046068418e85d304462b4c28e85f30b2a212c56c880f073e18a4561422384ae008c0d0831d07f6174c0c28223073e163c55f42238b1e162456840c782f633b406391b308d2030443041a1808a008c50e40fd808a2872072c5e5090214e40d0402381ca008c07e40e5804601141e5402384ae008c20e85d320661a7c5dc82230eba22246ac82fd0a363f741d28fc70462065c06d81fd0282021c12440c782f614cc10f91b303f207dc1ea80c1010e21aa011c0e5008a02f450480c72066181444a880f0c52281c50580fb077a08b42288023141d031e05e804501ca28240dd9033112a203c3148a0a8047039412b804507a202c406380c1049244e443081f728a2008c094813307ba0f94a78842487a3095c02294610b2a284212ec17b0a6609748d94223883a088a07ec0fd11d90396072841d04ae0f4420c40e581ca011412b841902f646cc058842481cb011407283cb879e235a072c3cb017a011412b8419145e0e7c10f83d7150e17a407d86bf01c910963438a2488332a8c208c589153d100e4948b8d16190f460bd8223a0661a7c4448d591fba0e9411143cb8bde1da45d1439f877a1eb21c5c58f12350dfea0a8a5c867734743da433396b657d459043298856109c580431d817a2952183c7ab19750b560d6832883eb14840fa42d391361ed400e42cb863e0f448a3427d832e145a13bc1ad0031097e1de81b703f5095e4e0969314bd094e1fc85170ae220fa0d5cfdd112e00761c595a880130fe420e85d32b8a059c3d482711f123f7400e8fc704621624183805100121f8a0c2c3a70c2100263c787a30011039621e87f505f61bcc12f837e816b0ef4b1a843510ce0062022c045205e061407287be808b061421f80e5016a06ac28d968f008a05ec8909461294a450401e8c9d22fa07fa022c0e501aa02d40d5968f017a061421f9121020a03fc81a94a501220112121c03d0ac61cc4b0241ab816a03940c2902f062e23740d5404588d2158c12b8044835717bc778843f294a448429685012a7e52620c2c185048606ac0c280b51546179c0da915327de094c29086f307962f3a129c0b5030a0394551862b0bce06d48a993ef01a6))))) (q (q (q (ReplayFast.packedGroup 6 0x261a0e6c0250156071e03d85cf038727cc022891e838302ac0e1407b804a01ea0d6c0051545068e08c88b680f701ec08fc11f10f1056681d802280f701ec011887880f700b455185cf0346046403d83f5066206b446b85210be6210c425888b101e1d244a385030db22894893919f02b20d720d6c02d1546173c03d83f5030a06b403e8a87233e29b20d6c119116e01ec543919f01d2240cb47829e8347001455185cf00f60fd42c48a49030a2d148cf840280f70094055807b0382047e0c4802280f70014055807b034606b40e391d5233e1bcc4c3811f147d071e0558119128a22bc1cc8968835b0cc40558023035a070e48f8a3f07322bfa0d6d1d5205a0d748cf872302b2449a0d3c5891239068e055800500f6068c0028aa30b1217cc290891c8347210c44580ab12750686494830515b50016002802d004502aea1680aa823f1b2454340ab8232256c9f8811f0156008c4b7811f01a6008c05e874712c624f40d0963d116d0686101827b28e21ea49e0876529d625ea08fc76528d60be401180bd034225dc01189470046258c200842704f6047a0d0c02312dd047e4ca811f12f502a60b582090bd6550c1af8821015247ea0c4c18902d60d7c0b180130c3d06263e894a507ba104c10d87c3089d058e2f5817702d60d7c889857882bf0ef4873414d8b9e17444cb413b8b9658ca091c05f0399047e10282ca82170adc15c864505065a82081c3f5088903f654389ad17de2792072c5910b7e03860af816313dd031e0d6926a816704644a0402590f2002e0118009061e102c1e28455082e1b2c06381a3023e02cc01285d301c2146c3de851d01ca4804005889b0f6a0dcc3aa932f045e1aac7288b0481cb0024011830f0816038408f80250a360f1422a841705c6050a070c0250ba60024011830f078a047c2f9884301c2002e3d5840b08aa0f749518ba51842578400540e1804a174c08f800900460c3c2f988430f56102c1e28455082e150c06d81ff041e04ea059c3c500a31ffc116884c804b008c004830f08164fdc50a400b81624bc2004c02300160c2c07d941301660024028811f16c2009429382950311009601181c70502174c01285f28167008c005830b0012014408f8541282603ec07080930a4e04fc0588ba516c21ea47ee904701650386011800b0616504c140800900a2174c08f81c70be62d84012c8430c420a82005c009023e002c01280e101fa03940c440fd96b6048c19940e18016002402885d3023e11cc40f81ab16bd0096005800900a2174c08f8541004a2d8407480e10be60cec05940e190823f74059c2a7228e2cea012c5410016002402885d3023e11cc0d582a68017002c004830c803b042c5af400b823e014400485d300162bfc5a88b61084e11cc7ee822f032e30242c78b5e8017047c02880090ba610ac57f8b5108e614747ee86490be6150c5e78e3b045e2d7c42180e10ca202ca004c05101fa002c011830b01f6504c08f80090126149c09f80b12d461ea444b801d208e2aaa00ec01d2885002601194130012009436d80230ba60ebc08f40258ba6047c01183af16e5002601194130582047c1fc85d3021a040c00487bd004a17ca004c02301f60b04061811f0ba606840eb810d0012095c01285f30a362ea4245814d0b2a2c9a0a6c1c326220062081c5d3168a2d8c5b986ad0c85002e07e805100460c2c07d94130186047c00580930a4e04fc19a80b12d461ea47ee88971f8e065c14b9035090a144c00ec6ab287e2aaa005c0230616504c14085d3023e075c5ee83150016226c3da88070be642a428d87bd074a0dcca1f801d165a1aac174832881fb014407e811f0492040c049851b083a174c10181831a3a11cc17e87b5066a069c7e384db01ca48dcb0784df0b4e15ac2a28b6c8207147418e812316c503a62f480e881fb047c0288249066e024c2a0841d07f2174c10181d714da09c40c18d1d020611cc17e87b5246e583c07e8fc70462137c16185a70ff215ac0a686c50a620dc43ba42718126107408f83f90ba6080c0c18d1d08e60bf43da80fd04e208c219bcbdd063b10741fc85d3040614745938b070306347418e41238b12048a18ec4730f6a201c11890a904e30b0c18e87f88493047c2e981d7001617ca0d3c11f021a075c0d081a7012629b4555851b083a047c1fc85d304e25a8c7e480b109c204fc06d82310f6a52342a38a9e834f069c09185890491069e3de851d16c6002459340cd819a069c378400b90861eac7e488411fba3f1c445841d07f2174c17f92370a9a002a19ac41d023e0fe42e983a52ca651b4b664051942a008c19a82fd023e0144b1f8bdf02d2591c20b851b15220ffcb5c8c7b0b9e2a9219ac0230d9a2852197c3f904060c7414e83298f522224ae48fc8863b0cd419b9374862b008c3d5888b25463f2491b905d23210c362cf8b5086032644580842116790b8e06d82e285ff0ffc421919710950b8e2e982310a861ed428d87ab263e0512153cb59071e2d7a0b4c7ed019205a2150c5d120890a762148c46823f008c08f830f081627046bf80cb04361e9409d816b03a3030c404414b8a76118208fca911382008c0658413043605ac3e88d7f023e0fec061801901ea04ec09e82fd0a365be208fc9c1004640ec5fe81d11afe28bc0a58a49149a1b8462f829c81d30ef438684390d66) (ReplayFast.packedGroup 6 0x2eac0049457121e00bc518404f9db61d2200dc005166100260048025173e1f6c2e488dd110e2eac00d804f27a22bfc052821f02f651841e9823f2b56029c8a082432949029658780cf15e1006e01285c900122e7c05288dd062e1b842a085690e1e006c0a3817702c602a477c404f804a00245cf8bab014a013c05988dd2472172444393d10e1e02ac05e80cf168902f6495945315b902ce02780a5001200945cf93d111ba16e2027c0a50012009402792390b92221c5cf870f16b202ae10f817b28c20f4cad594a7294a07fc01e87310ac5013e0128009282a223c4188889112e1b842978541014a15a45d58b9f27a21c3c00d815d0aa2162c16e8c0f16a5006e2e4870f028e1e145cf88dd062e48e49e885e1040e075c8fa844f2b560f4c11f823d294a047427f84f9003647eca228dd71eae3dd47b6865b092e013a052c189001302940048443016602ac81d88cb062e28940bd91f5016240ec46b91a1191239cc40380f7143902ce0528a07001202cc05291a1100e222ca0a8a488167029446b40ab800a284a052c401001223b40178a6c80f7001454240718dc2138c272861d0e9901360028a8e801300949eb8aff004a4f5c51f802527ae013406f802500e2237418b807b28c22b34307800880f723745668b5904f61b8488f4071a0762d64387858b16a1013601293d7123d01160028b70805f175c5c6402d800a23aa012c005154d002e0028aa880131a7c9b78e54800b01ec8178005017a21e403d87790bde002c016840f00121da40128327051d009643c802f004a0dbc059402f80f6001405e828110f21de420780090bde1da46598cb500e100960048a5110f2002c00480a5004a04444974025800a21e405e807b0ef200245b0400594f60094017800501d2098c00281a2805f00140784023968a4cec5244005805e0114131802f008a008c03d80050612102caea93f711ad001601780450166173c00485ef0ed20134002841f023e57cc17f8753077a1bcc39f8c1d0c7a1a0ca4c825a800b00140e1404d808a03f40174045805e02cc2e78045009900be05980a50156173c29085f31082225c0d5802f0233303c543402f805e01ea078c005023203c208fc3f7122d03f6059858904c624a2074c119000a24f2055c00511790296002812c805f4cec50a40058232256c002807b004600bc50a4005815602cc0029517150e0014059842b0b9e01ec0118281021a00b42f784350a4217cc2a18bcf1c76210406d86f30d563f74af495a904d209ac0cb83bd172a029443380b5152a05dc0fd40ab804a22a403d8023005e235c026807b040e008c059802f0f9602ac07e841f2a2e047c0748a86823f02cc026951700f6081c01187cb0156047c66485891229047e2c4890a81fb241c4688cc92a2e2442055c04d00f6008c01780b30156107c1fb80fd01d2233c03d8023016602ac1fa8331009a03f4209817b05020b04169888b0cf61d2c3a482fd0d2e1b6434582b681d3008c209813b018a30b40bd85cb00f60b5405a84870de6097c5e7808b2d1d02ae026807b004600bc05981a701562342069c3a7284502ce011800b0e0501ee53681190166047c074800500f6034c131893c816702cc011840b00f6047c0868431000a17442f5849d2a6a3f8c00780db029a0f149fb960529320bf4039968f0f390536011811f021a1044381411f816601ecb1e81a3016601ecb1e80d3093a03f40bf800d001e17bc1e29605293200d4b47852d1da23c0c1a08e7a81fb008c381858911cd02ce07e80050ba201ec06980b301d203f403d80d3000a098c4f940fd81d2001403d80d301fa100421485d1004a229445784730306080c197829d17120cf42c340fd80f6034c00284290016008c38185d1001217bc48f876907ee231448b95f3030606cc1de8753065e165a074c11f00f5001608c80e9000902ce29080b2800b00940028aa30b9e03f4022812d8012280a07ec025009903c60048025000a24fc45c814d03e903a607481590012266a074c009004a0014551858916e502ce20d823480f7009403d40abaa2e104c09d80c502f6244416a861f04be2a541c5407b80f628940048a51015602cca58884b101e03a411c91a1135a318c51f40e980f6001414740ab91ae01ee476839914d901364978009801221e4026807a80fb1afc21e949a809b1d0c05e843d1ffa0134140902d23aa1afc1e187090e464e248f682fb208253bc0fe404d881e0ed41e6804d06464ad4a0d869a80130094004807d004621ba03ec7030012243403d800925ce467c5178b17034a32a203dc02502320024069807b00fa29b409680230e06235c50c831080fb29b403d807d11d901ee012800901a60702004c11912b603c407e80ab0012008c38185cf25ce01ec0d68045004602ac00487030b9e240c20d82ff0be618f468e80e9100e18a448b41ad80f602ac00480230e0616242e78045125101ee055800900461c0c97383f50b9e01ec46289d908360c0c35740fd8156002401181c70e0503c601281ad0b9e01ec07888d7008a26b2078c0f123aa1bcc8cf81cd00f60cc4102811101f908162e783f5030a245a078c1cd00f608144a388b700fa03c2102c5cf00f6081446b8a19135a1134834420580f6081403e811113b108162e783f5030a16242c78403122e03a449341cd8156073401287030046)) (q (ReplayFast.packedGroup 6 0x122c0b99411010508be05585db045e5bdc9ef857c845f2a6c30581510ee207fc1d28a7b20022a7a115c41d2d463fec058815d045604f2116c2170443171c0124217a2660092107c025025e04cc09c8093011a021c10f838d0daa083c81a85c70a6e17d2107c12f02720094107830b042e0234049813308de04e4041421f8b5a499a10dcab92139085e1ac9162841f009409c920c84130e4440342058ec6177c4154203a2164e649e38cc10f5e1c720fdd45712b506962e48009034907d60ce8eb283cb1bbcb7441dfa8220fa20e6c0af0da9070e29481c2838f14a4b2381c38d1a44ca0e0d067094505a629486a4814b14a40b480f92c7a4ee405241bf9572130489541b38ece33da0d6c129046503c629280f0834f082c65c839310cd06969df88e88347068c0f581e91b49068e6d781e71cd106865398a8d2bea26da0cfc69f15c5063634f89cc831306740cf8a34830b02ac1e34183808211d20bfc23302890596061877b0a4e440c0b6817d090a0594a90417b9e6e373478c84af00c105de0a8806082e70874678416b83e221aa0b1c4c9215905660f48118810b1534126905b022100061bb86c310ea1bfc00088810faa02120aac4ab203a20420a6c5d7033a1e3209dc3df2bc602e2002c005144504b6002884e823f0014a61411d800a29aa08cc0050b450446002859c81fb00142d040f7800a2562032c0651fc103c62ec827881d31e1c6e640df814e04a4af740d3883e5b32067c0d1294d019e2e48ff700cd03165cb912f0e261c5a05ec525241902e61e992ee816736f475081fd03c2256a038c20300e102ae00280a3154d02a600289be8147503c05196931381028e4e080a3165a177429486a52bea2db2052c3130ffd028e051807514bd028e55589c1014a29ec0518a1d015228d41d3831f28424f6c52440a986160a0421a8529226603ec91087ff11320bc2051c3e3150e107caf9943f0d5610d405182e70f6a297c8c380db2bd9029653d8a150baa107c1fc82032be6309c0528d3b0a1e5b3428b880509ca15ca052c2e7100e063453640a38baa094a038c1670a5e505444488930b4e1df403893ba80eb14a40b4406780122a8c10380670b9601949cb4067800a00bc0338aa70b92427428d870f159a02e42798b5908c62d42033c0250e1e0024551825d01b200bc03383cf1439019e01280091546176c2e485fd005e183c38783fb17561e141e78ae300ce2ca456b8ab708c63c4a033d53915aa2b6c5588463282a1b843b68889278a3c5417e8a870e62575a032c47b00cd01860028a98809f418c0a8402f80122a8c00a80250bb60e6a00bc0170295005620980091546081c10f87d1005e0a0403080250bb617245ff8bab0bfa113c00980150372218c0ae814702aa019420b86f3009e1aac03a8a9f150e034c53d407595261d442d2889a80df1f1c6134065972a33c44308869003101863e884130e2606ec05a8ab9018a0882017c18900122a8c01787130e1611040048aa3005e1c2c2098207004a17245ff8015037e442c027c1b90bc617f4245862f0e5616ecb0b8518805f00245518835005e178c03781df0b5615f455c84ff0826086c0f68fd109ba00b2017c00915461f44209817310c2160ca3c8ab9089e122c0bb816b03c90026002800928ae2a9a004c009004a512c0278061004a2eac0178009205e28bc59981ab11120d8a030c02500120dd40178a2f1fa203143e88bff17562ccca8b8b17086a09a405a8fdb0de60bf47a6404f963e00be0128009289600949f9804f004a1724004802f0e620184143831b00ca05ec10f94610ac60f4cad5803d21f20a2a032c02500c202940278bab1556019406f807480cb02cc0124061805e0e94012804f0b9200241ba84132076113c0ae8061017a0194543407580ea0462032c7b728462922030c0250b92104c227815d207600bc1d2804f17562a1ca118b72805f009402780090ad20184054902f0156019401780a302ba033c06fc0df150d028e05191f4819f03a41d380cf28460682074c9150b16244a06fc7b72cc2033a055c17b28c2028ead580a280cb0024012902f009e2eac5b083f500ca285a051d1f503f25ab40ea40658bae06145434061804a013c5d585c900120dd42098bff2076113c0ae806500c2017405e86fb0156028c35582f505fa037a051c5d50eaa226c4459415150e1edc5244065804a40ec05487850b92104c227815d17fe00241ba804f175607f403680bd00ca0bf405180df819e2a1a051ca1701460bdc5a040658df6065c03286ab015617543aa889d0fe220dc54340bd804a40ec059c04f17562d84017c401150e00bc5ac40ab950e034c5b940a98e1e009203ac89b11165054494404f804a0ef4004870f028e013c03a817b207637240ff4075801200941de804f0b9242742ee870f0ad201d4054404fa3ea41f41f5817702d6013a054c0250b92002414383bd086a15a410396ad2b5649bc0ff8177042e38fc3a2939a80eb177421a85c9040e104c1408bff0e8a0fc400a8269020e14fc03a81a8809f013c00c40a5a05e0022027c3d5283500be370804e80130094004802f28ae2982017c02527ae0094a2b8009005e1f6c4869453157500be017802528ae00240528a2f2a722c7a052c02528ae0024486402f804a2eaca2b80091642243c01787db28a62af2017c3fb004a) (q (ReplayFast.packedGroup 6 0x4f40c983650d5602c406c83f303ee080e4e1935b133907de688821483a319044f9407980f22a6a0e5c87103a5059e54689b702ce29ca0e1c1ff03a6256a0d1ce7503c6068a0b2c1f702c906c60f581b080ab015426a8a9a836b13ac7c241b183c636c20d6c06309ea011424641918dbe31ba03dc1d700f5060e1db8cd306d101c62698071153505ee0038e2109ce388a0a8c151153505de2318a9a82e357f4b01416b8ece009202dc81d00b505960e1895a82ab16d42fe414b9cf6139c73b412d8ade3c8200ad3f928ae0052095c4712e0211ba08fc28100f90476191842d048d031629580c481ef03dc4ad4105810e05aa081c5c7253e20aa07fc82b031d038607d80e081ef063c0e9406f942a2aac0378a9e81cb56f444d40c5818a024c0d6814281c314a40a040d98d3e297a065c04d070502a632a91f880f7039407089dc809b338402096e8808b171c87d40018cb20002016c54b02a9006ea42801b036a07f40fc803301fe556c0a59669020a40d406c96472c89006e62493ef2c8e0e941de83c3036a179c0659153157231dc06c802d009a01ec054801b008a0474ae290030205032e39581b5290a00949df86010b5613fcb6040c5812614ac0a240b39d7207846ec407180e212cc25884991bcd01c642b84b709423ea2027c5ab260d00fe1e99496804f18ec0c1400b825e488422f921c800f3e1c7c884e91c4900160128005027204bc633813306162234300876306b2442c3258082800b01c44ad80050a5218043b18005226614a430080c5004e0c2c00387350322545487982032659001e18580050a5244cc003803f0bba1a942d885af0b56009c0628a3902ba030c18782fd00aa002c0278c6b1372283c5458061883a3e22027c30f00e21a94ad7840f0616199c28692490d8204f434980c92ca2424492f85810e261102005c52922662234879812b06b2020a002c03f000e0574062802700e20c2c187804f074a0014005804d171202a2002c007061e0c2c01f815d05fa58fc02680a9000a3e22027c04f2c7e17a40d8811f1b7a07847508717039e40f4120848b00c25bdc8ae404f8ed21f9c3768fed02f61a14330812c807f001c0628027061e4fe4027964b06ae00fc3b487e6807f0314003804f06ae09441558c810b524fe4038830b061e58fc0d88695007e073c059403f8e2a00fa027cc810b5216ac062800702e2030c9a480cb2a66009c66293f9081e01c4185830f009e03dc036812d2c7e06c40bb81cf2dee00fa096c7691f36018207bc2fd095218bc059832303620d943b486d91d6604b40f18005224502ce08f80b2809f001c06180c5269232042d593f918ea009c027862f05320182027c007018603149a480f5190216b42d48171019654cc0138cc527f2103c038830b00da1464027963f11ca0d6415e404f82ee5bdc1db803f2a45001e062840f27ca070c0e980c5081e009c03880072cba013c09b83b70dde0dac2b183dd234a2f7c89d9242809f009cb2e804f081e01c4377836b064640fc0e78be91fc1013e2078bdf01f20f7409e86ef250d001e0e181d3018a103c013807106160c3c027800705520aac151934f04a2093c1a580f7027a03e40e8820b02ae0fc41c48441039e17a434a8aad2a82181c2be40f780e214a407b8529004e0c3c39a87692c7e1a54a9180612a82181c0a8404f881e009c038830f02ca14a451c85cd01ee1cd43b481470e6258fc1b5952300c20f9c027416580e2059430080f682cb103c038830b076e1cc41b583dd064a2f7cabc95230396122c15740c5804e01c401293f90bba14a430086a5031e074c39a873101763a0473e8e7b1b4e12d4bae402780e20c3c2938027004a4fe42ee96e50c021a942d785b112b6063c0e983c70e6a5904b1d95f703862d5c1c49065070a0ab442f80bb1c0a13ac73d40278a4e01c4207802527f21774b7286010d4a16ac2d8895b004e0c8c1db964103a656bc062910d02ca0d949af828d09aa299c39483a082cb1cbc40b402780e200944ad96e50b6216bc2d58527241a1804061830b061e4ff4107813d01f203d4220802702ca074c81e80b303c607ac6d64165891e1cd4395873109a657dc00192e909061434a91816510b60d3493f861b045e07847538e9f1c0e3aa475696771d3908be6dc8dad24463712013c0270519083e01296e50b6216bc293920d0c02103c061830b061e032415282a902561ebc446910b090a180ca08965109aa110439a94bf24a9070e42d816583ce07746d640f79d0a37340f380f681475b942d5852b06a6180203ac729225d01c60128075038600949fc822d041e0c3c0b28a7b0a56180411787352bee028c5af8b5913e628fc2eb8070845f14ac0ff81fd029e064c020949f01462a420b2c1c3041e0f0c0b2422b8ec2569426941c3861e2a4401293f9045a083c18582fd045e070c58689fd08360f0c0ff815d1f11070e0128231038608cc185820f004a08c417e860b0456290c2c58a4c846700949fc89c0846308bc01293f9041e0c2c17e89c10476182c50a822b87f208aa117c02527f208b4107830b05fa02ac53d964707ea182c1178a4913fa08ae2258805100e3f743d58529045508be18582fd041e08b401293f90156591c53d8a9b0c1608bc29480550ee207fc1d29000845f0c2c17e820f045a00949fc80ab2c8e08bc3e491370a52) (ReplayFast.packedGroup 6 0x36f2037c03b00de00941d282fd00fa1bbc08d905d06d24ecc5d9829e8237256c67080b984b62a8a03ec03b12b601f405c411582ee36fa05cc1f7151901f601d895b07562a1a037c235047208d453f83a914e50166086809d0077045401d82fd00b22fac0379027257201c2037c2fd00760454151829f00b22fac03782a505020bcc1ee83d3056a02e403e805481730a8c152829f05020bf401d811500b22fac03782f32a2a02e203ed2f3269e08040c083c306cd01be286807107d220ea02cc2a3054a0a7c08a803b054e043417e805d0236016403782ef212501be17e810d053e0a9408d805905020654a789557081e4e9cb35944d00fa00dc15c829723b6158c39e86f300de29ea08dd66d29de072415c411585fa00ec151811502360a7c15282ab057a0a6202cc28105ea0bccb358058857b0a0437b83e910760bd417986c700b10ade6fa82631bc5046e151803b022a0bf4152811b05320aae27f82aa82370a7c17e83e90d0a1984156811b04d2094c71442af84c636fa08ac2fd022a0a7c152863b050211e41e981c923b24b0a08ac2fd20ba0ae414f403b804a0a8c033810d022a43a401e82af09fe00ec090d515053100ee15382a3022a0abc086802500ce557417e80d50a0213fc874803d0076048440a92b902a10abe08a810d004a0a8c03382a72aba0bf406a80d1212a01f4874803d0076048402a92b900aa545415382fd056e0f4c5558fdb14290a2e5558a872a2e2852090c031274d045601282a300ce043408a803101a2026208ac0250546019c08682fd0242045414f82a5055e0a2c15582ac857737d41288dea855f0bf437442ad9b82091c6df4121804a0a8c0338d9f0242043417e829f054a0ab4134825308ba396c72e8b991cbd0ab6145826904a63964155d02709fa0bd2145c28108f203441e9828a8013002455142a9a4e64332153c2a3205e0a9632b8a9085475124012429f859a2a4214bd0131a860ae20d6c03708e2095430681ac852b0a7c788428fa86e0092144c6670a1a1234141d6cf027909e655089c3029a2a920dfc5db0b8e17f429996e90abe18fc39887230386302c0df41f39b7a078475041bf88e23fb41b681c28343172400493bf1545060e20483bf285504c67d582471f3d046614481828227101c20289ae820710d41f640d3837e160a02ec3c5002b00940f881f3051e046400a85e124be04c4108805d2cd64e9c1e983df087600dc018820f0532006c27f82b5091a536404140158232005401b846f004a07c40f98725054e2a8c371872b052d005601281f3002a158c3988102802b046414781a1002a00940f881f30226034c14e426195724efa069c3a50e621cac3b186d1135628ec5258a4701a6086c29480b711a9044e08c828f0532018c01281f103e6075c2b491430bba000c14a8147053a0a8427a85f70a52044c151411983e2009404881f304f200940f981d7051e046439881f105062a8c39586e3097a158c1de80030ec6068404882a507861b442b88a33145a098452541198c023cdc74284c702323c62152c279147d04b60968eae851f00940f887350e5a17742fe8ab924b209aa0d0c28f03420a94153802503e2177412a85c70bfa2a8c39586e2854f00dc012806308ca4f6c04c42a5854a06840f892590e5a09aa152c1a1051e07c414c914300062a8c14a857104c63a8a151c7310ac659942e28c310232324a14cc2991e3a091c78842a184c60904787429f845e3c9a0d0c28f004a07c40f9812b03420a7c395821b0a5223b214fd3d5053a1cb455c429d9e32098c79b41a183e200940f98725078600541d281a1083a2f5c4e0412b806e04aa14cc25104c63c3214bc72704510a3e00a828f154602f414b8a032a2e0ef45434297852e107404988ed074a2f5a14bc28f017a2a8c5b09517077a2cea14ac5711d5102f605e8024851f00940f8828c85070a3c2ed8283194a1304027428f8bb618042fe84c128c50a3617696e4850f5b94292833e8507176c2bf855b0b5617f213dc5dd0701069692481a482cf059c5398a7f28462a320d2c0ef18cd055620782ba826b16b40aa41059ece091c7b940c184a23d8a00ac025002a07cc2e4844f07aa47d409a80c1009e041200ac02503e647d4018801500ce07c400495ab034a2a8c04c855b0982352a0adc60f01b2387a098c5e104220f7492f808d026203ac027815a84f3178410883dd2dca593caa142718e56000a135c6e3154503f624780fc84d312b454d426389562a6a12fc51f153509762598a9a84b7164c54d42578b162a6a129c4a11535094624f8a9a849f126c54d424d89322a6a124c4951535091e2498a9a8487124454d424189622a6a0afc43502bd04761d9811c801704e400541df800a077a0e0d365038108fe09488828153014c054423da7c20092033c10d00cd08eeb6e830082c718d40b14239875a0eac53842358cca2542119c5c923ea00cc43e423196ae1aa2117c4a5153506c63ad8024816706c405942159daa3b8c0008f3884275a2c38d420f8626001418c41f78b322a6a062cc3b0d021a0c29586010e521cbc049873503fa440c0a780c5000a183c189902f0a56013c049909d01460a245f4832b03a90296295809303fa440c0a7815d018a001410f834f00e21354036935f00821dac00c84750e7a15ec10985dd01de50d405283950a2a)))) (q (q (ReplayFast.packedGroup 6 0x3ce14396250e9d03b60bb8a5c818f094c12882471b763bcc62a8eec818b38240f18e24815f071405780630a1a031401880c700ba026a063c1c5015e012c28680c50062018c92c865d01da03cc39780c70dee09cc175809b043a54640c88d0510ce4dfa079c1c51f7208bc7d240ed9f2208bc7c340c78ad21ca410a8f3a818b00140a040af826208bc1268f98815b19fc8f340a3800a051203dd0632d7d000672b8e4d1cc20004731406b855a09a41298f0c80c336f41348efe80430ddc001400b8bee0e1a002c00500422a8a002c28f0016001456680e32d2627ca005c025286a0fec0e581b1004a0bf4035800b0b8e0184af28653100d018652882092af5002e03580050016072c17e9693143a2b6c0b0806080d700141fd81cb05fa26bc4d6941f2bc9008603d8025004204cc90c80c7004201ec002860f001602bc0ce856903963aaca918c8b1e0e07a473f40218016163401280c50a56028c03d80af03960a3c0028021018e31d4b7940218c1e0cc40ce85d70ad20bf4651806b1b6631cc0f581e71d7639ac1db835706b60d541a6820f1d6a3b2416d82c10c5a3adc01080ad2dbd01ae30781d7039e2d5ca91806b00da2144886815701da015495683690ac24d7a076d30d0232083a035c1d7039e0c8ca918b570c1e133c0388635261a11d410786ef086a0da4886806b073a1ca4acf8f94818f02bc0058005038206345f68a5f060e1ed2062c25b0015028e2b481cb0016075c0128819039e02bc0ce80050c1e028c0e08eaa8147001403d860f018e15a40e5800b03ae009440c81cf014602bc0ce80c51d55031e01285c9243204dc2ff40c597da1ed43d5818d2ab25bca03dc0e305fa0014147800b015e044c11680c5136e0a3c005807b033a175c01296e70856108c2c68b5b10322cda062cbed10da1ed41d687ab1366305c53b40af83962852051c20500490056006848c801700944ad800b002a14a405140ab82a2490c11a40a5992609a408f40a3804a087c05180e3051e00141de820f082a0294055812f01da03ccb02817a815710d409e822701261b540a381a6814b0094099929d02f5028e071828f014604cc41980ab1521028e14781c5041e10d4012821f0c020ef439482d710ce547c09781cc802b002c4ad8015010e04e4099812f004a0014027821f01461b540b680c681470ed419180af044e0f7c1eb95a103da559a00ac95b00160ed401281fb03fa070c7f881bb036e05b400a914b014a028c6689162814705f40ae800500e2183c0da81270f22028a052c1c302ba0014012852b034a183c0da8126802b0ed401281fd036e070c0b681bb1fe20a3c00a852b2d1a06940a896f70206083a00ac3b5004a07f40db81c302da087c13d83b5004a07f40e1817d03763fc400a80a309760292051c025018a58ea00ac899004a001400a848d0bba079433580ef04ee0e8200ac0690505002e012943512b6080c00580a30049002e101800b004a256c00a873527c10056012828f041e0054294912d00aa4d94a8f4235846e094422e8de88407002c012895b046a14a410142379be6094c7d74203804a18040e5805d04061cd402a93db08dd08d6005802512b614ac0498601040208d423383a5051e0f0c0c28166846b072c012852b012618041018c330401080e2e1807704031cd402a41278ee2049a0dac1cb000a0bf40e0807f00c20632093c1271bd2091c6f0412784d2094c7cc400b804a256c00581270147024c051412781c600940d8828f041e0714895821f0b5e049c07d8edf027a1aac058800503960bf406c81b50df60fec11b8202836b072c1478005141a05e6549811326b5049e012821f051e00140978133011a021c1138c670daa218417082d9024e07e2005c95b03960014005813303fa05e4071d4350049002e4ad80e30126002a093d4b3082a049a005c025001644ca071c95b051e009410781cb03fa070c2e1814f01c606d20f2c13d05125b5a0dac529027905ee0fe81c300aa053c1374007800e06d40bd41cb851e40bc10741c58a5200920e0c28f000a065634f8acc830f09446e0418183023e8412e8de2830308bc1348df0823f0abc6e24115822a3c6208dc5a90b56489a08ac2691b9904369b282550289042e09481ca82130a742fb82a10529041638983ec82030edc3779292818303040808f1104863c72080c4a7049e3c32060cf1b1e1e0924793407d820a098c060406f8ada3bba02cc0791b9900ee03e803a808f1494012403b804a0a9400b803b021a0bf42ee829f0502042402386b700b2120429c89892bee071498192cd2b31016600b8058808f043401d801705fa0a9414f82810212510c03792cd02022a8c02396e482031774240810b05bd01be00b803b2276091402ccaa3213a011e2e38a9f0b1a256a00bc2a505fa005c08f829e802f01640378101054e00ec00b804680b301f401285dd00b200ec0858aa3054e0a2a085c705090257dc4c486b71f85032e1a08e96802f024400b8a9480fb0094292803a80df009401d852500b20a9c5bb828722c61d640234059804a0a9c01d852500b2013c897804680b34754152404785162a8a01dc03b12b6009403783c700b202e4b2e86ef0b8e043417e81e50a66061c02380cb23960d549da810b053d016654f803b12b601e402c82fd053e070408a406f8076256c03c806f00b2) (ReplayFast.packedGroup 6 0x41c9d3966b289a4e2486086d107e62844045812511d9022e3cb87990f363f743d5880b265e5794262404ba05e184c306964d03524b640af8aa300961b8a043c65d053a070401a80af004201aa01ac029000a0c6c306865d0382067c110846d0392001401481350a32068414e806b000a0174067966b0fce430420780cc805319743068615000a08d40b583c5026a06843f380290382146411c9515019e00d2025c05f0b860262014c3c502d61f9c32e860d0c2a00141e281ff26ce07f40b581350382146411c951510e200a2021c2810382446410f8cd70e5e54542b1803f006605bc1364035acd600a60c1803f288d008662a91cb033e1cd40e1401f841a0afa003c007003e008433980f28043001c0218021003e0a82003c0430042007c0e38087000e00a47ce80f3024d00a60218021003e071c04380290986049c7874029838e010c01081b5009e00a2003c1c70086008400f81b5009e001c07984c300531ca42be400f8e5206d2003c0430042007c0e38173010e0264a2680350116042414b8027038e021c00795ef003606d4014805d0cc208d40d8872f024e1a140038ed106d2028417e804b08b6032a050c3e9014203b2045c1b5009e071c2be87290531010e00f81c700be018c04596c10b56067c016c9750531008600f805d038e021c0eb8043012200c401a803303f200840168e911d1e15ec07e82631d2900b62b48111005a3bfa088c1110af608747c641119e0a3c0407ec5770271008602e8043006607e40188091023600d400f81c7010e15a40eb80fd0aee409c2bd813902c60694088802083f705ac39f4111917e1f14826854b022100860d28f11180a008476e41a59cfa098c73b416382c63a1c1318e8882c73b340168ed28273071c33081a524a21a1415a800b02d60f6407390c1063503f60198e79038e021c00f8029006200cc78681fb1c22152c4dd80b711cd010e00f81c7010e026426580f2807723845448a0b14fe00ec3e94029838e021c11081df0a660d441b682af0272026200fc1c7010e007c0ef835125d5007e9af81c7010e15d4767801f038e021c2ba805d1e01007e0b181c7010e15d478e8163038e021c2ba803700ba15a40eb862304024bf4a8c81f9098e03f4027882f0052217400f80428403071c043857503da5b0402784c70ee1010e7ac8e8b1e92426c82d80fc8027087415a8042801f003c009413387f25792025c8df141229f43e98a72804f077c0258027009e071c0998055010e07b42bf806301e651320c6c8ed15222704153949c826706d4394821b009607b40ef8027293e5452025c1b500961cbc0ef82010266073c079810880970634100805d03f2077c09981c7010e013c2a781b506d2012c01a873d0af6541a025c1c70e52012c2be418d8402071c0da804f031a1ca42be84c32a2906360ef81cf040204cc084820100ba07e40ef8133099a15ec39e818d0c2d08060ef820120ce57dc0ff82cb8e6a06d2100c1ff040206d2053c84d014e050a161c00506350af60e08086856b18cc6ed873a8203394c1318e4e804b0404012402f805e0092005c00b004904260848024837f06fc012412b825600920d0c1a100490a1e1438024851b0a3401240d381a60092130c261004906b60d68024855f4a5401242a985520092156cb7700490a8e61f8024846708cc012429f8ac2009209ac135004903860708024853b43d4012404d809a009214bcd4b004903fe07f8024852b43340124045808a0092147d20d0049086e10d8024851719bc01241b383660092078c0f100490a261678024809f013c0124283a77e009213dcc670049019e033802484ef1d3c012425984b20092139c785004909c6752802484df1a9c01241998332009212fd12b0049093e6358024849317e4012424598760092121c7e5004908a6114802484732f540124237a786009211ad1090049089ea178024843f20ac0124215a84a0092104d23b004908169fc80248407458c01241fba3ea00920f9c88d0049079691c802483bf44b401241cfa13a00920e6d0eb0049072e3528024838f176c01241c18bba00920ddc5e1004906de3b18024836b1804012419f8bfa00920b9c5fb004902be2fb8024812717240124087804a021c0498529004a0014352810d011b023478d82471e1d0236126822f1e19021e01281b50a524f84027821f24b244b404981c70cc20234934808702e60874928872f0d0a1d8c36a858103be03bc0cb81ed2b261b4435580af142250140cf41b5804a024c00281c50d4a17ec086810882d305a401241a7804a3ccc789860103d231741388f06832300942de85af0b6e0fbc2e08190834b13d48d841918bfa5b94005418d8c6218e439e417d8af60542079c0f3004902e684080b882f705eca9b8db482f7079c0f08e6c82ef3a842b78f0082db418c92040b98b0602e20a8c4d102a1058660a802482bb5b940124157800a050a0a6d081001a49a201ec005006e00f209ec00f001a00c423e413983da56da09bc07303d607ca099c63b09b104c69af82b90c764762097cfcb1749049e12f88ec8237046c1de96d5024e20ca08dc025037614a408d909c824f122ca269518823311741348fa282030eec33787670dde19a408086cf0e821c446858ce70d09044e76085711f6500f601e81448027004c04c402fa8ae00ba081c42b0299)) (q (ReplayFast.packedGroup 6 0x11c02082090042017400f9259006600a497640418042007c02e80410532450c0fd40418382008411b82548043082400f80050012008405e815d008e0ab42d785b1044201540388453090a07fc0fe814f008212740c981d507b60a4205ec02102d60f140fd874103fe07f43b591cd02a1008605e816b078a082415a82a300421a1205ec0bd097e08d205ec661003e5afc13e401f803e0a8c0b583c5056a4cb400f816b050616ac151821d25b1007e151801f017a01740b587410432001c23b8298817b001c23b81c7044214cc113923114ea07b413f401f878a07f40ff801f054607ec3b8817c803f07f40dc80bd038e0884299801f2c0902f62d78191039d02ee110815d17b902667398eeb1de60564776407380e637141298f1c80a300140288000811f08840ae408d8f26315a030c0bb1c0900ce3198ddb02d61cea007c0c1237e071404c800f0066024c14481e504be01fc00180f5154500ce06080d9018246fc00780f112b600cc0e281b50e6a3c1c0f181eb03d23aac6e38e7f029e130c0478061011a4b6204cc1c5036a00cc05e80c101e2256c34187290e6a026207ac56d0a123c7a04cc2450132071435580e301f6318454080f507f6040c083925316e9041e20e83ab04f21c1c5444103a80a17640cb819d28b6099498a878281331aac11180e3013203d2078c033038a0014165805081330fec55580f10bb2040c04c945a81eb06540bc40c18066071400280c101ea431c083410982121894b668a15013209e2084c9ad1406040ea02819d137903f607e9405147e5b344d640fd96e6280c62b8b6081eb24b401980bd038a001426182bd011e03d408b81f281eb197415c810319ae03f436040c1806607141108109018213242ae872f0369030601981c50cba24b4084810d099e11a43418005047a1ca43978735053e0144088853502ea18643488285018250440e280f50529044614f8221040a062c105832d0c320704a49410d844200cc25d855d0e5e0582084c1c5009d03060e2800501820ae40aa850d25e6133a083c1c5000a133c3f580c90261031e0638eee82070ae480395dc81fb0a140aa4035806a0d82076c00103fe00dc97e40eba1d20aa2072d67911b50376a9c960f297a50143cf9416819f06245a4819b14990306002813e813f027c002809c80cb0c6c0ec820e8093285454f8aab1382040c5514045800a0962015cdc704a63c7c6e38269005601146c08d470c6a0ce2022c0c10056328c03284f51e2602cc0678489008a01243e480ab00f602bc39b40cf994602cc82e84ff09fa22641b0814d014a033a024cca30166417427f84f5008a4d943b887c91c5a3a647a78e651f7a3b140a481e700920d1c5d740cb83fa1cb439a826080cb0194060825d1f3d0196060802b1946019406e80450f92032a032c0c10056019406ec14d0195033e7a78e651f763d747de8e9901523fac29e40658b5a03040158ca300ca032e12e8fb480cb1f248e58064818300ac6518de11be62eb431a846d08e20884006908121f613d40e7402b994611746f08bad048237bc0158df7016734340e084f5211100ae1208def175a328c0158f3b09f647346d9905d1b9e13d405583610ab22a8c6d4825b017d02ae27a91cd008a028e3b8816480571b0c1208def175a328c82e8dcf014615040158da9014b070427a8558814741746e787711b52153401540a18002027204cc407280a50fc0ed80e48003070400081c5000a072c086403380663154000408d8a66054a045c08b1bd609346f8408b84ba094c7d6403380020714051821704424d92000c099000219840464001838a06d4060895b04b6029404c80330e5e1ca439a808b07623b4405580a10001022e0e281b50182256c052808b0146042c05940c18132071400282bd01161cd40bf40a5845e09740528dbe815707140da8129004e020a04cc109042d00ce06d81c5000a050c052803301560af44ad80c103d2071404c8f028183071473d400f838a003a055c0a50156071478740ab838a02941318f26814b0294019c033011b0714046403380660af493d40a5848208bc78882bd12b6029411781e91ced029611780991dfd028604582bd038a0014b38920e81331cd411e408b838a055a005c1c7044214cc005406d82320ada005c00b033d018683c80eb0245010e03684ff02d9009e021802704ea0482013c0270086072423b83a3009b001c04e40438086070c9d9804d2a2a0152026c04303864ecc0e48147015e0184035804d00f607f44ad813717e5013664982691715010e39a804300aa00d483340438e56000c39887350392051c057804d00864ecc043c11f08ba09a4788404d8d2e05440559067009a2a8c039856d1e3901ce22e81868087059403d96bf014a06fc8334027838a022c01381c10132085c084804f0e5216040214027836e072404580992d7e085c08487350c62009c07d8072804f0724002821706fa487430781c102d25afc013895b0af601b40858145010e58e4a8a873c81370f4c09d408b8132022c0604099807a490a045c92d0539021e277809a80e71a848ec80dc8097071c11083968087001492c824b028500d611081ce8043197414e81c1006a02bc01080290cc6197c0028087041e0c6c397802f019e010c002829d063600bc067820f205e066402e80730392049c17e804b01b6) (q (ReplayFast.packedGroup 6 0x9c0394007854a0012001c00700060026551825b12b5000e000800700ba002400c800301a2123430691ab010d000e015800700ba0f0c1de8019010e000497984fd003e13fc44c800305560b0c032803f1aaa072400a4003803e083c00280170006043a015c019000e009c01a8054804f01740504007800e00ac395816b00320004057814708ee0134244848b09fe13f40138087005e423c03d83e100ca039a017d5cd014500ae0008477009a000409380191e4e11746e140078032071c0158007043e3432003c057000d00ae0008477009a021a00cc01900ba1cd4399800703de08a43e4811480330014050873500b2256a007c22120c6090a002c8ed000307140e081cb005e000401e9064800300ac00081c5051e00140e080f3051200644ad81cb009100160e081c5005e183c06193b1000205742d885af051206d40e58005011200643978735001e2624879868f0986051407b82b105660324b589650805f00040ae85b10b5e07140e08289009e06d414782450032256c0e58005011200ac020802f028605142a4963b01de03ec11587290e5e1cd401880f71b420e8439c92e901ae11044fb402f808207140008005006e1aac00780452c4a1af4028802f107a3bc2017c001038a07040e5828900c6001407080b101e605742d885af051e091400c895b011200ac029802f0296443401c8095019e3a7c71980ad1d5100be0ee81e9005e03f42c683c916e60a4c5ac4063803207140c788850295014e9b580d880a3010401b800f000207140e081cb0512001402280e10d7a58940ae85b10b5e00644ad80891c8a069c7998ef51cfe02b40c78d57007100de020827b025200da022c1c5000201040e08289051e09140e5800500561aac00780f32c4a0504058801912b604245484041838a0a3c00081c1039600f423a8041097a07cc14e80fb2215010600c895b038a0704144802b000200f40e584750c6a57dc1478048806f0714041402b849e0714000828f005616b400c902f037600140078359221601145e280f9050e022428890cb0c96490453680370082014400c895b038a001441e81a680a307140028ef0808300644ad81c500820b1c71e805109ce3902028c1c5034d01067718ee109ce3b7201bc0051c6239c41638e7280630714002814302160512015c1c50399003639581b4800f000400380210139001e003808b030200340158fb704ba37d2015c45d048237c2006c14d04921f22003c031001a001c0158037057611741298fb0806f01040368147006e02cc82e80a500a211746e88dfb017e36aa028cfbf1ea202fc74d4041977611746c4403781560d82015c031001a01b400380410ae22a8c0e3915326be419c9b2802b1a1a01042b8806d0ee200da020cdfd08ba3f0201bc03708ba37ec6e88dab0102021201bcfbf1ea238bc74d829b010900c6006806d028e001c0bd8fed04b6078455182bb177602ac39b400d801a11dc003856f00622a8a006c00d00622a8cb7b81128067007c4ad4031843a160a006c0e9006600340189082806749a4074803304d200c40038aa30ae25bdc6fe4033800e00cc55185712dee3e9a019c0071bc60784018c0cb12b5001e0198ec3008e001c76380331d8631f463f826304a2117475f8ec1035a36d2003c0331d8600dc2658c551d7e091c7608031000e496201bc0331d86011c6da8c7d18fe09a41298ebf1d821f240a682210c6d00ce28d81b48063071404e8db504d2117475f8ec7239605ec4ad4011802200c4119402f96be2db40468a00805310241e0842d06461c4c28381050426535a001c45d1b7600cc00c80030122049a001c05d000600bc04c805d003200bc97e84bd0066146c14b81c101d60a740e58131005100ce0178041000600dc02e80470065010601b84c71de100de02e8003005e01040288f770066094401b84711ee218341d1405180a200bc0764051800601f427e84ff0082000c03e83a30c8e22648a18aa3004207c40e480530202098c02840539ece3dfc7298f811eaa3d847be837700a60b4413387cd0f9e21943138689231e1bd435840519ece3d4c7b580a91fd221547b78d6b004e3da2020c003005e001c095847700f9000e0018aa3000e11dc0208ef10996031a020c0190a36049c0da804f00e9000e62a8eed000615a492c82471ddd000e265856924b206d4394806f000500ce7b28f771ebe0564746402f83da008200cc01f000a071415e8001109a01440a181b5014e03c40388c9d00d2006407183c3077a1cac0178185035e086a017c01f00a20ef41e1822d01c60e940b34029803e035418d8028804301043798021036e0af401780330012007c47689c1142a2aac3fe8a9080670a3401940418066024402e81f9057a034c0048aa30dc6018c0208761204e02d4b1591168083000c00f82bd0066034c5518021036e01740178041007601dc2b88ea080ef0de41bb8e9e80c7023c019c2bd0066018c02e8564808301741d04033804200cc394858304d500ce14c807708de417423880bb14ea18fc551812d24b601743f78176805f2f1492a81bb04220f4c0198093005e4aa2019c1bb1806007c107805d03f2495406f82112cd2026c46e802981ca056a010c1b5008e008401481c1043e095414c914300ba1cfa014c1b50042496455186e309965bda010c007050611dc190401f846a) (ReplayFast.packedGroup 5 0x9800900020a3c0d8826f008e2a8c12b80188003024c000800700062aac02380931382001420f94910f523f7444b8015154617543aa86ab0406036c4248a14800700140498007001a088400180110016524400a87a91546225c12d82570356303c512802312b5002e4fe89ad03ee002c0074015800a07042d594910f52311450a4011801a024c5018a5100222c52006c00501260b0416480151405001e00289f316c2005c51f4001800a16ac049902f0002256c00c800713e62d8457f954708521ea444b858d154607dc13b94ed225d001e002902f003200044ad85ab0126001c0e88a0313b25a1ca2983490db226bc53d81bd150e16341d58aa30036000c023800d225d006e1078eea800f0014164800716290066002822101262d6458682c913f90006000902f2ad208ec049818c802b024c00d89ac801300040ae8127042a004c004801500320074012801f00421892012ca4f000900860e08005003e105c16284f71fc5007e002949d140500760048013042a057400a8019000e270200dc0052a722762003c005083e001ca4e4019800a27cc5b08019044a005e1728016803328fc003800503820004aa387a9112e02dc09387a1025e036c03c8fe312b610dc00d801c802b085400982c1205e00544f98017800a3284aa38b61147e1a6434e87a90f6217642158897112a1d543a98701246d0056817815d042a270450a8011800a0004a4887ab100e1ea405b8003002604cc17e8aab0cee575c01d400f800a56a43dd88a10f6a222c2ec80dc8017256c0cb80188013057400880090002001400a8147040e089c0ef800b0096003c27a872900e500460e08001000a005400b815d04e6067c0b9801f00221b7404b805f0059007e0e0800502ba05cc00a895b00f209cc0a382070006074c0358dbd00862fca00bc15d0013001400a8008801f003cae6400b8016077a008c13d0021005600f80668027004c1518002802707040b5821f05460704019801702d609c400f80150042063cad781b3207a004cb7b80b8804305ac01981d3003e027a00ac001003e02740b58015010d005e0b580170e2607ec15a873b054600a434286610486033200bc025038200040108017006605ac138801f01aa034422b811d1c0205c40d1402582d6584c0e08021002e00cc0b582711546183c01280c503ea01fa012c00100b607d4551402183820004019842d02d609c400f8ff5051606cc22c80f701fe102c11f80e500c1005e00f80170066074c0e0801f16ae05ac1388231004a424200cc02103f9005e00095bb0245005600187c91a1a1d02001c0190006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36029 : (runProg 6 (evenMask 217) (s36029,get4 s36029 0) p36029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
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
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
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
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h56 h62 h64 h80 h84 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4297 u20 20) u56 56) u84 84) u120 120)
  have u81 := (R (R (R (R Z4298 u20 20) u56 56) u84 84) u120 120)
  have u33 := (R (R (R (R Z4299 u20 20) u56 56) u84 84) u120 120)
  have u97 := (R (R (R (R Z4300 u20 20) u56 56) u84 84) u120 120)
  have u38 := (R (R (R (R (R Z5386 u20 20) u56 56) u84 84) u102 102) u120 120)
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have good : Claims4 f s36029 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z618,(R (R Z5179 u56 56) u120 120),Z618,Z618⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6112 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6889,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z165 u20 20),Z3857,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1070 93),(R (R Z5353 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1796 103),(R (R Z6294 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2662 124),(R (R Z7199 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4819,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1204,Z5541,Z1204,Z1204⟩,⟨(R u103 Z2013 103),Z6442,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z3024 u60 60),(R (R Z7435 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z501,Z5005,Z501,Z501⟩,⟨Z1383,Z5958,Z1383,Z1383⟩,⟨(R Z2238 u108 108),Z6656,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3351,Z7676,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z721 u80 80),Z5228,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),Z6154,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),Z6982,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z194,Z3885,Z194,Z194⟩,⟨Z1120,(R (R Z5402 u20 20) u84 84),Z1120,Z1120⟩,⟨(R u44 Z1827 44),(R (R Z6328 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7296 u16 16) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z372,Z4858,Z372,Z372⟩,⟨(R Z1278 u17 17),Z5607,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u38 Z2045 38),Z6488,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3051,(R (R Z7458 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z524,Z5059,Z524,Z524⟩,⟨Z1410,Z5994,Z1410,Z1410⟩,⟨(R (R u44 Z2267 44) u60 60),Z6736,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3417,(R Z7747 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z776,Z5267,Z776,Z776⟩,⟨Z1604,Z6190,Z1604,Z1604⟩,⟨(R u113 Z2557 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z275,Z4757,Z275,Z275⟩,⟨Z1148,Z5447,Z1148,Z1148⟩,⟨Z1851,Z6360,Z1851,Z1851⟩,⟨(R Z2835 u120 120),(R Z7369 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4921 u20 20) u84 84),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1321,Z5671,Z1321,Z1321⟩,⟨Z2136,Z6540,Z2136,Z2136⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z554,(R (R (R (R Z5084 u20 20) u56 56) u84 84) u120 120),Z554,Z554⟩,⟨(R u124 Z1452 124),Z6036,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2325 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3489,(R Z7842 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5327 u20 20) u84 84),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1712,Z6242,Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z7149,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z317,(R (R Z4787 u20 20) u84 84),Z317,Z317⟩,⟨Z1183,Z5498,Z1183,Z1183⟩,⟨(R u38 Z1928 38),Z6404,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u62 Z2965 62),(R (R Z7415 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z472,Z4960,Z472,Z472⟩,⟨Z1353,(R (R Z5749 u56 56) u120 120),Z1353,Z1353⟩,⟨(R Z2185 u108 108),Z6584,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3263,Z7637,Z3263,Z3263⟩⟩,⟨⟨(R u44 Z574 44),Z5120,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1491 93),Z6068,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),Z6843,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5195 u20 20) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z6120,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2496 49),Z6927,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z174,Z3873,Z174,Z174⟩,⟨(R u93 Z1083 93),(R (R Z5362 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1808 103),(R (R Z6301 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2682 49),Z7209,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4828,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1229,Z5550,Z1229,Z1229⟩,⟨(R u103 Z2020 103),Z6454,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u124 Z3030 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z505,Z5011,Z505,Z505⟩,⟨Z1392,Z5968,Z1392,Z1392⟩,⟨(R u44 Z2243 44),(R Z6670 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3357,Z7694,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z742,Z5235,Z742,Z742⟩,⟨(R u29 Z1568 29),Z6164,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2529 49),Z6992,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4735 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1133,(R (R Z5411 u20 20) u84 84),Z1133,Z1133⟩,⟨Z1831,(R (R Z6336 u16 16) u80 80),Z1831,Z1831⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z7301 u16 16) u80 80),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z380,(R (R Z4885 u56 56) u120 120),Z380,Z380⟩,⟨(R u93 Z1292 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2065 103),Z6500,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3083 124),(R (R Z7463 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z536,Z5063,Z536,Z536⟩,⟨Z1416,Z6006,Z1416,Z1416⟩,⟨(R u109 Z2313 109),Z6759,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3451,Z7770,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z5294 u56 56) u120 120),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6198,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z4769,Z285,Z285⟩,⟨Z1155,Z5457,Z1155,Z1155⟩,⟨Z1860,Z6368,Z1860,Z1860⟩,⟨(R Z2916 u61 61),Z7389,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u1 Z408 1),Z4936,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,(R (R Z5694 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u44 Z2150 44),Z6554,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7492,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z558,Z5091,Z558,Z558⟩,⟨(R u29 Z1468 29),(R (R Z6044 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z979,(R (R Z5334 u20 20) u84 84),Z979,Z979⟩,⟨Z1753,Z6254,Z1753,Z1753⟩,⟨(R u113 Z2614 113),Z7177,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4793 u20 20) u84 84),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1191,Z5514,Z1191,Z1191⟩,⟨(R u38 Z1937 38),Z6414,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2982,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z483,Z4968,Z483,Z483⟩,⟨Z1357,(R (R Z5785 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2189,Z6596,Z2189,Z2189⟩,⟨(R (R Z3314 u120 120) u126 126),Z7647,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u44 Z581 44),Z5127,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1495 93),Z6080,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6851,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z5201 u20 20) u84 84),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1532 93),Z6132,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z182,Z3877,Z182,Z182⟩,⟨Z1102,(R (R (R (R Z5369 u20 20) u56 56) u84 84) u120 120),Z1102,Z1102⟩,⟨Z1819,(R (R Z6308 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2719 113),Z7239,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z356,Z4838,Z356,Z356⟩,⟨(R Z1248 u84 84),(R (R Z5573 u56 56) u120 120),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 Z2025 103),Z6462,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z3034 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z509,(R (R Z5038 u56 56) u120 120),Z509,Z509⟩,⟨Z1400,Z5976,Z1400,Z1400⟩,⟨(R u44 Z2249 44),Z6704,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3384,Z7707,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z748 u16 16),Z5246,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z4741,Z247,Z247⟩,⟨Z1140,(R (R Z5427 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u44 Z1835 44),(R (R Z6344 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2813 u39 39),(R (R Z7305 u16 16) u80 80),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z386,(R (R Z4905 u20 20) u84 84),Z386,Z386⟩,⟨Z1307,(R (R Z5643 u56 56) u120 120),Z1307,Z1307⟩,⟨(R Z2107 u33 33),Z6516,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u124 Z3091 124),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z543,(R (R Z5074 u20 20) u84 84),Z543,Z543⟩,⟨(R (R Z1438 u20 20) u60 60),Z6016,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2317 109),Z6771,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3458,(R Z7786 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3769,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z927,(R (R Z5309 u56 56) u120 120),Z927,Z927⟩,⟨Z1641,Z6212,Z1641,Z1641⟩,⟨(R u49 Z2586 49),Z7110,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4773,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1167,Z5466,Z1167,Z1167⟩,⟨(R Z1868 u108 108),Z6386,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2933 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4941 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,(R (R Z5713 u56 56) u120 120),Z1342,Z1342⟩,⟨(R Z2161 u46 46),Z6562,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7556 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z562,Z5104,Z562,Z562⟩,⟨(R (R u29 Z1483 29) u61 61),Z6052,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2385 45),(R Z6805 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3503⟩⟩,⟨⟨⟨Z139,Z3843,Z139,Z139⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5340 u20 20) u84 84),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1761 u97 97) u102 102),Z6262,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2626,(R (R Z7189 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z331,Z4799,Z331,Z331⟩,⟨Z1195,Z5525,Z1195,Z1195⟩,⟨(R (R u38 Z1948 38) u46 46),Z6426,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R Z2997 u126 126),(R (R Z7426 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z491,Z4978,Z491,Z491⟩,⟨Z1363,(R (R Z5843 u56 56) u120 120),Z1363,Z1363⟩,⟨(R u44 Z2199 44),Z6612,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3320,Z7652,Z3320,Z3320⟩⟩,⟨⟨Z599,Z5142,Z599,Z599⟩,⟨(R u93 Z1499 93),Z6090,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u44 Z2440 44),(R Z6862 u64 64),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3639,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z715,Z5208,Z715,Z715⟩,⟨(R u29 Z1554 29),Z6140,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3881,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1111,(R (R Z5377 u20 20) u84 84),Z1111,Z1111⟩,⟨(R u44 Z1823 44),(R (R Z6316 u16 16) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u62 (R u38 Z2742 38) 62),Z7278,(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩⟩,⟨⟨Z363,Z4848,Z363,Z363⟩,⟨(R (R Z1252 u84 84) u120 120),Z5598,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u103 Z2029 103),Z6476,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3042,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z515,(R (R Z5047 u56 56) u120 120),Z515,Z515⟩,⟨Z1406,Z5986,Z1406,Z1406⟩,⟨(R u44 Z2257 44),Z6719,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3393,Z7736,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z771 u80 80),Z5258,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1592 93),Z6182,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2553 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u38 Z263 38),Z4750,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1144,Z5436,Z1144,Z1144⟩,⟨Z1845,Z6352,Z1845,Z1845⟩,⟨(R u103 Z2830 103),Z7345,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z398,Z4910,Z398,Z398⟩,⟨Z1315,Z5657,Z1315,Z1315⟩,⟨(R u109 Z2121 109),Z6528,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3100 124),(R (R Z7480 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z547,(R (R Z5078 u20 20) u84 84),Z547,Z547⟩,⟨Z1445,Z6024,Z1445,Z1445⟩,⟨(R u109 Z2321 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3464,(R Z7811 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3795,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5316 u20 20) u84 84),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1655 u80 80),Z6228,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2590 49),Z7128,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z299 u102 102),Z4783,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1178,Z5488,Z1178,Z1178⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6394,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2946,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4947 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1348,(R (R Z5734 u56 56) u120 120),Z1348,Z1348⟩,⟨Z2180,Z6570,Z2180,Z2180⟩,⟨Z3242,Z7599,Z3242,Z3242⟩⟩,⟨⟨Z567,(R (R Z5111 u56 56) u120 120),Z567,Z567⟩,⟨(R u93 Z1487 93),Z6060,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),Z6831,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3521⟩⟩,⟨⟨⟨Z159,Z3853,Z159,Z159⟩,⟨Z1042,(R (R Z5346 u20 20) u84 84),Z1042,Z1042⟩,⟨(R (R Z1786 u33 33) u39 39),Z6284,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7193 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u103 Z335 103),Z4806,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1199,Z5532,Z1199,Z1199⟩,⟨(R u103 Z2007 103),Z6434,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z3018,(R (R Z7431 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z497,Z4990,Z497,Z497⟩,⟨Z1370,Z5938,Z1370,Z1370⟩,⟨Z2231,Z6620,Z2231,Z2231⟩,⟨Z3325,Z7662,Z3325,Z3325⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5153 u56 56) u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),(R Z6098 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2482 u108 108),(R Z6877 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z5189 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z6114,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6893,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z166 u20 20),Z3861,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1076 93),(R (R Z5357 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1797 103),(R (R Z6296 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2668 124),(R (R Z7200 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z343,(R (R Z4822 u56 56) u120 120),Z343,Z343⟩,⟨Z1209,Z5544,Z1209,Z1209⟩,⟨(R u103 Z2015 103),Z6444,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 Z3026 124),(R (R Z7436 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z502,Z5006,Z502,Z502⟩,⟨Z1388,Z5960,Z1388,Z1388⟩,⟨(R Z2239 u108 108),Z6658,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3352,(R Z7681 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z722,Z5230,Z722,Z722⟩,⟨(R u29 Z1565 29),Z6156,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),Z6984,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1122,(R (R (R (R Z5404 u20 20) u56 56) u84 84) u120 120),Z1122,Z1122⟩,⟨Z1828,(R (R Z6330 u16 16) u80 80),Z1828,Z1828⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7297 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z377 u16 16),Z4861,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1281 93),Z5610,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,Z6494,Z2048,Z2048⟩,⟨(R u124 Z3079 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z525,Z5060,Z525,Z525⟩,⟨Z1411,Z5996,Z1411,Z1411⟩,⟨(R (R u44 Z2268 44) u60 60),Z6740,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3422,(R Z7758 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,(R (R Z5273 u56 56) u120 120),Z883,Z883⟩,⟨Z1606,Z6192,Z1606,Z1606⟩,⟨(R u113 Z2558 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z4761,Z276,Z276⟩,⟨Z1151,Z5448,Z1151,Z1151⟩,⟨Z1854,Z6362,Z1854,Z1854⟩,⟨(R u49 Z2895 49),(R Z7376 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z404 u80 80),Z4923,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1322,Z5687,Z1322,Z1322⟩,⟨(R u44 Z2138 44),Z6546,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7486 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z555,(R (R Z5087 u20 20) u84 84),Z555,Z555⟩,⟨(R u124 Z1455 124),Z6038,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2326 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3820,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5328 u20 20) u84 84),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u38 Z1723 38),Z6246,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2605 113),Z7150,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z321,(R (R Z4788 u20 20) u84 84),Z321,Z321⟩,⟨Z1184,(R (R Z5505 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u38 Z1931 38),Z6408,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2970 u60 60),(R (R Z7418 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z475,(R (R Z4962 u56 56) u120 120),Z475,Z475⟩,⟨Z1354,(R (R Z5770 u56 56) u120 120),Z1354,Z1354⟩,⟨(R Z2186 u108 108),Z6586,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3296 124),Z7643,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u44 Z575 44),Z5121,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1492 93),Z6070,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6847 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3617,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5196 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z6122,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z6932 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z176,Z3874,Z176,Z176⟩,⟨(R Z1091 u81 81),(R (R Z5363 u20 20) u84 84),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u103 Z1809 103),(R (R Z6302 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2708 113),Z7218,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z347,Z4831,Z347,Z347⟩,⟨Z1230,Z5566,Z1230,Z1230⟩,⟨(R u103 Z2021 103),Z6456,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3031 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z506,Z5014,Z506,Z506⟩,⟨Z1394,(R (R Z5970 u16 16) u80 80),Z1394,Z1394⟩,⟨(R u44 Z2244 44),Z6676,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3359,(R Z7696 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z745 u16 16),Z5236,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1569 29),(R Z6165 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2530 49),Z7011,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4737,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1134,(R (R (R (R Z5414 u20 20) u56 56) u84 84) u120 120),Z1134,Z1134⟩,⟨(R u44 Z1832 44),(R (R Z6340 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2787,(R (R Z7302 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z382,Z4888,Z382,Z382⟩,⟨(R u93 Z1293 93),Z5637,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2074,Z6502,Z2074,Z2074⟩,⟨(R u124 Z3085 124),(R (R Z7464 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z539,Z5066,Z539,Z539⟩,⟨Z1419,Z6008,Z1419,Z1419⟩,⟨(R u109 Z2314 109),(R Z6763 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3452,Z7771,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z907 u17 17) u20 20),Z5297,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6200,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z287,Z4770,Z287,Z287⟩,⟨Z1158,Z5458,Z1158,Z1158⟩,⟨Z1863,Z6378,Z1863,Z1863⟩,⟨(R u113 Z2921 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4938 u20 20) u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1335,(R (R Z5704 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u44 Z2151 44),Z6556,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7530 u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z559,Z5096,Z559,Z559⟩,⟨(R u29 Z1469 29),Z6046,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2362 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3824,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z980,(R (R Z5335 u20 20) u84 84),Z980,Z980⟩,⟨Z1754,Z6256,Z1754,Z1754⟩,⟨(R u113 Z2615 113),Z7183,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z328,(R (R Z4794 u20 20) u84 84),Z328,Z328⟩,⟨Z1192,(R (R Z5517 u56 56) u120 120),Z1192,Z1192⟩,⟨(R u38 Z1940 38),Z6416,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u124 Z2986 124),(R (R Z7423 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z486,Z4969,Z486,Z486⟩,⟨Z1358,Z5838,Z1358,Z1358⟩,⟨(R u44 Z2193 44),(R Z6600 u64 64),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3317,Z7648,Z3317,Z3317⟩⟩,⟨⟨(R u44 Z585 44),Z5131,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1496 93),Z6084,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6855 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z695 u16 16) u46 46),(R (R Z5203 u20 20) u84 84),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1534 93),Z6134,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z185,Z3878,Z185,Z185⟩,⟨Z1106,(R (R Z5372 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u44 Z1820 44),(R (R Z6310 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2720 113),Z7240,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z357,Z4839,Z357,Z357⟩,⟨(R (R Z1249 u84 84) u120 120),Z5576,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u103 Z2026 103),Z6464,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z3035 124),(R (R Z7448 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z510,Z5041,Z510,Z510⟩,⟨Z1401,Z5978,Z1401,Z1401⟩,⟨(R u44 Z2251 44),(R Z6708 u64 64),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3385,(R Z7711 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z750,Z5251,Z750,Z750⟩,⟨(R u93 Z1583 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2550 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u38 Z256 38),Z4744,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1141,Z5430,Z1141,Z1141⟩,⟨(R u44 Z1836 44),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u103 Z2827 103),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z391,Z4906,Z391,Z391⟩,⟨Z1309,(R (R Z5649 u56 56) u120 120),Z1309,Z1309⟩,⟨(R u109 Z2110 109),Z6518,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3093 124),(R (R Z7474 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z544,(R (R Z5075 u20 20) u84 84),Z544,Z544⟩,⟨Z1440,Z6018,Z1440,Z1440⟩,⟨(R u109 Z2318 109),Z6774,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3460,(R Z7796 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z929,(R (R Z5313 u20 20) u84 84),Z929,Z929⟩,⟨Z1650,Z6216,Z1650,Z1650⟩,⟨(R u49 Z2587 49),Z7112,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4774,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1169,Z5467,Z1169,Z1169⟩,⟨(R Z1869 u108 108),Z6388,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2934 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4942 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1344,Z5716,Z1344,Z1344⟩,⟨Z2170,Z6564,Z2170,Z2170⟩,⟨(R (R Z3234 u61 61) u64 64),Z7568,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z563,Z5105,Z563,Z563⟩,⟨(R u93 Z1484 93),Z6054,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z6821,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z3847,Z141,Z141⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5341 u20 20) u84 84),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1762 u97 97),Z6276,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2628,(R (R Z7190 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z332,Z4801,Z332,Z332⟩,⟨Z1196,Z5526,Z1196,Z1196⟩,⟨(R (R u38 Z1950 38) u46 46),Z6428,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2999,(R (R Z7428 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z492,Z4980,Z492,Z492⟩,⟨Z1364,(R (R Z5849 u56 56) u120 120),Z1364,Z1364⟩,⟨Z2205,Z6614,Z2205,Z2205⟩,⟨Z3321,Z7654,Z3321,Z3321⟩⟩,⟨⟨Z605,(R (R Z5144 u56 56) u120 120),Z605,Z605⟩,⟨Z1500,Z6092,Z1500,Z1500⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6869,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨Z35,Z3641,Z35,Z35⟩,⟨(R Z718 u80 80),Z5212,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),Z6146,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,Z6974,Z2522,Z2522⟩⟩,⟨⟨(R Z191 u84 84),Z3882,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1114,(R (R (R (R Z5378 u20 20) u56 56) u84 84) u120 120),Z1114,Z1114⟩,⟨Z1824,(R (R Z6318 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u38 Z2744 38),(R Z7282 u64 64),(R u38 Z2744 38),(R u38 Z2744 38)⟩⟩,⟨⟨Z365,Z4849,Z365,Z365⟩,⟨(R (R Z1253 u84 84) u120 120),Z5601,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2030,Z6478,Z2030,Z2030⟩,⟨Z3043,(R (R Z7453 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨Z518,(R (R Z5053 u56 56) u120 120),Z518,Z518⟩,⟨Z1407,Z5988,Z1407,Z1407⟩,⟨(R u44 Z2260 44),Z6723,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3395,(R Z7740 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z772 u80 80),Z5261,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),Z6184,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u38 Z265 38),Z4751,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1145,(R (R Z5439 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1847,Z6354,Z1847,Z1847⟩,⟨Z2831,Z7348,Z2831,Z2831⟩⟩,⟨⟨(R Z400 u80 80),Z4911,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1316,(R (R Z5659 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z6534,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7481 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z548,(R (R Z5081 u20 20) u84 84),Z548,Z548⟩,⟨(R u124 Z1446 124),(R Z6026 u64 64),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2322 109),(R (R Z6781 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,Z7833,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5317 u20 20) u84 84),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1656 u80 80),(R (R Z6236 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2591 49),Z7129,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,(R (R Z4784 u20 20) u84 84),Z300,Z300⟩,⟨Z1179,(R (R Z5490 u56 56) u120 120),Z1179,Z1179⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6396,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2952 62),(R (R Z7411 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z455,(R (R (R (R Z4948 u20 20) u56 56) u84 84) u120 120),Z455,Z455⟩,⟨Z1349,Z5737,Z1349,Z1349⟩,⟨Z2182,Z6572,Z2182,Z2182⟩,⟨Z3258,(R Z7611 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z568,Z5114,Z568,Z568⟩,⟨(R u93 Z1488 93),Z6062,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),(R Z6838 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3527⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u29 Z1044 29),(R (R (R (R Z5348 u20 20) u56 56) u84 84) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6288,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7194 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4809 u56 56) u120 120),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1200,Z5535,Z1200,Z1200⟩,⟨(R u103 Z2008 103),Z6436,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z3020 u60 60),(R (R Z7432 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z498,(R (R Z4998 u56 56) u120 120),Z498,Z498⟩,⟨Z1376,Z5946,Z1376,Z1376⟩,⟨Z2235,Z6622,Z2235,Z2235⟩,⟨Z3328,Z7665,Z3328,Z3328⟩⟩,⟨⟨(R Z615 u108 108),Z5172,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6102,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6882 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z5193 u20 20) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6116,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2490 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3866,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1077 93),(R (R Z5358 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1798 103),(R (R Z6298 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u103 Z344 103),Z4825,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1215,Z5545,Z1215,Z1215⟩,⟨(R u103 Z2016 103),(R Z6446 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3028 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z503,Z5007,Z503,Z503⟩,⟨Z1389,Z5962,Z1389,Z1389⟩,⟨(R Z2240 u108 108),Z6660,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3353,Z7689,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z724,(R (R Z5231 u56 56) u120 120),Z724,Z724⟩,⟨(R u29 Z1566 29),Z6160,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2527 49),Z6987,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4733,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1124,(R (R Z5407 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u44 Z1829 44),(R (R Z6332 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z7298 u16 16) u80 80),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z378 u16 16),Z4862,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1286 93),Z5611,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2061 103),Z6496,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3080 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z531,Z5061,Z531,Z531⟩,⟨Z1413,Z5998,Z1413,Z1413⟩,⟨(R u45 Z2303 45),Z6748,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3424,(R Z7762 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,⟨(R (R Z904 u17 17) u20 20),Z5276,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1627 u16 16),Z6194,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2574,(R (R Z7077 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z281,(R (R Z4764 u56 56) u120 120),Z281,Z281⟩,⟨Z1152,(R (R Z5450 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1856,Z6364,Z1856,Z1856⟩,⟨(R u49 Z2901 49),Z7383,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z405 u80 80),Z4926,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1323,(R (R Z5689 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u44 Z2139 44),Z6548,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z556,Z5088,Z556,Z556⟩,⟨(R u124 Z1458 124),Z6040,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2328 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5329 u20 20) u84 84),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1736 u33 33),Z6248,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2612 113),Z7158,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4789 u20 20) u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1186,Z5510,Z1186,Z1186⟩,⟨(R u38 Z1934 38),Z6410,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u124 Z2975 124),(R (R Z7419 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z477,Z4966,Z477,Z477⟩,⟨Z1355,Z5773,Z1355,Z1355⟩,⟨Z2187,Z6588,Z2187,Z2187⟩,⟨(R u124 Z3297 124),Z7644,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z579,(R (R Z5123 u56 56) u120 120),Z579,Z579⟩,⟨(R u93 Z1493 93),Z6072,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z6848,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5197 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z6128,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2506 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z178,Z3875,Z178,Z178⟩,⟨Z1095,(R (R Z5366 u20 20) u84 84),Z1095,Z1095⟩,⟨(R Z1815 u97 97),(R (R Z6304 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2713 113),Z7230,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z353,(R (R Z4834 u56 56) u120 120),Z353,Z353⟩,⟨Z1235,(R (R Z5568 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u103 Z2022 103),Z6458,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3032 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z507,(R (R Z5017 u56 56) u120 120),Z507,Z507⟩,⟨Z1395,(R (R Z5972 u16 16) u80 80),Z1395,Z1395⟩,⟨(R u44 Z2246 44),Z6680,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3373,Z7699,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z746 u16 16),Z5240,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1580 93),Z6170,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),Z7022,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4738,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1135,Z5421,Z1135,Z1135⟩,⟨(R u44 Z1833 44),(R (R Z6341 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2802,(R (R Z7303 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z383,(R (R Z4890 u56 56) u120 120),Z383,Z383⟩,⟨(R u93 Z1299 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6504,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3087 124),(R (R Z7465 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z541,(R (R Z5069 u56 56) u120 120),Z541,Z541⟩,⟨Z1425,Z6012,Z1425,Z1425⟩,⟨(R u109 Z2315 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3455,(R Z7775 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z908 u17 17),(R (R Z5299 u56 56) u120 120),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6202,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2578 49),Z7099,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,Z4771,Z290,Z290⟩,⟨Z1160,(R (R Z5460 u56 56) u120 120),Z1160,Z1160⟩,⟨(R Z1865 u108 108),Z6380,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2927 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4939 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1336,Z5710,Z1336,Z1336⟩,⟨(R u44 Z2152 44),Z6558,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7538 u64 64),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z560,(R (R Z5098 u56 56) u120 120),Z560,Z560⟩,⟨(R u29 Z1473 29),Z6048,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z981,(R (R (R (R Z5336 u20 20) u56 56) u84 84) u120 120),Z981,Z981⟩,⟨(R (R Z1759 u97 97) u102 102),Z6258,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u113 Z2616 113),(R Z7187 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z329,(R (R (R (R Z4795 u20 20) u56 56) u84 84) u120 120),Z329,Z329⟩,⟨Z1193,Z5521,Z1193,Z1193⟩,⟨(R u38 Z1943 38),Z6418,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u124 Z2987 124),(R (R Z7424 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z488,Z4972,Z488,Z488⟩,⟨Z1359,(R (R Z5839 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u44 Z2197 44),Z6606,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3318,Z7649,Z3318,Z3318⟩⟩,⟨⟨Z593,Z5138,Z593,Z593⟩,⟨(R u93 Z1497 93),Z6086,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),Z6857,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z696 u46 46),(R (R (R (R Z5204 u20 20) u56 56) u84 84) u120 120),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1552 u126 126),Z6136,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2512 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3879,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1107,(R (R Z5375 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1821,(R (R Z6312 u16 16) u80 80),Z1821,Z1821⟩,⟨Z2731,Z7242,Z2731,Z2731⟩⟩,⟨⟨Z359,Z4842,Z359,Z359⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5583 u56 56) u120 120),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u103 Z2027 103),Z6470,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z3037,(R (R Z7450 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z511,(R (R Z5043 u56 56) u120 120),Z511,Z511⟩,⟨Z1402,Z5980,Z1402,Z1402⟩,⟨(R u44 Z2253 44),Z6713,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3386,(R Z7726 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3729,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z767,(R (R Z5254 u56 56) u120 120),Z767,Z767⟩,⟨(R u93 Z1590 93),Z6178,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z261,Z4745,Z261,Z261⟩,⟨Z1142,Z5432,Z1142,Z1142⟩,⟨Z1837,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1837,Z1837⟩,⟨Z2828,Z7315,Z2828,Z2828⟩⟩,⟨⟨Z392,Z4907,Z392,Z392⟩,⟨Z1310,Z5653,Z1310,Z1310⟩,⟨(R u109 Z2115 109),Z6520,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3096 124),(R (R Z7477 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z545,(R (R Z5076 u20 20) u84 84),Z545,Z545⟩,⟨Z1442,Z6020,Z1442,Z1442⟩,⟨(R u109 Z2319 109),(R Z6778 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3462,Z7803,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5314 u20 20) u84 84),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1653 u80 80),Z6218,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2588 49),Z7113,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4777,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1172,(R (R Z5469 u56 56) u120 120),Z1172,Z1172⟩,⟨(R Z1870 u108 108),Z6390,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2939 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4945 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1345,Z5732,Z1345,Z1345⟩,⟨Z2171,(R Z6566 u64 64),Z2171,Z2171⟩,⟨(R (R Z3235 u61 61) u64 64),Z7572,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z564,Z5108,Z564,Z564⟩,⟨(R u93 Z1485 93),Z6056,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z6823,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3506⟩⟩,⟨⟨⟨Z146,Z3850,Z146,Z146⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5342 u20 20) u84 84),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6278,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7191 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z333 103),Z4802,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1197,(R (R Z5528 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u103 Z2004 103),Z6429,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z3011,(R (R Z7429 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z495,Z4981,Z495,Z495⟩,⟨Z1368,(R (R Z5859 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2209,Z6616,Z2209,Z2209⟩,⟨Z3323,Z7657,Z3323,Z3323⟩⟩,⟨⟨(R Z612 u80 80),Z5147,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1501 29),Z6094,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2469,(R Z6873 u64 64),Z2469,Z2469⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z719 u80 80),(R (R Z5218 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),Z6148,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),Z6976,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3883,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1116,(R (R Z5381 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1825,(R (R Z6320 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u62 (R u38 Z2751 38) 62),(R (R Z7293 u16 16) u80 80),(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩⟩,⟨⟨Z366,Z4852,Z366,Z366⟩,⟨Z1254,Z5602,Z1254,Z1254⟩,⟨(R u38 Z2041 38),Z6480,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3044,(R (R Z7455 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z519,(R (R Z5057 u20 20) u84 84),Z519,Z519⟩,⟨Z1408,Z5990,Z1408,Z1408⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6730 u64 64),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3399,Z7742,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z773 u80 80),Z5262,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1594 93),Z6186,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4752 u20 20) u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1146,Z5442,Z1146,Z1146⟩,⟨Z1848,Z6356,Z1848,Z1848⟩,⟨(R u103 Z2832 103),(R Z7352 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4917 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1317,Z5662,Z1317,Z1317⟩,⟨(R u109 Z2128 109),Z6536,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z550,(R (R Z5082 u20 20) u84 84),Z550,Z550⟩,⟨(R u124 Z1449 124),Z6030,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2323 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3467,Z7834,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z934 u81 81),(R (R Z5320 u20 20) u84 84),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1657 u80 80),Z6238,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2602 113),Z7137,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z302,(R (R Z4785 u20 20) u84 84),Z302,Z302⟩,⟨Z1180,Z5493,Z1180,Z1180⟩,⟨(R u38 Z1925 38),(R Z6398 u64 64),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u62 Z2953 62),(R (R Z7413 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z459,(R (R Z4951 u20 20) u84 84),Z459,Z459⟩,⟨Z1350,Z5738,Z1350,Z1350⟩,⟨(R Z2183 u108 108),Z6578,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3260,Z7618,Z3260,Z3260⟩⟩,⟨⟨(R u44 Z569 44),Z5116,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1489 93),Z6064,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6840,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3528⟩⟩,⟨⟨⟨Z163,Z3855,Z163,Z163⟩,⟨(R u29 Z1057 29),(R (R Z5351 u20 20) u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6290 u64 64),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7196 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z340,Z4814,Z340,Z340⟩,⟨Z1201,Z5536,Z1201,Z1201⟩,⟨(R u103 Z2009 103),Z6438,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z3022 u60 60),(R (R (R Z7433 u16 16) u64 64) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z499,Z5001,Z499,Z499⟩,⟨Z1380,Z5954,Z1380,Z1380⟩,⟨(R Z2236 u108 108),Z6624,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3337,Z7673,Z3337,Z3337⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5174 u56 56) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),Z6106,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6883 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z5194 u20 20) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6118,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2492 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z172,Z3868,Z172,Z172⟩,⟨(R u93 Z1082 93),(R (R (R (R Z5359 u20 20) u56 56) u84 84) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1800,(R (R Z6300 u16 16) u80 80),Z1800,Z1800⟩,⟨Z2681,Z7205,Z2681,Z2681⟩⟩,⟨⟨(R u103 Z345 103),Z4827,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5547 u56 56) u120 120),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u103 Z2019 103),Z6452,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z3029 124),(R (R Z7439 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z504,(R (R Z5008 u56 56) u120 120),Z504,Z504⟩,⟨Z1391,Z5964,Z1391,Z1391⟩,⟨Z2241,Z6668,Z2241,Z2241⟩,⟨Z3355,Z7692,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z741,Z5234,Z741,Z741⟩,⟨(R u29 Z1567 29),Z6162,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),(R Z6991 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4734,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1132,(R (R (R (R Z5408 u20 20) u56 56) u84 84) u120 120),Z1132,Z1132⟩,⟨Z1830,(R (R Z6334 u16 16) u80 80),Z1830,Z1830⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7299 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4864 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1287 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2063 103),Z6498,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3082 124),(R (R Z7462 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z534,Z5062,Z534,Z534⟩,⟨Z1414,Z6000,Z1414,Z1414⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z6749 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3427,(R Z7768 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨(R (R Z905 u17 17) u20 20),Z5292,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1628 u64 64),Z6196,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2575,(R (R Z7078 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z284,(R (R Z4768 u20 20) u84 84),Z284,Z284⟩,⟨Z1154,Z5453,Z1154,Z1154⟩,⟨Z1857,Z6366,Z1857,Z1857⟩,⟨(R u49 Z2902 49),(R Z7387 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z406,(R (R Z4933 u56 56) u120 120),Z406,Z406⟩,⟨Z1327,Z5692,Z1327,Z1327⟩,⟨(R u44 Z2140 44),Z6552,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z557,Z5089,Z557,Z557⟩,⟨(R Z1460 u84 84),(R (R Z6042 u16 16) u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2356 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3822,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z962 u17 17),(R (R Z5330 u20 20) u84 84),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1752,Z6252,Z1752,Z1752⟩,⟨(R u113 Z2613 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z324 u39 39),(R (R Z4792 u20 20) u84 84),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1190,Z5511,Z1190,Z1190⟩,⟨(R u38 Z1936 38),Z6412,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u124 Z2976 124),(R (R Z7421 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z478,Z4967,Z478,Z478⟩,⟨Z1356,(R (R Z5775 u56 56) u120 120),Z1356,Z1356⟩,⟨(R Z2188 u108 108),Z6592,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3309 124),Z7646,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u44 Z580 44),Z5126,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1494 93),Z6078,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z6850,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z693 u16 16) u46 46),(R (R Z5198 u20 20) u84 84),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1531 93),Z6130,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z180,Z3876,Z180,Z180⟩,⟨Z1096,(R (R Z5368 u20 20) u84 84),Z1096,Z1096⟩,⟨Z1818,(R (R Z6306 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u113 Z2714 113),Z7238,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z354,Z4837,Z354,Z354⟩,⟨Z1241,Z5571,Z1241,Z1241⟩,⟨(R u103 Z2024 103),Z6460,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 Z3033 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z508,Z5020,Z508,Z508⟩,⟨Z1396,Z5974,Z1396,Z1396⟩,⟨(R u44 Z2247 44),Z6692,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3382,(R Z7704 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3706,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z747 u16 16),(R (R Z5243 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1581 93),Z6172,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),(R Z7026 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,Z4740,Z244,Z244⟩,⟨Z1137,Z5424,Z1137,Z1137⟩,⟨Z1834,(R (R Z6342 u16 16) u80 80),Z1834,Z1834⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7304 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z385,(R (R Z4900 u56 56) u120 120),Z385,Z385⟩,⟨(R Z1304 u81 81),Z5642,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u45 Z2084 45),Z6512,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3089 124),(R (R Z7466 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z542,(R (R Z5073 u20 20) u84 84),Z542,Z542⟩,⟨(R (R Z1437 u20 20) u60 60),Z6014,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2316 109),Z6768,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3456,Z7782,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z926,Z5302,Z926,Z926⟩,⟨(R (R Z1632 u16 16) u64 64),Z6204,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),Z7108,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z294,Z4772,Z294,Z294⟩,⟨Z1165,Z5463,Z1165,Z1165⟩,⟨(R Z1866 u108 108),Z6384,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4940 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5712,Z1341,Z1341⟩,⟨Z2156,Z6560,Z2156,Z2156⟩,⟨Z3211,Z7552,Z3211,Z3211⟩⟩,⟨⟨Z561,Z5101,Z561,Z561⟩,⟨(R u29 Z1474 29),Z6050,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),Z6801,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3841,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5339 u20 20) u84 84),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1760 u97 97) u102 102),Z6260,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u113 Z2617 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4798 u20 20) u84 84),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1194,Z5522,Z1194,Z1194⟩,⟨(R (R u38 Z1946 38) u46 46),Z6420,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u124 Z2988 124),(R (R Z7425 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z489,(R (R Z4975 u56 56) u120 120),Z489,Z489⟩,⟨Z1360,Z5842,Z1360,Z1360⟩,⟨(R u44 Z2198 44),Z6608,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3319,(R Z7651 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z594,Z5141,Z594,Z594⟩,⟨(R u93 Z1498 93),Z6088,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z6858,Z2435,Z2435⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z714,(R (R Z5207 u20 20) u84 84),Z714,Z714⟩,⟨Z1553,Z6138,Z1553,Z1553⟩,⟨(R u113 Z2515 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z189,Z3880,Z189,Z189⟩,⟨Z1108,(R (R Z5376 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1822,(R (R Z6314 u16 16) u80 80),Z1822,Z1822⟩,⟨Z2734,Z7269,Z2734,Z2734⟩⟩,⟨⟨Z360,(R (R Z4845 u56 56) u120 120),Z360,Z360⟩,⟨(R Z1251 u120 120),(R (R Z5594 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2028 103),Z6472,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z3038,(R (R Z7451 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z512,Z5046,Z512,Z512⟩,⟨Z1403,Z5984,Z1403,Z1403⟩,⟨(R u44 Z2255 44),(R (R Z6716 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3392,(R Z7731 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3730,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z768,Z5257,Z768,Z768⟩,⟨(R u93 Z1591 93),Z6180,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4747 u56 56) u120 120),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1143,Z5433,Z1143,Z1143⟩,⟨(R u44 Z1838 44),Z6350,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u103 Z2829 103),Z7327,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z395,Z4908,Z395,Z395⟩,⟨Z1311,Z5656,Z1311,Z1311⟩,⟨(R u109 Z2116 109),Z6524,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z546,(R (R Z5077 u20 20) u84 84),Z546,Z546⟩,⟨(R u124 Z1443 124),Z6022,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2320 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3463,(R Z7807 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5315 u20 20) u84 84),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1654,Z6224,Z1654,Z1654⟩,⟨(R u49 Z2589 49),Z7120,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4780 u56 56) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1175,Z5472,Z1175,Z1175⟩,⟨Z1871,Z6392,Z1871,Z1871⟩,⟨Z2942,(R (R Z7409 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4946 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,Z5733,Z1347,Z1347⟩,⟨Z2179,(R Z6568 u64 64),Z2179,Z2179⟩,⟨(R Z3237 u61 61),Z7575,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z565,Z5109,Z565,Z565⟩,⟨(R u93 Z1486 93),Z6058,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z6826,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3517⟩⟩,⟨⟨⟨Z148,Z3852,Z148,Z148⟩,⟨(R Z988 u81 81),(R (R Z5345 u20 20) u84 84),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1765,Z6282,Z1765,Z1765⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7192 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z334,Z4803,Z334,Z334⟩,⟨Z1198,Z5531,Z1198,Z1198⟩,⟨(R u103 Z2006 103),Z6432,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z3012,(R (R Z7430 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z496,(R (R Z4987 u56 56) u120 120),Z496,Z496⟩,⟨Z1369,Z5906,Z1369,Z1369⟩,⟨Z2230,Z6618,Z2230,Z2230⟩,⟨Z3324,Z7661,Z3324,Z3324⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5150,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),Z6096,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2475,Z6875,Z2475,Z2475⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z720 u80 80),Z5221,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1557 29),Z6152,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2524 49),Z6977,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3884,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1119,(R (R (R (R Z5399 u20 20) u56 56) u84 84) u120 120),Z1119,Z1119⟩,⟨(R u44 Z1826 44),(R (R Z6326 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u62 (R u38 Z2754 38) 62),(R (R Z7294 u16 16) u80 80),(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩⟩,⟨⟨Z369,(R (R Z4855 u56 56) u120 120),Z369,Z369⟩,⟨(R u29 Z1255 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u38 Z2043 38),Z6484,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3045,(R (R Z7456 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z522,Z5058,Z522,Z522⟩,⟨Z1409,Z5992,Z1409,Z1409⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z6733 u16 16) u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3413,Z7743,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z774 u80 80),(R (R Z5264 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1595 93),Z6188,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2556 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z268,Z4755,Z268,Z268⟩,⟨Z1147,Z5444,Z1147,Z1147⟩,⟨Z1850,Z6358,Z1850,Z1850⟩,⟨(R u103 Z2833 103),(R Z7361 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z402,Z4920,Z402,Z402⟩,⟨Z1318,(R (R Z5668 u56 56) u120 120),Z1318,Z1318⟩,⟨(R Z2133 u97 97),Z6538,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7484 u16 16) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z551,(R (R Z5083 u20 20) u84 84),Z551,Z551⟩,⟨Z1451,Z6034,Z1451,Z1451⟩,⟨(R u109 Z2324 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3488,(R Z7841 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,(R (R (R (R Z5323 u20 20) u56 56) u84 84) u120 120),Z936,Z936⟩,⟨(R Z1658 u80 80),Z6240,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2603 113),Z7146,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z308,(R (R Z4786 u20 20) u84 84),Z308,Z308⟩,⟨Z1181,(R (R Z5495 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u38 Z1927 38),Z6402,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u62 Z2964 62),(R (R Z7414 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z471,Z4959,Z471,Z471⟩,⟨Z1352,(R (R Z5739 u56 56) u120 120),Z1352,Z1352⟩,⟨(R Z2184 u108 108),Z6580,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3261,Z7635,Z3261,Z3261⟩⟩,⟨⟨Z573,Z5117,Z573,Z573⟩,⟨(R u93 Z1490 93),Z6066,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),Z6842,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3531⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3856,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1065 u17 17),(R (R Z5352 u20 20) u84 84),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R Z1789 u33 33),(R Z6292 u64 64),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z7197 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z341 103),Z4815,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1203,(R (R Z5538 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u103 Z2010 103),Z6440,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z3023 u60 60),(R (R Z7434 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z500,Z5002,Z500,Z500⟩,⟨Z1382,Z5956,Z1382,Z1382⟩,⟨(R Z2237 u108 108),(R Z6626 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3339,Z7674,Z3339,Z3339⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5177,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1506 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2485 u80 80),(R (R Z6886 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3595⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36029 ok36029)
