import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s37122 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 9076734934150581715000) (lf 57349)) (node (lf 990895282651873428) (lf 7527055291976643887128) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11584834534455200006170) (lf 8265042170506912530496) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728667) (lf 1107982275759226928) (lf 1728667) (lf 1728667))) (node (node (lf 9597722763) (lf 3391803) (lf 9597722763) (lf 9597722763)) (node (lf 3154485291) (lf 98966515908636) (lf 3154485291) (lf 3154485291)) (node (lf 141300197728433) (lf 107762541953032) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852564549) (lf 792710503452475400) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175854089) (lf 3285391) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781442908838841073806) (lf 9371900839435329765406) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114362699792580) (lf 1098963530759962638) (lf 114362699792580) (lf 114362699792580)) (node (lf 7315693613) (lf 101164465455116) (lf 7315693613) (lf 7315693613))) (node (node (lf 47830836387863) (lf 6715398548333900709904) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 9371864819434403758126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089988771796639890) (lf 13959913552) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 17114783959) (lf 114360215797796) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 2483101701) (lf 3277079) (lf 1153056760107286632) (lf 2483101701)) (node (lf 1351717) (lf 7379562404179991855128) (lf 1351717) (lf 1351717)) (node (lf 9224227824150015983770) (lf 112163608428616) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 1130517868833275972) (lf 15101305037) (lf 15101305037))) (node (node (lf 80999653353768227677749252) (lf 3162439) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416805) (lf 116558702215196) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713432342661) (lf 698136016963354636) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986815079) (lf 11140382728) (lf 7986815079) (lf 7986815079))) (node (node (lf 936845489248256140) (lf 3219847) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12953460909) (lf 7379517379178834346028) (lf 12953460909) (lf 12953460909)) (node (lf 59928820162573) (lf 891797948303196180) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773485231) (lf 96766553096206) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488019) (lf 7527091316375616405520) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730988573316399126) (lf 7896071253637961613364) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098995421161226388) (lf 828752501791981604) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248985321) (lf 127555160834096) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 1006706695) (lf 1006706695)) (node (lf 56628540203047) (lf 116558433779736) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685058205) (lf 7896161338824648720460) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 1130533262130511942) (lf 17114587351) (lf 17114587351))) (node (node (lf 112710479093893) (lf 3359067) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 7527055295275178770462) (lf 103915460010125) (lf 103915460010125)) (node (lf 118210990497927) (lf 936833944040112140) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 1062940778772611080) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004465171) (lf 6641512492847125954576) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638579237) (lf 116559775957036) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132676) (lf 1130493676490096662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880275) (lf 107762072190996) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910037) (lf 112159850332176) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 116560312827956) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 792724804284579878) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711431637323710524) (lf 17181474884) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 891803995751956615) (lf 3178801) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 12416508069) (lf 7379472334386467536924) (lf 12416508069) (lf 12416508069)) (node (lf 12953575583) (lf 85221546491912) (lf 12953575583) (lf 12953575583)) (node (lf 1594336947366314084) (lf 140751448268880) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 96216999387275) (lf 3178857) (lf 96216999387275) (lf 96216999387275)) (node (lf 25841409253391) (lf 7379562407478526738462) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259986953) (lf 10403037198) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 1044949469739221000) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525703317) (lf 6641539514444890226704) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973740181) (lf 7379517380278345973806) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556881) (lf 1130538756467507222) (lf 123709085556881) (lf 123709085556881)) (node (lf 134705544077493) (lf 114359276273686) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 237595) (lf 85772107743256) (lf 237595) (lf 237595)) (node (lf 12416639129) (lf 112162400469046) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054145536024) (lf 1130538757541249062) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 141304291655872) (lf 135255903092846) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 155655) (lf 3293453) (lf 8560226106682844512324) (lf 155655)) (node (lf 10551816850382935736334) (lf 95667712540696) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548443) (lf 7822338327135587500096) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 891813891691561016) (lf 1810525) (lf 1810525))) (node (node (lf 13624270987) (lf 3522875) (lf 13624270987) (lf 13624270987)) (node (lf 11611234443) (lf 7527136358968959959068) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620231151800) (lf 114359611817992) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 792711602964119560) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361882121) (lf 3539315) (lf 44531361882121) (lf 44531361882121)) (node (lf 1450033) (lf 6641611587432091074604) (lf 1450033) (lf 1450033)) (node (lf 127557309112516) (lf 698140415546802196) (lf 127557309112516) (lf 127557309112516)) (node (lf 130307497500845) (lf 134149814779916) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84023517546408279848181778) (lf 7822203192758487072784) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 34638441930791) (lf 1425454) (lf 34638441930791) (lf 34638441930791)) (node (lf 5704818709) (lf 15838961772) (lf 5704818709) (lf 5704818709)) (node (lf 16577650871) (lf 96768163708966) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927599370608644) (lf 109961363914776) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4362575901) (lf 117661166649416) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 1071964473856475204) (lf 14832738461) (lf 14832738461))) (node (node (lf 95117487743115) (lf 3293511) (lf 95117487743115) (lf 95117487743115)) (node (lf 90671650296583557193433100) (lf 7896161312436369653788) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111747289221) (lf 10403020812) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 13288128520) (lf 7449927751) (lf 7449927751))) (node (node (lf 3422724115) (lf 3441021) (lf 3422724115) (lf 3422724115)) (node (lf 864788446912544912) (lf 7527136367765052981292) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100344827939109294114897932) (lf 1044920335634071572) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407344877742) (lf 127552879132686) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171532423) (lf 9371765723749927010320) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 7822320306140008218676) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151175) (lf 891802896575283236) (lf 5839151175) (lf 5839151175)) (node (lf 140753999134952) (lf 135251742343216) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1543626759) (lf 3211559) (lf 1543626759) (lf 1543626759)) (node (lf 1324114369164140550) (lf 123155503644696) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 4362592311) (lf 139651667968076) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1130537660177088582) (lf 1843297) (lf 1843297))) (node (node (lf 7526974222789667537028) (lf 3375457) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486564) (lf 9371729702649489375262) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035945575462789254) (lf 1130533258238197772) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1908841) (lf 891813885987192840) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 83572547584016) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 116559775957036) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854107422429315212) (lf 1130504671606538262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 135249863294996) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 116557896908816) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 139650057355316) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108003719927611542) (lf 891803996086911014) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1720444884026638398) (lf 130855172161606) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 40133852274697) (lf 3195187) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637880999) (lf 9371720694350722990108) (lf 15637880999) (lf 15637880999)) (node (lf 17114325175) (lf 85222083428360) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 1130537662458789992) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911371) (lf 3309929) (lf 96217938911371) (lf 96217938911371)) (node (lf 91276186993368266130636814) (lf 109961766567966) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7047028805) (lf 792718756098211854) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 140753058463752) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 7526983229984559317008) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447589) (lf 100067235512366) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912656949392) (lf 16845668388) (lf 114912656949392) (lf 114912656949392)) (node (lf 69826975260727) (lf 135249997512726) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1302683) (lf 7379409281792660979736) (lf 1302683) (lf 1302683)) (node (lf 12416622745) (lf 117659958689846) (lf 12416622745) (lf 12416622745)) (node (lf 12765570287955020955674) (lf 1130511270421233712) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3219847) (lf 1153049058962374692) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 8707908146763358076998) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 98966247473176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564827) (lf 117660629778496) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 1130533261190987832) (lf 6510321693) (lf 6510321693))) (node (node (lf 15944059559947) (lf 3506497) (lf 15944059559947) (lf 15944059559947)) (node (lf 15771984011) (lf 7527172387765978988572) (lf 15771984011) (lf 15771984011)) (node (lf 1613893) (lf 138004547862536) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 140747420631048) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389090457605750796) (lf 3162487) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737416605713) (lf 95669054717996) (lf 35737416605713) (lf 35737416605713)) (node (lf 13758980235) (lf 1130493676355878932) (lf 13758980235) (lf 13758980235)) (node (lf 130307833036972) (lf 1153012773467504652) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 100615582834835) (lf 7084360451406527102992) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633258023) (lf 9371900848231422787630) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319301) (lf 16509747227) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310192311) (lf 127554489745446) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10000375941) (lf 3408159) (lf 10000375941) (lf 10000375941)) (node (lf 12148056197) (lf 112160387203096) (lf 12148056197) (lf 12148056197)) (node (lf 499765) (lf 7896161336625625464904) (lf 499765) (lf 499765)) (node (lf 8523620447) (lf 1107993270875504708) (lf 8523620447) (lf 8523620447))) (node (node (lf 112711552835723) (lf 3457357) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390292645) (lf 139648446742556) (lf 97318390292645) (lf 97318390292645)) (node (lf 1026937276696404100) (lf 747682759690207244) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 6912794663) (lf 15972810760) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 7527172396562072010796) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871749) (lf 1130534358286712852) (lf 130305886871749) (lf 130305886871749)) (node (lf 1990771) (lf 17181032462) (lf 1990771) (lf 1990771))) (node (node (lf 7895918115861830975622) (lf 7822284257551779889168) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015642742935) (lf 9371846808334429126708) (lf 105015642742935) (lf 105015642742935)) (node (lf 7986667543) (lf 1062939682415673380) (lf 7986667543) (lf 7986667543)) (node (lf 140753999036600) (lf 114361557975096) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 4764917767) (lf 3326247) (lf 4764917767) (lf 4764917767)) (node (lf 12282290311) (lf 6715326497336932417564) (lf 12282290311) (lf 12282290311)) (node (lf 4228309039) (lf 1753174) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942032) (lf 1044949473161969744) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7527046286980976582788) (lf 3514795) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8707709976289488437388) (lf 98966650126366) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4899528773) (lf 1130537656284774412) (lf 4899528773) (lf 4899528773)) (node (lf 197919140266056) (lf 891820483057057800) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 86321931657363) (lf 5829873768000938803216) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864341) (lf 6715425586424339398702) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535388905489) (lf 1130512368188047382) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852564533) (lf 1153035863748902932) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715094462613) (lf 116557896908816) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 7822284278442500816950) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839167513) (lf 1044926383417786406) (lf 5839167513) (lf 5839167513)) (node (lf 9445881521099734106334) (lf 129756331606096) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9740205143286557491204) (lf 3506485) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637881009) (lf 7527055294175667142684) (lf 15637881009) (lf 15637881009)) (node (lf 9371810785588483047582) (lf 2056200) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876069) (lf 1130534364192292972) (lf 1876069) (lf 1876069))) (node (node (lf 783705509597364358) (lf 3195245) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403519221903) (lf 112160789856286) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436416009) (lf 891797947900542990) (lf 5436416009) (lf 5436416009)) (node (lf 16040943787) (lf 78074720927756) (lf 16040943787) (lf 16040943787))) (node (node (lf 6641530511650192507012) (lf 9371657637358869921808) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 7822284274044454305838) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 11812429872) (lf 1728595) (lf 1728595)) (node (lf 13798732086116386390102) (lf 7305739397988488773654) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10478020865789331144716) (lf 86871619387416) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1581241) (lf 116560447045686) (lf 1581241) (lf 1581241)) (node (lf 2056413) (lf 1130517867491098672) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 1153049059096592422) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 80273610948740) (lf 3277077) (lf 8707908152260916215888) (lf 80273610948740)) (node (lf 999886538786652302) (lf 7379517368183718068248) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056371) (lf 116561118134336) (lf 2056371) (lf 2056371)) (node (lf 761933) (lf 140749837656120) (lf 761933) (lf 761933))) (node (node (lf 24740957921293) (lf 3195205) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416811) (lf 9371846795140289593372) (lf 59926672416811) (lf 59926672416811)) (node (lf 11953940561512800755716) (lf 138005084798984) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15369543845) (lf 936831191234035720) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559501) (lf 3277175) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524526737) (lf 98967589650476) (lf 97318524526737) (lf 97318524526737)) (node (lf 59928820162635) (lf 828747553519894548) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438324271) (lf 1153055654421626892) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 118208171548823) (lf 98965710602256) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 100067638165556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 2097403) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896633) (lf 101166881374256) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 116558433779736) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559221) (lf 139651399532616) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 936857584546742342) (lf 8523603999) (lf 8523603999))) (node (node (lf 95118293082253) (lf 3211609) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 94568603549726) (lf 97318390243469) (lf 97318390243469)) (node (lf 1468220762355195910) (lf 882790748511567884) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 15638257831) (lf 1062939679260966920) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161436819) (lf 3506559) (lf 14161436819) (lf 14161436819)) (node (lf 16308953267) (lf 112161729380396) (lf 16308953267) (lf 16308953267)) (node (lf 114912724033677) (lf 140754333892628) (lf 114912724033677) (lf 114912724033677)) (node (lf 13651122103080490516530) (lf 90169885884436) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 7896026205551422750854) (lf 109960827043856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 116560312827956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1130537657895387172) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056427) (lf 114362363281476) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 13355835527) (lf 13355835527)) (node (lf 127005875364007) (lf 86871887822876) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341871) (lf 117661971955796) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652176) (lf 1130534362313244752) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 25840603750407) (lf 3228003) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026184060971) (lf 100066161770526) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729796874311) (lf 140754333827084) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 140750642249736) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108525670547) (lf 7822122127965194256400) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593337380) (lf 7822230230848925761582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1513262256791027728) (lf 1071941933532561430) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16443662517) (lf 96767089967126) (lf 16443662517) (lf 16443662517))) (node (node (lf 101165338640532) (lf 7379400274593406222360) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288719513) (lf 109963377180726) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510256201) (lf 1130534359494672422) (lf 6510256201) (lf 6510256201)) (node (lf 17249067233) (lf 135255500439656) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1006739467) (lf 3178809) (lf 1006739467) (lf 1006739467)) (node (lf 127555698213028) (lf 7379508363183486566428) (lf 127555698213028) (lf 127555698213028)) (node (lf 1441187619047702584) (lf 137999849668616) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 1130538762775740532) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 3162479) (lf 1187857) (lf 1187857)) (node (lf 131404458746023) (lf 117658348077086) (lf 131404458746023) (lf 131404458746023)) (node (lf 128106595147973) (lf 1130531059349127182) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742797) (lf 8707538819708075819020) (lf 7315742797) (lf 7315742797))) (node (node (lf 7822230220957683957892) (lf 94567664025616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 109962840309806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 13154607172) (lf 16309199059) (lf 16309199059)) (node (lf 17114783987) (lf 8707908120375079010326) (lf 17114783987) (lf 17114783987))) (node (node (lf 85837127663780156267462668) (lf 94568200896536) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499763) (lf 9371954895824997842998) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 1071953478740197424) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 8707800048277673082928) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 1153035866164822072) (lf 90117)) (node (lf 990895282651873420) (lf 95667712540696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564861) (lf 109964048269376) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 140749300785200) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 3440955) (lf 11476770955) (lf 11476770955)) (node (lf 7181033515) (lf 7379517370382741323804) (lf 7181033515) (lf 7181033515)) (node (lf 141300197695665) (lf 138001863180296) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564517) (lf 936825693675814920) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898505) (lf 3309935) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781505959783715651726) (lf 117658348077086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044949476249747652) (lf 1107970730014720014) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315497005) (lf 107761535320076) (lf 7315497005) (lf 7315497005))) (node (node (lf 47832447000599) (lf 7379481334988652527632) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 116559910174766) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 16846028880) (lf 1744981) (lf 1744981)) (node (lf 17114783927) (lf 129753378816036) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 4630585349) (lf 4630585349)) (node (lf 1315079681447600132) (lf 105563317338136) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1548349) (lf 112163608428616) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 1044942876092203076) (lf 15101304989) (lf 15101304989))) (node (node (lf 81000833945388945089052676) (lf 3211591) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416781) (lf 117658213859356) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377215173) (lf 698139315498287116) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274567) (lf 11811553288) (lf 7047274567) (lf 7047274567))) (node (node (lf 114361021636750) (lf 3375485) (lf 114361021636750) (lf 114361021636750)) (node (lf 11879686289) (lf 7527091331768779194412) (lf 11879686289) (lf 11879686289)) (node (lf 59928551661581) (lf 1130512368053829652) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452463) (lf 107761669537806) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171532435) (lf 100065222246416) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957911) (lf 105565196386356) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 1130504672546062372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248985273) (lf 129754184122416) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1543577607) (lf 3309861) (lf 1543577607) (lf 1543577607)) (node (lf 1324087980348203014) (lf 9371900836136794882072) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12684992669) (lf 116561923440716) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 1071965573368102982) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552835717) (lf 3391835) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304812884133) (lf 95668115193886) (lf 130304812884133) (lf 130304812884133)) (node (lf 126458200129735) (lf 1044920335097200652) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577781927) (lf 140748628738056) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190509587) (lf 7084234350616960499728) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638579221) (lf 1409068) (lf 31339638579221) (lf 31339638579221)) (node (lf 8117504253868195217548) (lf 747682760361295894) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880243) (lf 114359142055956) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759301641) (lf 7822338300747308433424) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 9371900851529957670964) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 1130504672680280102) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089087) (lf 114362497499206) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13745036271623) (lf 3211569) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637733541) (lf 7527046286976412385308) (lf 15637733541) (lf 15637733541)) (node (lf 17114341567) (lf 137998104625160) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 1130533264412213352) (lf 1892581) (lf 1892581))) (node (node (lf 87420906365063) (lf 3211625) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049810447) (lf 105563719991326) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436416069) (lf 738675560569667598) (lf 5436416069) (lf 5436416069)) (node (lf 7315742795) (lf 1062963868517138440) (lf 7315742795) (lf 7315742795))) (node (node (lf 99516071190661) (lf 6715326490739862650896) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 7527091332868290822190) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085524113) (lf 140747891458070) (lf 123709085524113) (lf 123709085524113)) (node (lf 1103514964915290292) (lf 127553416003606) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 253979) (lf 9371648634557661675544) (lf 253979) (lf 253979)) (node (lf 12953526453) (lf 7822338321638029361206) (lf 12953526453) (lf 12953526453)) (node (lf 778333) (lf 140748629696550) (lf 778333) (lf 778333)) (node (lf 3162371) (lf 135256305746036) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1161938600137375748) (lf 3162383) (lf 8707800059272789360708) (lf 1161938600137375748)) (node (lf 10551960965571011592206) (lf 9371729699350954491928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056381) (lf 112163071557696) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 1130512370469748792) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624500363) (lf 3350935) (lf 13624500363) (lf 13624500363)) (node (lf 15772000427) (lf 105563585773596) (lf 15772000427) (lf 15772000427)) (node (lf 1153027620231151792) (lf 138002668584968) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638241477) (lf 936826793187459080) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398541) (lf 3195253) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416622125) (lf 6715398563727063498796) (lf 35737416622125) (lf 35737416622125)) (node (lf 7181279307) (lf 10403086356) (lf 7181279307) (lf 7181279307)) (node (lf 130307833233612) (lf 135249326424076) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 84023517546404981246148614) (lf 95667175669776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 139649654702126) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852433429) (lf 16846258284) (lf 7852433429) (lf 7852433429)) (node (lf 140204310421719) (lf 107763280150566) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 7822320290746845429784) (lf 12148121765) (lf 12148121765)) (node (lf 532541) (lf 123158724870216) (lf 532541) (lf 532541)) (node (lf 1008927826794610844) (lf 1130534361507938372) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 112709673787531) (lf 3342663) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421184014633310388236) (lf 116558702215196) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1026937276964864197) (lf 16845471756) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7449927719) (lf 13959299080) (lf 7449927719) (lf 7449927719))) (node (node (lf 3422740499) (lf 3473789) (lf 3422740499) (lf 3422740499)) (node (lf 1466419) (lf 105564659515436) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 1130531059751780372) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017663150) (lf 129751902421006) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 118209782210711) (lf 7379562399781945344016) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 7896107282434980642868) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986667603) (lf 1130512369127571492) (lf 7986667603) (lf 7986667603)) (node (lf 1153056760913526968) (lf 17181311024) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 2617368583) (lf 3227943) (lf 2617368583) (lf 2617368583)) (node (lf 12282355879) (lf 139648178307096) (lf 12282355879) (lf 12282355879)) (node (lf 4362592303) (lf 117661971955796) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 1107994370387132486) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7527046280383705464964) (lf 3408225) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 7527082316872943042590) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 126458200121478) (lf 1071941932861472780) (lf 126458200121478) (lf 126458200121478)) (node (lf 197919140266084) (lf 936849882931986440) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 46732801187861) (lf 7822104113566684741648) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538930286629) (lf 9371900847131911159852) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707854109071898083468) (lf 882790749182656534) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852679253) (lf 17181081620) (lf 7852679253) (lf 7852679253))) (node (node (lf 1677893641) (lf 117657408552976) (lf 1677893641) (lf 1677893641)) (node (lf 1405154423445291032) (lf 7379562420672666271798) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1108007568553853078) (lf 1130512369261789222) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304358953199) (lf 135253218738246) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 9739988966106397196292) (lf 3277107) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 6641611578635998052380) (lf 12416589989) (lf 12416589989)) (node (lf 12819226783) (lf 137998641561608) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 1108013062084804712) (lf 1990887) (lf 1990887))) (node (node (lf 96217938911367) (lf 3342697) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943850287122169870) (lf 7822320294045380313118) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 4899512329) (lf 828747553117241358) (lf 4899512329) (lf 4899512329)) (node (lf 15906726091) (lf 1099008059235991560) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670533) (lf 86871082516496) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973625493) (lf 9371765740242601426990) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329734800) (lf 11141341222) (lf 123159329734800) (lf 123159329734800)) (node (lf 69826975162455) (lf 17181098006) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1269907) (lf 7526983234382605828120) (lf 1269907) (lf 1269907)) (node (lf 1515701) (lf 1490998) (lf 1515701) (lf 1515701)) (node (lf 1827037) (lf 891809493645049904) (lf 1827037) (lf 1827037)) (node (lf 3227907) (lf 6789194543922755797030) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 1153049061244076102) (lf 1138823)) (node (lf 105014031999119) (lf 7822230218754297856024) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056383) (lf 1572928) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 1071957876786708536) (lf 6241820749) (lf 6241820749))) (node (node (lf 24740957888523) (lf 3522881) (lf 24740957888523) (lf 24740957888523)) (node (lf 1053937981860438154) (lf 109961632350236) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 46734412161093) (lf 130852286480392) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 10066509832) (lf 15906676901) (lf 15906676901))) (node (node (lf 97316511015053) (lf 3211639) (lf 97316511015053) (lf 97316511015053)) (node (lf 1369121227842879504) (lf 9371729710346070769708) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15772246155) (lf 747682760227078164) (lf 15772246155) (lf 15772246155)) (node (lf 1067481769849749676) (lf 7674638245168773726220) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118207768879251) (lf 7379508356586416799760) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633258007) (lf 139649654702126) (lf 65424633258007) (lf 65424633258007)) (node (lf 117112149942421) (lf 16510050422) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372058511608756486326) (lf 129753513033766) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 11074117765) (lf 11074117765)) (node (lf 15369412773) (lf 7822338305145354944536) (lf 15369412773) (lf 15369412773)) (node (lf 4094009373) (lf 116561655005256) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 1130538759554515012) (lf 6510338079) (lf 6510338079))) (node (node (lf 86321394720901) (lf 3490125) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390292621) (lf 6420241643651337650206) (lf 97318390292621) (lf 97318390292621)) (node (lf 1026937276964839556) (lf 1130494775330652172) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040927463) (lf 16509747208) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 7822320301741961707564) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871693) (lf 1098963531162615828) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986913395) (lf 7674638246268285353998) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551489900690) (lf 105562780467216) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 112162266251316) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003799) (lf 1130533259848810532) (lf 65426781003799) (lf 65426781003799)) (node (lf 140753864818872) (lf 135252279214136) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 4765048839) (lf 3195179) (lf 4765048839) (lf 4765048839)) (node (lf 15503646887) (lf 7379409283991684235292) (lf 15503646887) (lf 15503646887)) (node (lf 4228309023) (lf 139652339056726) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 1130531063778312272) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1171471) (lf 3539297) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 7084369466302363254814) (lf 1433647) (lf 1433647)) (node (lf 57729259987013) (lf 1107970729880502284) (lf 57729259987013) (lf 57729259987013)) (node (lf 197919140249672) (lf 936856480001851400) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 99516071190675) (lf 6346382602065745772560) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325524299813) (lf 7084360467899201519662) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750395921) (lf 936833944711200790) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852433461) (lf 8707908119275567382548) (lf 7852433461) (lf 7852433461))) (node (node (lf 101165338640532) (lf 9371900831738748370960) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416639157) (lf 105565330604086) (lf 12416639157) (lf 12416639157)) (node (lf 6510272585) (lf 1130531060959739942) (lf 6510272585) (lf 6510272585)) (node (lf 9445881521099733975230) (lf 134154378182736) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740205143287027277830) (lf 3408183) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101166882275492) (lf 95667980976156) (lf 101166882275492) (lf 101166882275492)) (node (lf 1581121) (lf 90170355646472) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1130537662727225452) (lf 7315726437) (lf 7315726437))) (node (node (lf 783713206245908618) (lf 3244397) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 96218744414351) (lf 7822338308443889827870) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729796874249) (lf 1130512367651176462) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 6493893502061884063756) (lf 15772246187) (lf 15772246187))) (node (node (lf 7822122132367603810436) (lf 6420241635954756255760) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702859460757) (lf 105564793733166) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 16845766704) (lf 5839167571) (lf 5839167571)) (node (lf 13798732086116386258998) (lf 7674674279463350894614) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10478164980977407000588) (lf 6641602569237720039448) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526425) (lf 9371900852629469298742) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 1044931880975925296) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 9076626843361478115376) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1089541) (lf 3326229) (lf 1153049061915164752) (lf 1089541)) (node (lf 999903581552459926) (lf 7527091320773662916632) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1400987) (lf 9371900858127027437632) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 891820488761327684) (lf 6241755165) (lf 6241755165))) (node (node (lf 42333143965709) (lf 3227973) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403964965) (lf 112160655638556) (lf 59926403964965) (lf 59926403964965)) (node (lf 11953940565910847266820) (lf 135250333057032) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 9003074085041038983332) (lf 1062931982679457800) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96766755192972) (lf 3342711) (lf 96766755192972) (lf 96766755192972)) (node (lf 12953460911) (lf 7822230229749414133804) (lf 12953460911) (lf 12953460911)) (node (lf 44535388921869) (lf 1130504671472320532) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291503) (lf 82472901722126) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 100615582834823) (lf 9371756716550672252944) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855638) (lf 9371765743541136310324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364932) (lf 747687708499165220) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249001705) (lf 107763951239216) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436549) (lf 117657945423896) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559213) (lf 116561923440716) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 1130517868967493702) (lf 15101321431) (lf 15101321431))) (node (node (lf 112710479126669) (lf 3277145) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577765) (lf 9371720695450234617886) (lf 130304007577765) (lf 130304007577765)) (node (lf 1468229558448218118) (lf 1130511268005314572) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16577847527) (lf 1098968476816801800) (lf 16577847527) (lf 16577847527))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 7822338316140471222316) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323533) (lf 10403102742) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577896691) (lf 91269397528596) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 7822320286348798918672) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 117659824472116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 1107975678689460260) (lf 135804653068487) (lf 135804653068487)) (node (lf 208914994790460) (lf 127556503011396) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 11208417415) (lf 3457325) (lf 11208417415) (lf 11208417415)) (node (lf 127005338427527) (lf 6420241642551826022428) (lf 127005338427527) (lf 127005338427527)) (node (lf 8523341855) (lf 9371909876321398472788) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 1098992668690514000) (lf 843877) (lf 843877))) (node (node (lf 81604190059559036492267526) (lf 3260771) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 7822239229252087496734) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120453641) (lf 698139315632504846) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908965) (lf 936857579513495560) (lf 1908965) (lf 1908965))) (node (node (lf 117110136283283) (lf 85771570872336) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 98967723868206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396644407632368042000) (lf 1130534358420930582) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16443547861) (lf 101165136543766) (lf 16443547861) (lf 16443547861))) (node (node (lf 12349284502) (lf 85772107743256) (lf 12349284502) (lf 12349284502)) (node (lf 12953526455) (lf 8265042165009354391606) (lf 12953526455) (lf 12953526455)) (node (lf 6510256153) (lf 1098969578946330662) (lf 6510256153) (lf 6510256153)) (node (lf 17249067201) (lf 17181769832) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2885804043) (lf 3211577) (lf 2885804043) (lf 2885804043)) (node (lf 127555698294950) (lf 98966515908636) (lf 127555698294950) (lf 127555698294950)) (node (lf 1441187619047702576) (lf 138000520839176) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 140753864188020) (lf 7852630117) (lf 7852630117))) (node (node (lf 9346855575561) (lf 3211631) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384938639) (lf 1294366) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035271) (lf 1130533258372415502) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742765) (lf 1153003977374351372) (lf 7315742765) (lf 7315742765))) (node (node (lf 7822230220957885309060) (lf 7822194185559232315408) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 9371846805035894243374) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 16845930564) (lf 14295916691) (lf 14295916691)) (node (lf 16577880279) (lf 91270471270436) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386137229) (lf 6641611576436974796824) (lf 103914386137229) (lf 103914386137229)) (node (lf 499755) (lf 139650191573046) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 1130534360165761072) (lf 1826971) (lf 1826971)) (node (lf 3227913) (lf 9076734929752535203888) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 7674737355146901635140) (lf 155653)) (node (lf 8117414155484147122316) (lf 7822203197156533583896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548467) (lf 9371846814931498893376) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 882806692436803640) (lf 1663131) (lf 1663131))) (node (node (lf 13624254603) (lf 3473723) (lf 13624254603) (lf 13624254603)) (node (lf 10994736874783114616842) (lf 100066027552796) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 869299194305118384) (lf 108862053597192) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778560549) (lf 1107962482066030600) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398543) (lf 3342703) (lf 44533509398543) (lf 44533509398543)) (node (lf 8781505959783715618958) (lf 123155906297886) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 127556839325892) (lf 1130538755930636302) (lf 127556839325892) (lf 127556839325892)) (node (lf 13429720636300764741676) (lf 114358605185036) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 30238650327059) (lf 7527055287578597376016) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772796967) (lf 117659421818926) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433491) (lf 15570526312) (lf 7852433491) (lf 7852433491)) (node (lf 16577781975) (lf 135250937036836) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 1409392645) (lf 1409392645)) (node (lf 1315106069726666756) (lf 7822284261949826400280) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 4362575925) (lf 9371864833728054919240) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1130531062973005892) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000834017446539126980612) (lf 3227975) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59927477723173) (lf 1277980) (lf 59927477723173) (lf 59927477723173)) (node (lf 117111478853765) (lf 1130484879725854732) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 12348489736) (lf 7047274535) (lf 7047274535))) (node (node (lf 114361021636748) (lf 3391869) (lf 114361021636748) (lf 114361021636748)) (node (lf 106114751766673) (lf 7822239236948668891180) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827885064449117683724) (lf 936833944576983060) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139654017663206) (lf 108861181181966) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 118209782145171) (lf 7822239221555506102288) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 7527172400960118521908) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653250196) (lf 882795697320525860) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443580601) (lf 130853695766576) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 2617319431) (lf 2617319431)) (node (lf 1324114369164197927) (lf 117657945423896) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 864795044384964764) (lf 9371900864724097204300) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114587295) (lf 1130534361642156102) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552966797) (lf 3490139) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 7895990176750040891422) (lf 130303739076749) (lf 130303739076749)) (node (lf 117661167575174) (lf 1130531059214909452) (lf 117661167575174) (lf 117661167575174)) (node (lf 15503777959) (lf 828759092217905160) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 7379382255796850196496) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864371) (lf 139649520484396) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707800064226900869260) (lf 1130494776001740822) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16309182643) (lf 127553281785876) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677910025) (lf 8265060158517142978576) (lf 1677910025) (lf 1677910025)) (node (lf 31339772813337) (lf 117659824472116) (lf 31339772813337) (lf 31339772813337)) (node (lf 999917328870719638) (lf 882796796832153638) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1720444884563640414) (lf 127556637229126) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 40133315338247) (lf 3244337) (lf 40133315338247) (lf 40133315338247)) (node (lf 12416589991) (lf 94568469331996) (lf 12416589991) (lf 12416589991)) (node (lf 12819292335) (lf 85221680726024) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1071984265065775208) (lf 1925349) (lf 1925349))) (node (node (lf 96216999387271) (lf 3228009) (lf 96216999387271) (lf 96216999387271)) (node (lf 34637770711055) (lf 105563719991326) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729796874309) (lf 747682759824424974) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960523) (lf 140751447654408) (lf 7449960523) (lf 7449960523))) (node (node (lf 117108257235077) (lf 7084261372214724771856) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573477) (lf 100067235512366) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159329734856) (lf 140754333909014) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023543) (lf 129752439291926) (lf 2023543) (lf 2023543))) (node (node (lf 221203) (lf 6420178589958019465240) (lf 221203) (lf 221203)) (node (lf 106115288703129) (lf 112162400469046) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 828759092217905179) (lf 761931) (lf 761931)) (node (lf 3187075) (lf 17181884534) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 1153035866970128452) (lf 1106053)) (node (lf 10551960982613777399830) (lf 7084360455804573614104) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564851) (lf 9371864829330008408128) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 936849887965347896) (lf 6510321741) (lf 6510321741))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 7822284264148849655836) (lf 11745452171) (lf 11745452171)) (node (lf 1153027620231119024) (lf 127553751547912) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241445) (lf 9932275720) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398537) (lf 3228021) (lf 44533509398537) (lf 44533509398537)) (node (lf 26941189365777) (lf 7527055302971760164908) (lf 26941189365777) (lf 26941189365777)) (node (lf 1486246156249423882) (lf 16845537300) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 130307833233580) (lf 17181016076) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 84023517546408279848181766) (lf 9371729694952907980816) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65424767508519) (lf 7896161322331974303790) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327672045637) (lf 15973179502) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204310421687) (lf 108862791794726) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 8265042148516679974936) (lf 11611185285) (lf 11611185285)) (node (lf 4094074925) (lf 1638472) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 1098986071620747332) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049483) (lf 3162443) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238059478307651596) (lf 9371900838335818137628) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 954875284611965060) (lf 738675560435449868) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7986798663) (lf 15570108424) (lf 7986798663) (lf 7986798663))) (node (node (lf 82814444134824463330082835) (lf 3506557) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3691421747) (lf 105564659515436) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323595) (lf 1130533258775068692) (lf 130306155323595) (lf 130306155323595)) (node (lf 139654017630382) (lf 130851414065166) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 118209782145159) (lf 7527136352371890192400) (lf 118209782145159) (lf 118209782145159)) (node (lf 100617327796375) (lf 8265042163909842763828) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667591) (lf 1044925283906158628) (lf 7986667591) (lf 7986667591)) (node (lf 140753999134904) (lf 107764488110136) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 4764852231) (lf 3260711) (lf 4764852231) (lf 4764852231)) (node (lf 11745419399) (lf 6346391615862070296604) (lf 11745419399) (lf 11745419399)) (node (lf 4362592287) (lf 1736788) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 1130538759688732742) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7527046286980976582794) (lf 3473761) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486540) (lf 98966650126366) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1646665) (lf 1130534357749841932) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760200) (lf 1062950674377408520) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83418980732527781374738436) (lf 83572547584016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638464533) (lf 117659287601196) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 1130511268676403222) (lf 1712209) (lf 1712209)) (node (lf 7852679221) (lf 7674674278363839266836) (lf 7852679221) (lf 7852679221))) (node (node (lf 3825410069) (lf 1179664) (lf 3825410069) (lf 3825410069)) (node (lf 1405158271937331224) (lf 7527136373262611120182) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510272597) (lf 936839992360697894) (lf 6510272597) (lf 6510272597)) (node (lf 141304358887647) (lf 17181491270) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 79791760533807327459983364) (lf 3391797) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637815461) (lf 6715398554930970476572) (lf 15637815461) (lf 15637815461)) (node (lf 17114325167) (lf 137998775795720) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 1130538761970434152) (lf 1990891) (lf 1990891))) (node (node (lf 6420178585566483398790) (lf 3506539) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524477583) (lf 8265042151815214858270) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729259970569) (lf 882790748645785614) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 140753863868424) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136348821) (lf 7822131135164449013776) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025317) (lf 7527136368864564609070) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329702032) (lf 16845684774) (lf 123159329702032) (lf 123159329702032)) (node (lf 69826975162423) (lf 7305658333195195957270) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1269899) (lf 86871619387416) (lf 1269899) (lf 1269899)) (node (lf 12416622745) (lf 139650191573046) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 1130512369932877872) (lf 1810643) (lf 1810643)) (node (lf 3260675) (lf 1153035864956862502) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3490067) (lf 1153055658313941062) (lf 1204359)) (node (lf 122606218043535) (lf 98966247473176) (lf 122606218043535) (lf 122606218043535)) (node (lf 1466539) (lf 139650862661696) (lf 1466539) (lf 1466539)) (node (lf 761941) (lf 1130537659237564472) (lf 761941) (lf 761941))) (node (node (lf 42333143932939) (lf 3547567) (lf 42333143932939) (lf 42333143932939)) (node (lf 1417261) (lf 7822320292945868685340) (lf 1417261) (lf 1417261)) (node (lf 11953940565911115726917) (lf 138004682096648) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16443547845) (lf 747680004065902600) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697059469) (lf 3228023) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879702701) (lf 7084360466799689891884) (lf 11879702701) (lf 11879702701)) (node (lf 128656552321162) (lf 1130494775867523092) (lf 128656552321162) (lf 128656552321162)) (node (lf 130307430383788) (lf 8707691942095406694412) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 87421443301511) (lf 98965710602256) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633159703) (lf 7379517383576880857140) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 16846340214) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249001717) (lf 130853024677926) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 13221601413) (lf 3473695) (lf 13221601413) (lf 13221601413)) (node (lf 15369281669) (lf 112160387203096) (lf 15369281669) (lf 15369281669)) (node (lf 499757) (lf 117661166649416) (lf 499757) (lf 499757)) (node (lf 8523604055) (lf 140750642962500) (lf 8523604055) (lf 8523604055))) (node (node (lf 95117487743109) (lf 3178833) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125925) (lf 7527046288075924013086) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630279) (lf 792718755963994124) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 2097160) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 16308936883) (lf 109962706092076) (lf 16308936883) (lf 16308936883)) (node (lf 121510062301381) (lf 1130538756333289492) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852679219) (lf 82473304375316) (lf 7852679219) (lf 7852679219))) (node (node (lf 7896026202252887867526) (lf 9371810759746200797200) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 112162266251316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1071946881670430756) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089211) (lf 17181376568) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10134610055) (lf 3244331) (lf 10134610055) (lf 10134610055)) (node (lf 15503515783) (lf 7526983236581629083676) (lf 15503515783) (lf 15503515783)) (node (lf 8523341879) (lf 1835104) (lf 8523341879) (lf 8523341879)) (node (lf 140752589668572) (lf 1130533262801600592) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 17043571204107) (lf 3162467) (lf 17043571204107) (lf 17043571204107)) (node (lf 26941189349415) (lf 7379517371482252951582) (lf 26941189349415) (lf 26941189349415)) (node (lf 40136939708425) (lf 1130538755796418572) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 1044942872669356040) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108257235091) (lf 6641530507245635469328) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 7527082325669036064814) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750363153) (lf 1044920335768289302) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724904574675183108148) (lf 90170020102166) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10268885140) (lf 139647641436176) (lf 10268885140) (lf 10268885140)) (node (lf 101717107974297) (lf 9371810780636921724982) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510272537) (lf 1130533259983028262) (lf 6510272537) (lf 6510272537)) (node (lf 9445881521099197104318) (lf 135253889826896) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9740205143287027277828) (lf 3424567) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1044936280432230564) (lf 95667980976156) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 11806208975238779568176) (lf 137999715434504) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 1130537662861443182) (lf 7852597349) (lf 7852597349))) (node (node (lf 783713206245908614) (lf 3260781) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403384971407) (lf 112160789856286) (lf 131403384971407) (lf 131403384971407)) (node (lf 7047028745) (lf 936833944174329870) (lf 7047028745) (lf 7047028745)) (node (lf 9224444023324234301610) (lf 7674485122781442850828) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230220957885309074) (lf 7379472327789397770256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322458773) (lf 9371810776238875213870) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839151123) (lf 12349300792) (lf 5839151123) (lf 5839151123)) (node (lf 13798700558169410289718) (lf 1153030366324899862) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10478164998020038606868) (lf 7527046284777389129752) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1515673) (lf 117659958689846) (lf 1515673) (lf 1515673)) (node (lf 1827027) (lf 1130531061630828592) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 1153022671488221232) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 872488965) (lf 3162391) (lf 1153055658985029712) (lf 872488965)) (node (lf 999903581552459918) (lf 100065759117336) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056363) (lf 117660629778496) (lf 2056363) (lf 2056363)) (node (lf 761885) (lf 1130512371275055172) (lf 761885) (lf 761885))) (node (node (lf 42334217707533) (lf 3293509) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403964941) (lf 112160655638556) (lf 59926403964941) (lf 59926403964941)) (node (lf 11953940565911115702276) (lf 138005219033096) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1892455) (lf 140747554865160) (lf 1892455) (lf 1892455))) (node (node (lf 114358941237388) (lf 3449251) (lf 114358941237388) (lf 114358941237388)) (node (lf 11879702673) (lf 98967589650476) (lf 11879702673) (lf 11879702673)) (node (lf 59928820162629) (lf 882790749048438804) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538450182190) (lf 90169483231246) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 118207768879239) (lf 7084369458605781860368) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104703966975552176150) (lf 7527136372163099492404) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 990909030104334484) (lf 792723704772952100) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249001657) (lf 108863462883376) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 882795696851353733) (lf 3195173) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1026919682631049348) (lf 1245208) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953559197) (lf 1671244) (lf 12953559197) (lf 12953559197)) (node (lf 17114603743) (lf 1044943975603830854) (lf 17114603743) (lf 17114603743))) (node (node (lf 112711552868493) (lf 3293529) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 6641611579735509680158) (lf 103915728511117) (lf 103915728511117)) (node (lf 12027736550504451858438) (lf 891797947766325260) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040911047) (lf 140748494503944) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 5756068777307456864272) (lf 1220629) (lf 1220629)) (node (lf 1089971177462849682) (lf 112161729380396) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 130306960629957) (lf 16845553686) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443662547) (lf 96766955749396) (lf 16443662547) (lf 16443662547))) (node (node (lf 13745439023113) (lf 109960827043856) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 1474612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 1130538757407031332) (lf 122609976533143) (lf 122609976533143)) (node (lf 208914994659388) (lf 129755526299716) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981531652230) (lf 6641602571436743295004) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12953575607) (lf 139652204838996) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 1130537660848177232) (lf 942181) (lf 942181))) (node (node (lf 9961448974183116652550) (lf 3309923) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026184060967) (lf 100066161770526) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047028807) (lf 1130484879860072462) (lf 7047028807) (lf 7047028807)) (node (lf 1908937) (lf 1062958370958917640) (lf 1908937) (lf 1908937))) (node (node (lf 86321931657349) (lf 6346391609265000529936) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025196665124454420) (lf 9371756733043346669614) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085556937) (lf 1098963531296833558) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443547829) (lf 107762206408726) (lf 16443547829) (lf 16443547829))) (node (node (lf 12349284500) (lf 7822122132363240767512) (lf 12349284500) (lf 12349284500)) (node (lf 12416639129) (lf 109963377180726) (lf 12416639129) (lf 12416639129)) (node (lf 6510157849) (lf 1130537658029604902) (lf 6510157849) (lf 6510157849)) (node (lf 141304358772929) (lf 135255768875116) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 5033287691) (lf 3277113) (lf 5033287691) (lf 5033287691)) (node (lf 127555698294948) (lf 7822230220953321111580) (lf 127555698294948) (lf 127555698294948)) (node (lf 1441187619047669808) (lf 101165472088072) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 639588113840177160) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175854093) (lf 3244399) (lf 26939175854093) (lf 26939175854093)) (node (lf 7010555477762724118670) (lf 139648580960286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035269) (lf 1071941932995690510) (lf 128107132035269) (lf 128107132035269)) (node (lf 59930564993069) (lf 90169349013516) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1237015) (lf 94567664025616) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 7822338317239982850094) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 13288824902) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 96768029491236) (lf 16577880247) (lf 16577880247))) (node (node (lf 846763051944411276) (lf 6715398552731947221016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516147) (lf 109964048269376) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 1098975076504469552) (lf 1728715) (lf 1728715)) (node (lf 3260681) (lf 8707746009480191049784) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90119) (lf 3244301) (lf 8707755023276515573828) (lf 90119)) (node (lf 1302559) (lf 7895990173451506008088) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 112163071557696) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 1130511270958104632) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11476787339) (lf 3506491) (lf 11476787339) (lf 11476787339)) (node (lf 11745468587) (lf 7822239228152575868956) (lf 11745468587) (lf 11745468587)) (node (lf 9445602264933595545776) (lf 138001997414408) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906709733) (lf 9529573384) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175837705) (lf 3482023) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959233624260750) (lf 139648580960286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 127557309112518) (lf 140747891392526) (lf 127557309112518) (lf 127557309112518)) (node (lf 130307900154029) (lf 129751768203276) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447049751) (lf 95667175669776) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772796951) (lf 123156980039726) (lf 31339772796951) (lf 31339772796951)) (node (lf 7852433477) (lf 16846225512) (lf 7852433477) (lf 7852433477)) (node (lf 16577781943) (lf 17181212708) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 2483134469) (lf 2483134469)) (node (lf 1315106070263537668) (lf 105563317338136) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 4362575917) (lf 116561655005256) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 1130533261996294212) (lf 14832803997) (lf 14832803997))) (node (node (lf 86321394720907) (lf 3260743) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 139648446742556) (lf 59926403915789) (lf 59926403915789)) (node (lf 125908377247941) (lf 698140415009931276) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986864231) (lf 13153894408) (lf 7986864231) (lf 7986864231))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 12953460881) (lf 100067101294636) (lf 12953460881) (lf 12953460881)) (node (lf 100344827939109294114947084) (lf 1130517865612050452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712696983726) (lf 114358739402766) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615985488007) (lf 100065222246416) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 109963242962996) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1130511269615927332) (lf 1761367) (lf 1761367)) (node (lf 17248886969) (lf 134152230699056) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 4764803079) (lf 4764803079)) (node (lf 1324114368627269638) (lf 9371909843336049639448) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1564735) (lf 117661435084876) (lf 1564735) (lf 1564735)) (node (lf 1144037465621446814) (lf 1098987171132375110) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 6346382602072256233604) (lf 3318163) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 95668115193886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 126457260597382) (lf 1062934733606715404) (lf 126457260597382) (lf 126457260597382)) (node (lf 9076870068535266164902) (lf 936845484885409800) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190542357) (lf 7526956208386795044880) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 7896161321232462676012) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132620) (lf 792718756635082774) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224480056519836713138) (lf 129752305074196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410071) (lf 112159850332176) (lf 3825410071) (lf 3825410071)) (node (lf 35737953558553) (lf 9371909858729212428340) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951382) (lf 1130511269750145062) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1720444884563509310) (lf 129755660517446) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 13745036271621) (lf 3309873) (lf 13745036271621) (lf 13745036271621)) (node (lf 15637815463) (lf 94568469331996) (lf 15637815463) (lf 15637815463)) (node (lf 12819292319) (lf 137998238859272) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 1099005862830047336) (lf 1990885) (lf 1990885))) (node (node (lf 96217938927759) (lf 3260777) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049777679) (lf 7527172388865490616350) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120437257) (lf 1130494775464869902) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355938164705535279146) (lf 1062977062656868360) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 117110136316053) (lf 7379409277394614468624) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573461) (lf 7822239238048180518958) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008921229187940496) (lf 11007123492) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 69826975260759) (lf 134150485868566) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1286299) (lf 6641539518842936737816) (lf 1286299) (lf 1286299)) (node (lf 12953526453) (lf 116560447045686) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 882802294390292528) (lf 778315) (lf 778315)) (node (lf 3195139) (lf 1153030367264423972) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3408145) (lf 1153035867104346182) (lf 1138821)) (node (lf 10551960982613777399822) (lf 7379508360984463310872) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564843) (lf 116561118134336) (lf 1564843) (lf 1564843)) (node (lf 794717) (lf 1130531062167699512) (lf 794717) (lf 794717))) (node (node (lf 1155085) (lf 3408193) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 105563585773596) (lf 15772016811) (lf 15772016811)) (node (lf 1153027620096901296) (lf 138004279394312) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443613413) (lf 1062930883167813640) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035244958226898321416) (lf 3277173) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 35737416622097) (lf 95669054717996) (lf 35737416622097) (lf 35737416622097)) (node (lf 15772262603) (lf 738675560972320788) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 1153011673955860492) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 87421443301523) (lf 6715425569931664982032) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508503) (lf 116559910174766) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 16846323828) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310323415) (lf 114360350015526) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 109961363914776) (lf 15369347237) (lf 15369347237)) (node (lf 4094074909) (lf 139651399532616) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 1130537660042870852) (lf 6510338135) (lf 6510338135))) (node (node (lf 112710479093899) (lf 3293515) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421238059478307602444) (lf 117658213859356) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1026932878649892996) (lf 1130493675819008012) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7986798631) (lf 15838576648) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 11289920813158069854226) (lf 9371810775139363586092) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 114912724082829) (lf 1071941933398343700) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712696983726) (lf 135249460641806) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6715326495144419672198) (lf 105562780467216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418967) (lf 109963242962996) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839052823) (lf 1130531060825522212) (lf 5839052823) (lf 5839052823)) (node (lf 135256306679992) (lf 108863999754296) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 2617434119) (lf 2617434119)) (node (lf 15503581351) (lf 6420178592157042720796) (lf 15503581351) (lf 15503581351)) (node (lf 8523358271) (lf 139652204838996) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474257) (lf 140754334302278) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7527046286980775231620) (lf 3490145) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 7822230222052832739358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120453701) (lf 1098963530625744908) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 1071957873766367240) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83418980840614172431630340) (lf 9371630615761105649680) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 139649520484396) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395977) (lf 891797948437413910) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852564565) (lf 1153030366190682132) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825410057) (lf 139647641436176) (lf 3825410057) (lf 3825410057)) (node (lf 1405158271937314840) (lf 105565330604086) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 5839167561) (lf 1130517866820010022) (lf 5839167561) (lf 5839167561)) (node (lf 140203773386943) (lf 127557308317776) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9740205138888510980100) (lf 3424565) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637880997) (lf 7084333436405832597532) (lf 15637880997) (lf 15637880997)) (node (lf 17114325151) (lf 1269768) (lf 17114325151) (lf 17114325151)) (node (lf 133056612319460) (lf 140753058881640) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 711647915559436422) (lf 3178861) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131403519221927) (lf 109961766567966) (lf 131403519221927) (lf 131403519221927)) (node (lf 7047094345) (lf 1130511268139532302) (lf 7047094345) (lf 7047094345)) (node (lf 16040943819) (lf 140753998102536) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283269) (lf 86871082516496) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025301) (lf 105564793733166) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008921229187940496) (lf 11811553307) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 69826975031351) (lf 7674638250666331865110) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 7822131139562495524888) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 7896161326730020814902) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 936845489918836784) (lf 1810635) (lf 1810635)) (node (lf 3285391) (lf 8707908129171172032550) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3195157) (lf 1153056757825585222) (lf 1204363)) (node (lf 855771350710796430) (lf 9371756720948718764056) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1466523) (lf 7896161332227578953792) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 1130538758749208632) (lf 6241820701) (lf 6241820701))) (node (node (lf 15944059559941) (lf 3178821) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941055131685) (lf 109961632350236) (lf 26941055131685) (lf 26941055131685)) (node (lf 11953868503918762827780) (lf 134150821412872) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16443547813) (lf 891795194289242120) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844559503) (lf 3252619) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751783085) (lf 7527082324569524437036) (lf 106114751783085) (lf 106114751783085)) (node (lf 1679437) (lf 792718756500865044) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1153049057351761932) (lf 1957999) (lf 1957999))) (node (node (lf 100615985504407) (lf 7822230214356251344912) (lf 100615985504407) (lf 100615985504407)) (node (lf 93694038668630720082395158) (lf 100067638165556) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 2097307) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896681) (lf 135251071254566) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 9371864807339775852568) (lf 99517413499013) (lf 99517413499013)) (node (lf 499741) (lf 9371954905720602493000) (lf 499741) (lf 499741)) (node (lf 6376054815) (lf 140754334285892) (lf 6376054815) (lf 6376054815))) (node (node (lf 112709673787525) (lf 3244369) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915728511141) (lf 94568603549726) (lf 103915728511141) (lf 103915728511141)) (node (lf 1468229559387750471) (lf 828747552983023628) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15638257863) (lf 828752495148040200) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 9371846803936382615596) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323589) (lf 140747891441684) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986896947) (lf 1153003977911222292) (lf 7986896947) (lf 7986896947))) (node (node (lf 7896026205551489900678) (lf 7527172381168909221904) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 9371864822732938641460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1098968479434702884) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 108864805060676) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11208351879) (lf 3375405) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 86871887822876) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228243487) (lf 2080894) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668560) (lf 1071971070926241872) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 25840603766799) (lf 3195235) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189349391) (lf 7527091324072197799966) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436416071) (lf 140747891376140) (lf 5436416071) (lf 5436416071)) (node (lf 1908967) (lf 1062957271447273480) (lf 1908967) (lf 1908967))) (node (node (lf 99516339626131) (lf 85771570872336) (lf 99516339626131) (lf 99516339626131)) (node (lf 93089501971846011145191444) (lf 98967723868206) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1513254010118275088) (lf 1130531059885998102) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16443662549) (lf 91269531746326) (lf 16443662549) (lf 16443662549))) (node (node (lf 101165338640532) (lf 6420169582758764707864) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416639157) (lf 7527172402059630149686) (lf 12416639157) (lf 12416639157)) (node (lf 5839069209) (lf 1071947981182058534) (lf 5839069209) (lf 5839069209)) (node (lf 9408965512754617893054) (lf 17181573200) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1138699) (lf 3506487) (lf 1138699) (lf 1138699)) (node (lf 127555161342116) (lf 9371729701549977747484) (lf 127555161342116) (lf 127555161342116)) (node (lf 11806208975238779568176) (lf 91269867290632) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 1130538762373087342) (lf 7047258181) (lf 7047258181))) (node (node (lf 783713206178758790) (lf 3309933) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015105872015) (lf 116558836432926) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912455614661) (lf 1044920335231418382) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 81373255860236) (lf 1941613) (lf 1941613))) (node (node (lf 7822230218758660702340) (lf 7527046280379342618640) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 7896107279136445759534) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 16845832248) (lf 14430150867) (lf 14430150867)) (node (lf 13798732086115580952630) (lf 1153035863883120662) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10478164998020038606860) (lf 94568200896536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516157) (lf 9371909859828724056118) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 1130533260654116912) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 7674737344151785357360) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1409359877) (lf 3211543) (lf 9003074085033454960744) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 100065759117336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056347) (lf 139650862661696) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 936856485035114564) (lf 15101305045) (lf 15101305045))) (node (node (lf 42334217805837) (lf 3342661) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 9371864809538799108124) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747322053) (lf 17181138952) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 11006148616) (lf 7449944167) (lf 7449944167))) (node (node (lf 936845489248256140) (lf 3187075) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 106114751783057) (lf 9371756731943835041836) (lf 106114751783057) (lf 106114751783057)) (node (lf 44535388872717) (lf 1130511268542185492) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493627318318) (lf 91268994875406) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 118209782161559) (lf 7379517363785671557136) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407757334) (lf 105565196386356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364884) (lf 1130500274499485732) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577798329) (lf 114361021104176) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1105927) (lf 3227941) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (node (lf 12685058221) (lf 139651667968076) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 1130531063107223622) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293049477) (lf 3342681) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 6715398556030482104350) (lf 130304007577741) (lf 130304007577741)) (node (lf 127008023060679) (lf 1130512367516958732) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 891803990382395400) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944596496403) (lf 5829855753602429288464) (lf 15944596496403) (lf 15944596496403)) (node (lf 1482805) (lf 9371864818334892130348) (lf 1482805) (lf 1482805)) (node (lf 130305886822541) (lf 738675561106538518) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 101165002326036) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759301653) (lf 9371846788543219826704) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 139650057355316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068439) (lf 140748495478820) (lf 135804653068439) (lf 135804653068439)) (node (lf 208914457788476) (lf 135253084520516) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 13356032135) (lf 13356032135)) (node (lf 11879637157) (lf 7084324429206577840156) (lf 11879637157) (lf 11879637157)) (node (lf 12953575599) (lf 139652339056726) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 1130538760359821392) (lf 942183) (lf 942183))) (node (node (lf 87420906365067) (lf 3342691) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060943) (lf 9371765731446508404766) (lf 61026184060943) (lf 61026184060943)) (node (lf 4899528713) (lf 698140415144149006) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 140750776483848) (lf 1925227) (lf 1925227))) (node (node (lf 99516339658901) (lf 6420178585559972954128) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740197) (lf 7084369475098456277038) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912724066449) (lf 1130537656955863062) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443416757) (lf 108861718052886) (lf 16443416757) (lf 16443416757))) (node (node (lf 1269787) (lf 7895909108658213191704) (lf 1269787) (lf 1269787)) (node (lf 1515703) (lf 9371846809433940754486) (lf 1515703) (lf 1515703)) (node (lf 1549285556453179416) (lf 1107976778201088038) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 17248821441) (lf 17181802604) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 5033517067) (lf 3359035) (lf 5033517067) (lf 5033517067)) (node (lf 1400875) (lf 7896017197248293535772) (lf 1400875) (lf 1400875)) (node (lf 1441187618913452080) (lf 138001057775624) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315693605) (lf 9395339272) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898509) (lf 3260783) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715651750) (lf 116558836432926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044949476249747652) (lf 1130534357884059662) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315693645) (lf 96766418878476) (lf 7315693645) (lf 7315693645))) (node (node (lf 30238650343447) (lf 9371720687753653223440) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 112161863598126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 16845946950) (lf 14430134419) (lf 14430134419)) (node (lf 17114783975) (lf 108862657576996) (lf 17114783975) (lf 17114783975))) (node (node (lf 990878240020267148) (lf 7379481339386699038744) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516139) (lf 7822320312737077985344) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 1130537658700693552) (lf 2056403) (lf 2056403)) (node (lf 3293449) (lf 7674737348549831868472) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p37122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42947954845908a3c7c1788f94908b0bbc1768f2c8fdf3c847c48fa505f622e20a6c71d020e0424031806501f20114020803f000205347cf8f271f1e0bb413390c11f9e0e9c12f869f1f623e042cac679079b1b3c47188e70fd21fbc41e887d044a0f3414a84730651053607c8045008200fc0a685951176211413388b91e5122ee87a8f90908b0bb41338f288b2b053438e806300ca03e40228041007e21142ca8f1f1ef603d47c584f7098a06ac0cc8a188b2b03e401f86c50b2a22e686086c501ea06ac2654845829a041c031806501f20114020803f108a3dec87084f721fa13147c985a70ce61b4c47387ef11761784324856c908b0bb4362803f0b2b131c27b8f23108a097c78e414d820e018c0328045008e00fc7c486c521ea132c2638fa10b4e13dc34f8f9b108a22e40a68f7d0b06161c79e8fa7025e00dc1ba8177221a067c86645918b22165430348b9800222e288dc339084144663128546a22f13ec88ac6b70991444e19883b6a22300e40bb510f885611ea882d0f910f543de3f788bb0bbd438e14a8328a1b704bc0da47d78f6a1f5a7e4c90110f91c760838043008a010401f83831f921c7478d8f571eb20bb48604fc98706041c0848065008a011c020803f00023f0c7928f9d1f1a0bb412e86630cd21a7435f86b904be3f247e28f7f0cf2211436790db11c61fa441e8225052a0a9c8828fc68e3b041c084806300ca03e40228041007e443c7c78d6b1e3e3e246b6871d01ea03c410a800f01123dec7c584f7098e131433185b9095e14d43034f7b807e43d47c880f91ef63e5435e84cb0b8243dc3508f968e3b443c022803f02123e3c0208f1f21ea3e440838f8900c6019407c82d305e23e547bd90e109ee131c87e86c11f261c747cb4f7b807e43d47c8869f01f243dc26586630cd21b047cb90e30a2e148c4228f931ef60aec38750f7807e43d47c886770b4e170487b8f96a21f0e0c0838109008200fc860910f1f3e0bb4793510f807e0e0c86086c5020e0114020910f21c213dc263510f870600fc86080650082443417782ed04ce097c7968f29108a3c72886c6c5020e018c03280f9008200fc79082fb21ea132c7d28fa10b4e170433b869f1f5243de871851721ee1b3a885c6490ad5442601d8018a20f15dc30351058a6e1c3a881c5830bbd440627c90baa1ff1a4429e84b2a1fb14dc2b450fb91aa1b3a47cccff19fa181a46ad0f911c51f9634c803b095d1c7635386730dc21b3c47087e511aa23e433087690e392276463889c829b16240048001029943e6490883ca1ef239c3f7856b117619242f050f589f642ee35b84c6a153162451548458d3e19dc00090bb0d9e027447582250fe31fc4422481b8fe2206a046c1ed011922e633b86cf102f427c24d414d8bbe42a445c89210136205c0a650f38136027453350a58a464292878c8e721df240445d50ed811203ba875c6bd21d31b1417f50d3a13a33a241cc22d00311fd641c864b0fea234a417d0d3105d439e38b8302a1cb1ba439250e38d424292870cf231f360bb47c550df8f6a097435f86c30fad437636284c6a1b73edc8608f8aa1b304bc0d750d78aba194a816c623205943562218200a1a724cc46450d182d6056400c50cf82aa059400c50cd9f3a43047c442018c4e0802865c6250b3943260ae8018a18f1b0426550c5a166192a861c6c5099542c60f390b0a1831b1412e50bf8aee168a85ec89b100f245c40350bb8d3e4292857c1e7215d2066480881891e7245c47950b99242226285bc0010cfa1c1424c88f3122e226a85ac825119521664938858a167249446550b18c5242be21e8202a15b22744638842a1571b7428450a98002125c2ef8899124222e2817c629205d429e1f886dd0f614296000867721471264850c6cf213f226449088e2a13b07a40f680eea1371ba438650998636420a84bc86f123a24a284ac28705fd424e1438709045e0b22848c66b0cda1c92847c6630cca1c92846d0291259422e04786f720f942260b784a90b49421e4988922a10b10ec242508387de121281cc3e5207142061df8415060d41fe0608202a0fb0a1c166507b908e247c44b5079937a0c4459a50778a22181a82ec44920b941d68318478a0e7223c412c9271049204e83184768fe7224408887f3102541c621f8287062a08ac837853b059141be115843f058d0876075821c90db249c436506d827a1d242cf506b8d7a017426350698662419e143843f084141960f0861d03e9418e492888ea0c311040af847ca0bf080c0ff844102ed4176196839aa0b70f740ed50598c3a1ef282bc16703b941560f481970435414e34a84b0a0a320ec396c91f108d1cae39586690e5903ce079801301e9413e49d847711271fd4449504d8fca2354330504b87ba41260cd81da90bf241c42f485d92662172823c12f003141160f4821ca08715dc2cf4925924e2492820c88d207f24cc417503d927220de4688836926324cc498503b811e0b321f1c3e3207310e42425037887e0b2281ac66111c2247c46a503388f640c64988933111940be0f380c5205b110c101502b889610a40f0830b08f6026444881f720531fcc415480f83c202640fb847f82222094493880e8403079c0b0820088fb079c10043f788fe0fdc23e502783c2184421481f4a04b078c319844d0419408e37a841b0c0d) (ReplayFast.packedGroup 6 0x1c2a8b8c80122e21b3291cd171100148de3bb8070a46b049c0e0818aa46744b403545b78b7616da918c6b7099a131a917c05d0b821322916c6e111af1c7c33088fb1242235a8cfc04f233d48ae312859ea42b01143579214a453246448088fea44f1a9c37089138eea47a448948f1924223c2912c38d1f121c3a405c91f101523f648b88fca4470a8c33e852323fd48864238312a43f005c07b49058e3e2144445890490ff24cc43f8400a43b1b6c33752118b5e484290dc68700e912e6400888b115612e290cc66d0e5148463589211242f0e2c8ec52158e1e1ccc8f5c77523d621422d2c789077516862d085ed0b49480e0299202a4271e242e45211915212f2907c0dd101a2292906c62703fd482e332872890c317f42fb85c2908f2184423481d923e2072904c65b240f0e2c12451f5806a47d2902c3ab0365480e35688a90e1d480602391e3a3c601c28ffc6e10e0947f61b78174a3f7049c0c551f985a603c28e4c395235a4764454d1c9115147de343803509f247d629f84ae8b6f16dc30351f38d5212ea8f8c72523df1de433751ed808e1ab28f5c88b123547a649088d70cc1244648f8910a3cf020408980f0a2830114387c6af228101d6374870e80e701cc0008074a3cb008c24d51e39002222c455913ca3c31ba439450db83a2436a8efc6b30e5144a6412883091330a3c2104777a25222623b9c7770cbe1dca8eec0232371476e3578395049147663588248a25f070c1c5912f00e5475e16d8246a3ab22a48e48246a3a700c47bf46ad8d5a16b425e51d1807207628e7c46f11d7191410d42bd91d62142159c2bd056610828e6d0b91145472e1b78176a393231c42751c78bee15028e2c2bf0a7e032a8e1c6730d9d4706400888b115612ea8dfc6cf237b3e9c47051bb85ba091a8dcc6810b0e126a2e5c6dd0a0d17262e485f50b9546de02f90dca36b15dc2e351b38e761a5433751b18b12126a002c0430316001403851af872a4682475c88b11d61b2a8d6c6ad0b6a12f28d5d185008e23a43ffc071077b231c3ff43bb877610341de51a9871a092489086d0901b245c40651a7802200340d751a5801a06c28d1c247225a01c28d0c6a5009e09228cfc127037e0e2c124818b233b2134410c9011041466e02c84c6870308c40b7837d870210141be519983c618c422d87c7207a08328cbc61f232b18ec32951938332190c2e34f3f82c2189c2cf47718cc21dc446b892112252c562158435162906de0e781cb1e7d06ce0db8015036546468c88f3f038e3cd28c8c1cd03823d6a8c7c12f02e1463630f86528e2b005c057905e8e231c543328710a317186404e8f230e060ab48c4c92b10b7241c42d518783fe04bc82f51858d461b3a8c1c28105d5460634c823ca2ff164c303517d8102031a8bdc46708d609728bcc699047a055c0b68019015e12ca8bbc465076945d609781b0a2e71ed43955171911623aa8b7c6a500a645b636788a191c2247c45084baa2d7009c1538224a2d304bc0bb5167810203c28b2c08101d9458e04080caa2c317e4210515582b245528afc6c304b945763ef8656a2b703c41448081059d196630f86210965195e32c85eb0cad22262008895111145661cd9157926e21d648e8874a2ab189c23e51538d3244240ac84b28407079c101515187e212128a7c63f0ca5453604080c8a29707b40f380c8a29315e43a3490b9242242a8a3c08101dd45163e58724a2870a2400c511d808e44728a0c38d049144fe22f8484a27b1ac425d513b80a612f289cc841121f240448751378662108289ac40908360b1a899c03902e544c635f866ea25f0924896c72d0fed3a16085810d1d0944ae037883d907a44a649087f8a24f2394432c91710c944963669123848e448639688e090c3247c430511f9f4e22d288ec4bb221f01bc886c8a1123e1fda87ec015002e03ba870c4f309b2321a866c66f0f6e1d0430350a588022234499887ea10b112c23b505590763e9e48f88a09f4b17cc30285429f3b0bf43944f918f6e3e427cdc67709ca12627cac807107d3e4e394828708413e4639e86069f1b0d3433c802b044d3e2e33b84e90d9d3e261e58847123e21e27bfc12f02e50346322846f0fa90336066800f01a13dee23390549e5b189424f85429e53078c229817f04193c96225910e9e4710d438187be9e3f10ac307862f0bcb192c23d8529919e2344448421b83d2086a292c5250bca14a2247c4630fa905ee0f0858b03e905d60ba801102f51236247840309193c7601c84ac8fd31fe43f3c00b0fd21f9a69dc6ef0a2922ee042852f01951c7602e871c91731ed43bc87d30bea1d1a43ec64b0f92211649888c88fdf0c5c842471d8b82431a1e6c46d0fad053634584aa81eb1a7c368406380860114023804101f2019403181070e3a03d47928f5f1f3a3e34176814d0d3a0f322cac67904490f361338fc50002097c1328f7f0b2a3eba0a6c03f04ce3f14000826504ba3ebc12f83b31efe3f2c33c86a1079903d608380f900860114020803f029a34ec78d8f571eb20bb436280f509964304321846704350536083810901f20114020803f029a1fbc7cf8f271f1e211445c47ef829a041c031806501f20114020803f0fde211443e8f950d7a3dec26384f71f1521f601f86c504ce430445c83b31e523cb479786a1098e1ca427b86e91e46)) (q (ReplayFast.packedGroup 6 0x1aac8dd5327853e0292992c05f22014c8e35588daa6370d3c98d532180ba42ea98fc517263b1a1424c530d8d6e4c32988c6ab003a03ec988531b8d06089a91fc685247d4c66354801d0212447298bc50f0de94ba619883b8a20b44141e548419082053a2c4c58925d14c563558246a6271aac022810326230b9c987c06f225a091a986c4fb23354c2e27c84aea61301048f9910d00d94c1e4578556a60b009c14f8224a60700b4980c34d044d481e0279206a5ff014c352867709a645b2979c02f09a64bcc11352fda5c6238a97dc33108ca0ee2893c313224e1b4297cc5eb0b8d4bde33184c6a5eb064c09d52f3a1f2238c8c252f191d21b42977c5f50ca54bb6017868523620d3444f87f1044d4bae3af85a0a5d31a1411290ad09354b9e21d8485081e0b3287bd24b0b5e43dc45352e59f1a19e487d52e3a1f2089a420c819108148d61c59234a5c3057c220862908f94b7e17880f0a527214c439839a8a97011492745458a8a17bc2a551c98d62014c16e91c8a3f31ac4029872d23f2091a452c6a309b212ec4528fa7115e238494952dd85f61afc12e52db825e4a048ba52d9a44a475296bc6a311414aee95d84b6a497014492552d587b21212243c45d090d483e02691f305be483a969c33106ed4b46147866ea59f427c36852cd8b621dd2965c59909654b2616f8986a58f19a438552c58de2020c14952c38f36195a960c461091542f633e807900520a8c05290bd09314afe28e8f9aa57b11a421052bba1de229a95cd0910f254ade2038202a4bb013c92e52b58d7a132a959c3df03651b4e369913ca5574aac90a52b1899a1b42957c46f255b191482246d39f4e1b4a955c72d0da54aa61c191caa54f18842a052a58dd246ca951d0b911c63e2a950c15b02754a7e33a86cea3ab00a48ea529d8d02126a94dc18309794a4e2ab86cd0a2e4a4a3f5c677124103763f580dca5331a2c2575297887a11f294ac461042d4a4e33884aea5230ccc09d480d8f4a167a3f5c80d0fd54a3e2ce85fd0a8549e62fb8652913722bc44d46d391c21b46369865b0da149ce31f8218a0a7166482952698c8a087a92cc511011949266d48dab0c0d42062329080a47f147c24c5225a13e482240bd2090cee00b440b5217a07e083290ac04b249148463528246a41319dc36651d58a3e3e6a8e4d1d5227946ae34884aea3532f7451783c5175d468e0538018a31718fc82251878fbe12328a9c6230882080a849c7d90cad422631181fea0ff206400548fd91fa1c7a0bdc61102f5417e35291a8a0bb01148d1502389c246aa499c1e7230d249e0f3905e901f10cc40749218d4a49ca48fc6a524d12476354925892330114912491780a64842484c4352315241e01d915292031ee481148ed89ba48fa46fc041249123761c6921491b701148eb48d9809e4822468c0532391233e0299216918f189484441f583c207d2104c1e30411083e0f1820e918b18a483f41f783c207da0fcc1e103f107c60f081f083e707840f948c387864172108c1e3042108360f1820c8417078c105421d88d60872460c315212522562749278905b2254416488391a2220a096c8d1025922ce46888ce91172344459480191162002435c8c710d522f646388bc9013231c40448b1920e22c2408c907102121be48e886e9103249c4404853924e214a2f4c9330bd120564808814916f240448c4285922e0a12457c917116d0cbe490832e8fdb24843f6480592422012286c91f0a191f8e48f87e28e73242439c46e791da1b9a330c8df0cc122b646e8660910f236c330488591b219822f4c8c10bd1220e46285e89103230c2f4450d915a1432435c8af0a191006443840090d3220c2004855910a1002429c88108010cbe434832e902b21ac197428590aa0a123f6c853050904b640a812c80171fb400547eb8fd6002a3f1c7e300154a36336870ca41b079c90651f3809a47ca8a7c623229d476602991d8a3db137c8f651498f6e45228b5c67f22d544f6029913c8fdf117c3f7448f8f6a123a816c1e7205904ee0f5813a8e8f1edc3a347d18f6a1f423e9c7b50fa51f563da87d483fb079c0fe41ff83ce07fa102c1e704091bd63dc86f4843307a410c421f83d2087a10bc1e9042d416621b9058a45f1b0491740d18f6a0342860c05f21814a2e29c84aea513105420783b6a50f092c0d951bf8d4646fc25b52858aee170a941c18f00314a0606f8018a4ff13a493552358cee472e3529267049146861b3842085a304bc8e542cb8596101c168519d809e48d48ce91a0a4c713a4931527d8b4e131293dc07901b949e60169262a4ef1af426351cda39a12ea8fac69123e941a62329068905720ac20088d1110d21464458850a4eb17b42e1512381ea0b74891527385ba4492938c01701e149be32083cc879f11cc1e7526d8d761ba4337526b805a3e2c84f926290fb18c443e52698e1e499e89086cea4cb19dc351916c8e2b18a438a52638cee46c2930c04524bf1b3c91c924ea187017c861517f8266181a2cbc59722fd49763529206a4b71a8c25d5259a3e60b9c8ea52578d46470292ac0fb00dd494e02d83b322bd494601c8018a49f007c0e58070a49b14fc385524b8b5e12f2924c6a523ad491e0428606a48b016426552438cee1a7c3665241820e01ba91fc675230945163749144a47b1bac303523b8dd2) (q (ReplayFast.packedGroup 6 0x1844a2b83fba16a192a157c5fd0bee171a155c2af07f60aaaa2bc433013207da090c08f01a60482a2ac31d02450ab6213830b05594f7e2038403049a4f7aa29c6c90f5d514634b823ca89f0934139544d88da0c163c086410fa50c06182840f0601512e0b0920ca84b1104a1242ad85020ab2a24c24b0775511e0b0859ca88b092c94482fea88706740ed47d58c7a1f6423687d4a883188c830543fa0621f1aa1ec0bb03fd50ee18e8115060550e6140830d1211426622f9098a86f1f7c9db543588be10f41f987df0911506e1f9941aa8670c6c24254318612461aa0ac45f282950be2f685c6a85b10e41f28488a857116c31c87c8a85318f432a542788be0c7c242542582be07f29eac13d27a940e622f90388e831d042c05423874e016c86c50e781a6439aa10c3e70911507e30f93b6a83b04f40fe541b887a1222a0cc08f0559505e05d90b0a82b0c6c2455039863e40e2a09c63d0fb21952791c6191e4550463a99096a1930fd40ed811b03ba04bc02a80e12191503e1f481dca81b095c8bb540b889e1f1a96ac45d25a9461e1f99186a81310c43a987bca80f08ac1998376a80b01740ed54038ac2188432953ff816a4ffaa00c287063211b418153ff815200629fec323045609ca9fdc54327f31a4425853f7910624b29fac76502fa0eea9f9c47727e3418c3df5157a2ae1f1a9f7c0bd02494fb60b3859ea7d7188c816847d006202b40a88018a12f10c484b87bca7d321d441953e78d2a12ba9f2c62308f94f7622193dca7c718f432953e18af604ea9efc0e505f94f7631193aea7b710dc30e86f70f7d4f661158378a7af15dc2e253d58e920dea9e9c0b903f94f4693c8546a79f059c1bd53cd87e612329e4c5690cad4f1e23187db09154efe02e90d8a5731aec95c53b988ba0f6c24253a98c7e3dea458c45d07b61222438c46b277d21a622d87c7207a083a3e0c6c109850846108843b064a4ea445886090c9e187c311848d0916103c4348beb078210ec5de832d154a3134218875302960d6c438886f205224a40fc87c1011e1bdc16648b18fbe21a4108843b275e0c949dc93a90ac222c462b848d278e0fcc51e53c78876122c22393c7276e2bec31c93c9106220945de8431154a4f2e0a281f4a7933ca4106818117e94f1e30c861d1539425e84b835aa78b105416453c38aee166a9e0c08f03f14ee623187dd091521a610883250fbe21a2108c7df04214ed60b6847c916311842458117231521a61f3848c842308441f393b890ab1c0c5a1482988be0c0a108c561042230f2292c76f0f8d124e3ef93bc84232d0c2b085630a9a30b45de842d0c321c0c1088c4d09261d4c3e0892b1162149404793a3274108469d48beb1052315c22a8b430e062ef4216832d0ac21c442a6861f276a10f41018201011e046451e83c50fbe122c22f846117122bec14081e30c7205fc434840110aa21d441b885b072e084416d82aca76b2ef42168beb065a2a949d087df0c3e4ed49dbc63b0ca94ed60f0861f17d6315c22a87030c3231443b78fdd277a17d49da87490f321f042468923063e21fc1408b88a76b166c2cf8491027a4ed42924829968615842b1854d0c7a1f749db8c2d187a2a949d08bbd0e0620a49de8c4c9053124c30988290a49184e2168613013e052c0fc53bf81ce462a9dec61f0ca94eee1f793b9864e12329dbc7dd08c6188c21e82030232122a9dac82903f14ece0738302905322c441453b1925622c429353af8172080a9d6c2c705161c2a9d5c03923554ea619383db230d4e9e0be876507714e9612582fca747188c85753a1968630f404f8aa4a73f188c1014f6d80ba131275fc45d07b2122241ac81110693a567b68ebf00a6014474a4ebf9eda3afc0278e969edb010c02280471ed94e7602284df0d6201c488684bca7371a149825399a6360d3c882539780820404035539583924c0c41e8072a72700bc98d90ad2371411e02a9046a72304bc884538f8d62091a9c6d305020e44aa9c5c3bd00e54e26098833ca70f015c96e521f80aa487c0dc53858cf200843fc87f721f21cb42ca8227242210b4140885ea7070084083912b269d018e038806300e5217e352804524220924196845105d70bac42f8854a70319e4366537f81f244729bec63d0fa54dee02c9276a6f3008c0e79237a46e46e2931c01f249e1ddc931529d8b1e4a729bbc02320454dd635286cea6e71a947c553718062468c0bc536f8b4e130a9b6c07904864dae06d9369830a1f9a170c67900421a9402087f90fee43e43968595044e237c9088249065a10b417082e510fe215c15652198cd648629b3c01f09d646c29b2c4f30da14d8e1a68222a6771a6499d53618d060d54035935f907a089a9aec64320894d6e39f833ca6b300c42cc8019096602bc0bc5357806a12b29aac10122394d4e00f81c920454d462de84caa69f19e4982534d8d3200ec2594d3b810a34ea9a5d2f100e54d2603792f1877a4bc29a3c6a309c200849a2c679266d4d0e00e911ca6831bc4149533f804601c292ac01d0082495299ec12f06d605da99dc03b09614ce600e869f02124cde8b8806e9083210411342ed85da479a99ac2e724214cce0e78072a2f345e4063533189ee4a2a997c1bd00e145b634f916ca65b1a148d8532b8d1613f494550538072414a945c03525154ca6345930aa377) (ReplayFast.packedGroup 6 0x13dc2a48b1b1c3203dc17d8d371c4629746e24e19854633b469bc52316792c6e08388f11c46254e978925490cf001c08382a32912006c204841b059a18142f9854710ce1484a4a8e5100763e049a7883b107e210c43283bd06260b4ca4e811f19ea01044a9939690cf18142f98547020e0a8c204841b059a219a52ec0450d4a526a4fac843077a018a433c12512ed001e08382a30e62522400d840908360b3430281e70be6105c43382210cfe4c1441d8843077a34dc4fa8547000e011c9c6806b09aa136c70f8e5b00720dfc692835514ba2c5c04a813f0fc5001e30285f30a8e34dc33f930510860ef441f88071076041c151801b0812106c1668e47099a001c0358953023e4dec58d49538036079c4bb89530a42525404a80390fc604fc6924007800e010405285211c31391e33f930510860ef441f8807020e0a8c9c69255000e0294290949519ea38e427c937a93eb219c33f930510860ef43989489003607b40f490f51c8e4e3492a8047008a33c44fa8dc89c8f34dc26f8b1b88120a8c20d82cd1c8e088420485f3082e18042758e1b00720dfc690859f06aa162c58d4d378cfe4c1442183bd107e201c08382a3003634dc052800700f24e3403584cd0f4a137c0e78e0926f633aa71ac4df09e238e269bc67f0036102420d82cd0a4238d401c8d37099a13f427c938d008e38e269bc2a31a6d386667a937b1c7134de28b814d0f421e943af8b1d1c320d3469b4e358a4634ce3d08e3490cf041c15194890036102420d82cd0c0a07ac2f981ed10ce488c8848037046209bc2a48d332906148c7028dc51a3a0724022806b0fee1cb438787971c61520e0f38a63162e17cc30094830296167459d54839a3a1b742758b309a6717cc302854903ce18042d19483162e298c59d8753029634caa41c5231c0a38b468e83511639488e13987a71b7d42f624c90b78eee01ba433c73104c6219c663c1ed03d227d617d80f690cf27d408382a32912006c671886700f242dc3fc8805014a148c6d284fd198d42de00d9482998f145c08d856893eb098c1348da091e3148c85e48678812106c16686050be6151c08f8f810a4225da398c41b08221cc418182d3291207b40f4886713ea324c4788c60920343e443148f185460c4c43188f121f2488c8b58c81007631ca433c41b08221cc417f830305a6522400d8867198e240433f8225107e2194189841b0822521418148678836104439882ff060652240f681e910ce27d607c80ee90cf00dc0f681eb22120b4c00d81e913ea42dca4394a105460c4c431886711e20ef4911806b1a3a06ec0de81c91a963814a51c3a7234d528665c84d52941521e0f681eb2212521c03750b785a6332c71482a304c63994276912693eb07b40f5910913ea42dc03994878ff21fec85c886506260a8c65c8ca30cfa4d9a85bc1ed03d64424a438261039e1b8465b8e050546148c85b54879a5e07241308e1293eb011c26694a1290e27d472154a1899a27d465e548785460c4c43188f12446386c4fac6c52335240600d86050bf617cc3008cc7195a36d408389010626218c43388f1077a488c6d280391a1e47ec031806b099a011c4fa51fb83d607a40dd81c9037a368469f8847874e06ba398c8470e62359a4fad19b2491240634e86c50d7236a46d680470ce6138499b47318e62211c6c68cc722d620fc43289f503da07a407b8ce08e63102420d82cd2912211c6c68cc70be617ec30286011202006c6568c610cfe089441d872d0e6232c43c6c04523751cc63708cad0cfe006c112883f11e61c1487c88e310860ef441d8409082e47ec66186b904d2097465b878d292a521c82687310cde1a246678379069e2c72a43c6a9197a4c346509483839e4e5a3c6ccb7195a102420b80390d16328c1bb866f069a1cc4584904d0d4e1c6c669878d163d47ee34f84f50d992c3602181bd23f527d616f80fd0625241607b88f891ef051c4fa48479b1a17cc30281ed03d644242a494890812106c166803703da07ac884801b0462241415188f7190234740838b0d1b8a0b7435580450626211c1234b0d83da07ac884826104c6381471181c90d3e13d48e1923900c523de15181e70a4619f49118b0d14c62c5c47b82dd113a126424e814b1a2631a413184ed1a51241637081ed03d6442465c8c610cfa2414658826319861a7ca41490585ba1aac0228905048d36c691c9208998f36c4a438cc69b630a7c1518db0a93f527c16f82db1bad527e30285fb0be6180467282dd11f152760f681e901ed526e0f681e901ee427416980f9261d5266896806ea92f113423c5495a92a148428e8cb8a92b33042918e1ea9271e843e954918cee4cdaa47d0fb0b2952362ca948ba1f2238c365548983d607b400c5487854232b2a42c0f92139520e0f681eb221232e400d803718c2328c27686cd11d20ef4a4081c904c232daa40c1ed03d201cc9cb80f901de3282a3fc09f03ed51f612583dd04f551ee0b3947987d20762a3bc6910d1e166aa3ac60f20ea1efaa39c6430f1206ac2e354718c4e022404086070816080aa37c61127954bae0b792eaa8db068c0d48018910318c40f08611110151ae1ba9450a8d30a34181546788ce190c0d5821aa8cb142428086b70995518e3089456a8c3119c0cb8216a8bf190c0cc8218a8bb190c0cc821aa8b7119c0d38216a8b3)))) (q (q (ReplayFast.packedGroup 6 0x486c7148a91a96612623f3c29f052a18140f585f303da36a488485432436390c8dd82631b91125e6b8849d028252bc24b8092828735c414f849d028252bc0498143092f011c0228dc904c636a20a1cd71003a1274a43806e812718140f581e70be607b46618c8d1ca238f400e948709b6011ca5a8ba5053e36b488485430a06388c5488093003200dc69481430ff201ba0a1d0b90fce050c24b4ba5998632347288e3d290e52d402384db003a18140f581e70be607b4a5b8dad2212150c2818e2315222cc400c8037046e34a45d28145029601b43bb8496a96f52d402384db003a07b40f4931900de4e3473287f90cb620143988cf7293603dc17d8dd0a96b011c26d801d03d607b428f8e23221236b49c694b38cb64472a57c141295e361264bc4e7192d52c627584f11c3d52be36e90baa957073c7024d19839e346263ecc690812105c1348c7d06ee0d3458e548180de44b48dd523380723492887cd25039238327cac045246646ea64bd39b215a48fa24ec141093a3612649ccb11bae37246518ce4893b102420d849d058e07ac0f6883896130bfca4e46df803a008c65c449d800e35c436f849d290220fc00386df093a1b746b8841b0822324c17f830304c652b41348c971b2e1e6c5844c97881210442424c93992610242089150992752746b8811b18ef262c4d98c65861625f25acc6a922392c2698683a9161241e46014b0981f2364c8878d7c8dbf14dc388449d9ae220fc003868718c21c4438686df03da07ac00c849d0f42327a2c7cf95014912766408c93083610442c7849d18ca0c0c16f8b08893b145c9868c850d52098c64b8681005231cc982883b1086413444e874b09392c2664b8409082e098c1348c7318fa0de414f834f1611163e6408c970d02324c20d8409082217cc20b860118ee0bfc16e949d18ca012c5ac803704de31a42d1837b0b1e31f25accc7718e64c1482891ba8b1f163c1a88b58a8d70f5c1bd483f800e1ba441f94ab28d552b6010801d195952ae343870ca8d705046c251f1806e51aa41fc141107e3612887c047221e47b2423c5a7193520fe35980070dd217ec208883f108e1804359840908360b1c00386930dd2105c3d087470cdd20fe00386e90812106c16386930d6647c21d4c4eb09be386a0a0c007083607ac20481ed0752050441f94ab22120b1c6ba54ab899a49dc27a8c8509a6320241fc00702821ba41d484cd1ae2106c0f5840903da52a43489109058e52ac6308c7319120a7c013934f09b220fc642880726f6319439885170e2552ae27a83a8a95352a427684f31c3d52a664484e5190105061d484f5028143a630285fb0be6180492490e91c8505060a08d7118c2324c63990e98d3e19e4a45934e82830ea40f581ed221205042748c80828307b40f59109099a35c427684e11972386c00c8141083610440f681e901ee43a48cd4141806e3474083801d1c52106c0f38411060633b403c804105be29d41188b5b028205143f387f900d535d63488d74a1bb437413b54a7803a524aa52c3a704f9528670d93471b49524e351911ca90f04340838cc0a903041c6545347808e4d1a967c06f008e35f26aec0531241328e03c80fd241d211e3e98724875335c40f581ed0752211c6308c812212357463948479af235c40f581e703da44244238cad0cf2008436888e311d243e41de822729020cfc0dd81c50396329c65191fd8072463a423cd5d020e07b40f5910925e2211a6bac53700e9211e00e81eb03d2018c03781bb039e07140228da11a7e211c6cd4d5da69e43e4a4943a9875235c264dc04709790ea697883a9290e4b3c01186770922225424d91b90b0635d46ae810700c601bc0dd8c9b008a079c6ed91fd1a25326e6ae8063038a06ec0f581ed04c2326c01e80189937079c0f48c9a9abb079c6518ccf06de05d40dd81d100e2010c6534c9ba84605d41b78d5c8753521c6308c7d29421a7434f86a10d4a324c64d8c77075209749c3826105a6319463980fd053e449aa50c0290cee07ac0f386cf24fe238c63490b921f2126c8dc939b0b06325c639836f006e05e2a4ac37502f1521ea43949391c61b42a43c1eb03da42e487c88950da223a41de948718c231a49cd8c73006e0062a43c023039e018ca4054858dd244c272dc6911cb5520e33b86791bce00ec6ce52238d421b3a87dc237058d396e29b84ae9c8f011c70cc1cf00e134de3bc94930e8d297617f80f693eb19a438948f7907a01aa478c9f522d5001e6b880071b11219e02181bd00d5218e20481e7082e298c59d814b10c62c5c1f4837690c723dc53140a18cfe1a8c26e80a08e6301e407e80a4814343ec8b5400798de32a439894890036102420d82cd020e001c4338863008e028409f8cf7293a0b4c17d8dd10d62091ca4d884909aa43e4711916b007636b209fc0470ce6138435193368143011c08382a3003601e452e88f11c4600ec01c8dad1a5245ac41d883f10861f8c40383bd014204fc03548f1820e13544784a5d8ce61384351917124a9218e00d8a5d020e0a8c71e8e190ff22124431831305a634dc01c8d21293a33c490a93971b9206f40e486bf04ba353c1d38e089a6f18142f985491a6e386a70cc6730c0a07ac2fd85f30c0207b485c90f922d649248848e1b1637148c276849894bb0a8c30285f303da07a435e84c7099a) (ReplayFast.packedGroup 6 0x47046fe4cf78cee1262530c007007e31846f98cc319ee007426f806f0fee1cb45308d5500b63744651c6b111b529866c48df319ee330c00384df194639943748c61007e007403787f71f4e095434987eb02fa46b40308e6b0d7e44c453082d30ef21cba530c4df007e007403787f7101649ea12ac7eb000e00fc6308d89295a32b403787f921f2095471e8deb14c216546d4425598c252b46c487eb195a524c003827704aa016c630803f295a36243f58cad00de1fdc7d387f921f237cc6d68cc319ee35549cd938d194646b471186831cca39ac9528e66995b44d465684df1c7a32f427984ed1c72386c6ba90e8a647338c8f98db4a62332b46f58df31bf21a7c88e47eb800e017c3f582769b8313dc72d4d479be613b46f34a5d8d5646ec12382e719d11fae208800700b2106c02f82fd007e362452e8d531c021fac6fc8de71b8233a46f98cb509da4c423f5cd47264633f467b8ce50fd633b2991cdfd0fee0ef439688e92366237c9918e64a36737446eb92431b89380627b91029aa71ba435e87289a8f3624266910309ea34062758e2294bb001c02f841100b2106c17e8c61023e351c52e84f509e2394252ec05900ba017c01f8d011986355467b8dd114ba52da680c05f00b2340464240db99ea354c6608dcd1bfa007403c82db01b534066c486e90d261af4337805900ba017c01f8e0119ca337c65086a5003a01bc3fb83bd0e5a23a48d786cd1a0619d439d8d009c03017c6fe87f70e5a48546b54dfda4aa32a26a3c00700b2017c02e8d891b8233a46f98cb51a8e37bc352801d09e64c4c92a8df90ff21fdc1de86e90d7a42e439688e923aa46bc6f38e0123664a7c6fe50c5a18a1efa881c5370fc9324e6498dc09a7f0f5c1f681b2914f1a4427a860503d617ec2f9860103da00e4a4880192492016c3518d3f038a16bc92588a721de440c9fc84b30a6e141aa62c6bf05de4782a61c53b2295530635d8728a97f133403754b985a652e2a5ec599292952ee0e5902290831a0c1aa8840a9731cb412354b7803a495403c80db81b61fdaa5ac2db03860e2c9cb912d048552be8288224a93b00d429c914aa92307ac0f6805f0031521e342802f225744ac11253a185e203ca99cc1c300e54c66022806ea5b3139496c40db90161cb412180db030a1f8a96ec4f30d4a4d12928c2db130948ce31c820ea4430164a4e51df801a03da44dc89b0931443ea5494911c3d41fe6f78e5723763732694c61d086e1efa65cd04108f132b66f984e11bd5325e279867926713216a4f898692034d3c480831299030b7491091ba98fb1f9413b4c73a0fe053a48bc4df122d31a60e285af273931866b88ca9020e31ba5d2c7070cdd2a46017868515224e6a584c4d30d464822548d0ad0931298e1f0819f0f120ee2530c6050bf617cc3008cbd053e492252eccf705b6374241fcd9b05b6338a24ec6e923bd050e6cd92151b59024e20d84111611001e6b8841b082207b40f4849d000e3224a43883f1cae024c17f8dcd01ee0b740a0c11f130d024e24e8007191252bc71c8047028635c4a438cc10282024c0f581ed14ba3e0414f82691c1a298c00c804714c200e426a8e1e94c73834692910f11ef23dc9b14a61853e01bc9c687f90d0a43e470f9363246529766b8849d028252bc131809292eb106c20487e704c60b1a482c6b12239001e4828007028707ac0f694ad22121b7a003c905295e25d465e84db1ae21274a4381430a2e001c0a080930d0e4474354923b199525d6a5781430a3e25d44828e1b09b61274a578501185925d60a18517083607ac20481e703da442416393a0920b050c0f581ed18c2147c640910918e6006401c890518d1050e24e94af0c0a07ac2f981ed028625d463991090a8632140f681eb221232042678501184125d6204841b04420b1c0a18c611ae20a7c24e890518d207ac0f68b3924a23e92482c409083608841638c611ae20a7c08594af02821274049841103da07a409e890512f231f452e811e920b102420d8221058e35c40038141093a52bc04987e78d0e426a0a1c49d295e38d46b8849d290e52bc0a18cbd008e07ac0f687e7195a442436f8cb910c701bc3fc90b915211f9e0238021092f01bc98387fa828735c40a0849d295e024c0038605083610242f9801d092e088464b82c70286150c70d921b263238a20a1c49d028635c424b8409083608841639487295e079c4828a6312ee5224598811f0072129459d88630fce3482482c1eb03da0064204841b04420b1c6b8801d093a521ca5781e700721284254897514c22ccc08f87e71a42051c0a58073107a088a3f3c01d03da07a40239319271a01bc32d87f921f2088c07b949b0296344c697824b25b9125e6b8849d028252bc04980070c0a106c20485fb0be6180424b82c724921a1c98c8d28892f050c00e8d71093a521c0038141295e024c30281eb0be607b488485430fce098c6e4804500de1fe43fb88050e5a1cc48dd84968fcf011c302849d0be607b40f591090a86050c00e8d71290e0504a578093000e01bc98c87f9100a1cc424bc26303d607b424b88392435125e302841b0bf610442f9860103da07a417f89048287050c3fb872d0ff235c414f8295093a521c0038141295e024c34384970fce4c645d28d29a13636d25d2d31921720a5400e860503d617cc0f691090a86)) (q (ReplayFast.packedGroup 6 0x3494921853b1a5e331c66d8041290e0a5438847eb8fd61fe485c88948fe31654347829500e91fae0e580728a0718142fd85f30c0223e44688e56818f095428180c7001a00d401880330fd61fc44538cc711aa19dc3688953801a07a447188e9217243e41de849b00de01cc02181bb12a63424a518d1892a7254c8fd48d583d2369468e86791c521a7c36688e311d243e41de8f8d00e6219c70281bb2946352a453c00d006a1fc401980311b1223546d28d1d19da19e4020806f0ff20ef487c88e9044e1b341aa86a10d3e38b471888a71c51235600687f1006600c42a68d8903ce32a47cd85170246033414a8ccf0ff20ef487c88e90b2a490c9048d0f0d424a7446a4ccf80de01046704ca983d2227c85c880111c601bc03992090082010c0dd86a119be340c1d991a692a7052411348d59b6a36ec6db88a78dd21cec34791308fe307a407c810d0206451c67447eb818e00343f580f9021a040c86947eb84aa031c01885030fd601bc03980450396344a3f5c255018e00cc01880350a06000c1de88e90fd61fc402292dc8fe30ef447487f9217236246e291b31a261ba435e929d2412376c350868f1bbe1cec33747eb9b4a366c33b9374818f140c00182551b1207ac0f694910fd6145c29f80c70fe2229c03787f90fee42e439689531f36371446f801900b2333a453c1eb03da00fc00c47f1800652441108276818f36240f381ed01f2043406388d5215a254a3f5c003292209546c481e703da033c16282768a07000c12a8d8903ce07b400d80230042007c3f89491021a050c29f80cf052a0b146cd92ab224e333c16992208287369468e8693058a08f41b5827a800709546c480030a061fac00d80230042007c65481430a9a229c661c53f1af1229e0f381ed019e0b146a78da4828736240f381ed1aaa374406782c51b4a343c34884b30b32229c6db8143224223b23f5cd8903ce07b46618deb1bf203e406494c3018e37f414a82c5113e1fac7c04df99bd6330ca498df89bfb145c67b8d549bf336240f381ed1c7214eca618115019e33c414a82c5008236a4037883d0b2937ae661810d1bd61fe49674deb821a362430281e70bf617cc30081ed217243e46f58d791f36145c0678295058a1654a4992489bd715346c48d4f8a0e47d2661cd89001a00d401880331bd6330c28b80b71a9e42e467b8e1b1aaa36946f9c10d268d37ae0198031001a0a5405a8d4f21f216546b34d4f9a9e07ac0f487f9114601bc0388101037635f435184bd0b4e42740d88cdb037a337a6a7c1ed03d2011c02280411b9233c417d80ec998700cc018803503ce07a406680f919861fe40378073008e011402181bb1c3634846d48dc91a9e19dc9ca94a31c11330ea5090b92926225469045039b12079c0f68deb008e140c3f8806f0ff20ef485c90f911d223544a980cf290646124a9c5170a7614fc6f78f9b1bcd23566c48295058a16546ce47f183ce07b44a94503808e36240f381ed01f2140c00d8023019214fc6f3450381f236240f381ed0a060324a6180c70a2e14fc6f78295058a379c7cd8d9d113e1fae3f885948a0703e435181e70066367446a80351bce520c3518517239a1262001c2551b12000c07c87eb1bd637e40238cc303ce07b406494c30a7e140c6164cc3a90645b246ac0cd052a330a3f5c0f91b1218142fd85f30c02040408687eb11aa23e472b94c3001a4272661c59520aa12ea46ac6a31b12079c46a8d552296033400d803500660a546d28679291d235635180471142490a3f5cd8903ce390c71c853b29865274066801b0066386c14a8da9248623542ca400384aa07ac0f381e90fd6330c00194931c861a7c6f992430cee238c47490b9077a126c03780730b0600fc02181bb1a9e06bc1d38e090392474c6904df39b1207ac0f68e1b006a0064654803f268937466aa81e703da333c06480cf022a36b61628f809aab14ec29f8e1e800736240f581ed0036000c01180211aaa32a49078ccf1abb015c00c4ca98c0a079c2fd85f30c0207b49248ca91c3535560f381ed1c5232a46da4ccf83ce07b46768ca919c5330e12a8d8903ce07b498889538036330a468c11521391fae12a8d8903ce07b43f580450d4a23446f58df9123a33a44a9911d1987008c0108de71b3a32a629f8a61858a033a4a9c045001a006ca4d48d18fd63634352804522451fae12a8d891b92375c02393471b361a4c162803304f608f41b68ddb0cea45b212acd89000e318401f87eb04aa015c02a88d114c232a44a98cb11b92350c00e86a300de32d63fb8cad9f4e492a4a9c00704aa015c4688d890fd629846548055007e31843528cad003a32d465e8ca712a6332c6ae912f0cea32dc3cc8cce995b1a94003803f18c201bc3fb872d242232b416e911d1bd532b63528c61223a390a654c007007e31846f98cc31ba2399400e948091a31fac6c488d114c332b426f8dad1c79234612a8d890dd2001c02a80570fd600fc63088d114c232f46e48d4f003a01bc3fb872d242246bc16994c11c9529866308007007e1fac12a805700aa362437488d1294e32a2468ce3d198637446aa801d0d6223440378e6b0fee52e4a6049539986329c6588cd309c2234212ac7eb1b1209545308e3d19e232f44a98dad89e638e426684ed2206386a530c007007e318453084e10d464d0c35184e11942) (q (ReplayFast.packedGroup 6 0x33ac356c51f24a1125e208841707820e2ca5a83b519da147c4d040db807e38e4a48805d00b2036a12ac517000e31846b880931b12000c343841b08221ab424b86b72922016417e811f1306527c374872704aa19ba24bc007007e31842c484968d5b3e9428b8007007e31842c4800309f2125e65e801d092d162604980031b12162400e873b0ffe318436f94ad198209bc65b81cf00e61fec45786ad269a145c2ab46ad80061ffc2c4801d008e3184a56826f196e073c03987f71f4e1ab466986b50ffa43bc3968d89000e35c42c185df0b5e329c66b805500b645143f547ff8b1200846b38d890126162401181e703da0b1466180ce8e77008401181e703da031c36f8da50a7629822c4c0470126000c6c481e703da1624431873b018e14eca618115019e03e414a82c500de1fdc7d39323290e33b48f98e288e77218c2c480471ae2024c00187ff04c62344453806f0fee3e9c991804700de1fe485c8d8903ce07b488e873b0d520a5406785170a7e4c7471448d183d607b46ae47ff883610440f482ff0ffe23449bf80f291a31ffc453911c90c716246b88d8900061a1c374870b0e1a145c29d853f052a0b144318d890a761acc374872905a6236c17d88d1114f043445348db9b1214fc29d8517008e236c0868dcd1aaa4e3c83d931c91b7011c03794870fee3714396938e90c7011c7c08da5021a218a46acd79290e359a468c04700de1fe487c94b3044916260038d890006162444a805500ae1a1c35986e90cde011c630806f0fee3e9c39687290e4a0b4c9c78d43235a1de46ef48958d661ba420d841112ea3e7241fc07926d516260238c6100de1fdc7d3872d1ae2000c2c487eb223a196c3548ccb271a098c991458998c2001c02b85888fff1aa43588dd68fd712d4649949f271d1626482911d0d52375a12ac5fb0822105c3008d36828712648568224818f13f472d40939ae200340038033006200d400d80031b12031c04985890286095413487eb008e1ffc41f81c9112a01c43f887f71f4e4c8a44ace2919da0404984483f801a001c018801b1a5e22545ac47ff9c2633ac35493548fe312440e487ff10851fae70d8d211b5233c4704868502024e5239dc7f90fee43e47d384bb0cb61aa41128db484ab362406385890286003400d909d01f235f45ac8d8c828700340038035099a095429d81430e211626001800d000e1cec6c440938fd6031c00680071b12000c3438589001a001c01a8dc51b92135400d8dd701261aa49aa8ce48fd700340038035018e0ea46c480030d0e162411f801b001a024c3f58cf1239233f23f5c045020201bc3fb872d1f4e46ec89e8e42828702d40a1425584aa13542738e3884ab386c26d8e1e828714ec2b440c7801a001c00180c7047e050c02286b7006600c401a801b001a362434394b104aa1fac6878d25021a01bca4387f90fee0a5485c872d263a46ec28b921b1a5d1fae01a94b1008a493c3fc87f721721cb48dd9367006636243428db50e771a1c2c4c6e90e16030c3864255a96201146c48d1d1b4a387c0e5810d249e3e549b087f71c5238b439686e90cde1cec71886af11b6526c67640c78006003487a80c683bf072c85440c79ad6031c001800d000e00cc018803504aa043413481de84ab000c00680070066031c6b580350036095413481cb00e61fe485c90f90b1238149968da08b13003400380350066006c2c48da5253a36dc3d08dbe8b13124498d8d331c59140e342939489231a1498142e185c225040a3895485c3052c0a4893c84ab003400380311a15077e70f8d251f024bb47064143801a001c01981eb0bf618040f4911704e60fd43cf83df035e171a063c00d2462000e6c48255000613348fa8d47018e138427984ed2952355470d8143001a00cc86e41439b12079c0f694912986033c6e28115052a0b143528ced1b4a236c01090510b29031e00182551b1213348fa8d008007361412a8d8903ce07b400180c703be006c0118021003e52446aa8143019e16246d641df818e000c12a8d890922077c17088d103be36246aa9491198e00d4018803319da379c68e8da50082040403781cb0ff24d8487c87f11c590b8612a8003018e12440ef82e1292200d401880331bce235407c8101213a33b2170c2550006031c24881df1b1207ac0f682e1221216247c08e571bde373433c87ea85c3371428180451bce33b408082e100dd1626348933085c3379ca4f895283bf36246aa808f03be079c0f6800d007e017c02c80cf2296237c16280f91b8236940378dc505c233b2248c0c7000609546c4841b03ce10440f684910b12333c006803f00b20bf446f853b1aa6530c06780f9052a0b1403794871b3a20fc4a948df9bde237c6e648d191a237340228cda91a3106c2088d5311a20bf266dc6a519b5237e67a81012932237a66dcd89083610446a9949b05f9333e2c48255291200cc13b4ca9820201ba4a9c7f7077a1cb4474921123651fae02289208a07034c84e850301f2045434f8dcd008a443a2c4c0c70006095402f949100621fac07c8d710202162484e8cda8b13162402f81010a061a7c9354589a92200cc018805f198e22542c48def114f040467a458981f236240f3853b019a0a542c4804124c516262c48ce2912b345c0808cda8fd709540019491006600c402f8677018e36244a987eb1a1e) (ReplayFast.packedGroup 6 0x14dc282507f8662415283dc3350e8d415612583b6a0a31b743d748b9866a1d6445c4fa584560df27cec78124dd3e5618a82c89cd70ccc00c4dbb8c4a127c6dd859a9ccf10d430e8dad211a1efa732c1671b49396e12680eb0601395e0ab80188527143c28882929c9700d42844e3d88fa38f41014e47a5a21082721c0590a0938f601880ca9c73080c23e803122c538d683983f692130c444844e31a7d20e72716c1091dfd38a619a84209c47035c1074209830e08226cecd9d06fd37f621f8dfc9c3f32e47944e1b8436411402a80f088eb410423a4e19806a12ca709c017036938362b58fd69c13127c2a04e0591be53040684dfd85920d7e1af84209bf3191423787d69bdf1c8c3374deb86be0b3a6f3c30f1e4932f63138cbc9bbf0a2c98b4ddb889241d26ebc89308f1374631b820e9b9b209441f4dc98e424c5a484c42b1e46242449783ff112611ea671c44119c537160c38637041936ee2fe8540818b10fc0b680c5040936de0b385a09b6b08cc13e4dad8c3a515a6d4c287206d369624f85a09b4319bc3c38259076d367620a82ce9b370d8c1674d8d8e9647a23c3c77d0f0e19ba6bcc44108f935c6115827c9ad71a549ac4d67807645e21cfc4d3073d1ab627a86ac892f136424b41df89d6077a6aec0452969356635291c29aab079ca384d4f885651d26a5c0451c31351e26f8e4691e3009c4784d4389d2498a69bc4d922d934ce34292f29a5f134c9324715801e1c52658c75f1961349633a92228b131a0c2c44c65861e3192690c577288d219e00f886690d318e44344d1d885e4f2a031c01d00c5346621f93d88a9713d42a54d1780564d8a689c11725bd343e02293349a17009c91f402d805a46c2684c0352389079602591d6825b07940964ccf862a333a665c4331995328631c8ca08a4b115429248a7886e229a176c05705d9340e08b93a09a0300bc98e4cfd80a64e3a67ac31d27bd33c630a940899db13ac8ee4ceb8d7a4d42674c1d12845339622193ae99c7189c9da4ce188c2462a462c1e7118908760f4821c99bf10f4100453d8d2614f239dc3670e751a0634a86808fa700ec8c0448f88c6123c93687d299a7116c81f893119a5336e230945c99a718e4650820d0eca05f42e34ccf88da1c8c12790949997186ca3f4cc78c7e1952661c61b08f241cca3f4cc18fca47d41634cbd88fa080c04090d0996f05ac1024cb1866205b4a354ca78c72248c497903f1262224c107942b05be3c92650c45b0f8d324e21b861d104a24940fa93d520b1321630a8147086e07d2640c24b22ed149631a852498e718f423487d298df185ca2b4c618c7240fc498820d071e1f1a41fc61b107d2d8622193ea94c302e4a124a5d8176512a4c1c17f204925d62338331032e0f544a9c783077124f603c802518e5247631b81810419211642287c691f311949d248df8c8a11bc3e948db8ebe4fb2294c5290c95234621f88d091ab10fc1f5822b11a34f149ec48a78c3a07da44ac0390b2e4fe2431c629040520fe04d81f68eff1dfc8f7480b88de49a229ec033058a08f2298c5310a7a181a1cfc0230cee408c3518677230a008c47188e121723e9c24d85d119350e761cf83fd07391ffe8bd821a8fd7008433c90228e7704c49ad46df808a4842356c67721424772340c039259518160178685093517ee35e87248b130d54113449780a645b2208c00d098d0ea624f850884ab0e2c8e541438a6e1c2a0a0c05501ed000e0018c6e81b71a1401781428127014c48e4007805e1a1411240039b12000c04980db000e0ea40638e34800f35c404980031b12106c208949104aa001c630805905fa125ca4f8141012652446c4800301b6031c2c484eb1b8916260018d7101b6024ca48825518c2001c02e80591b12104420d82fd092e031c39d86b7099a17ec30085890f3e171c261458989d638a4a558f9484ab036c2668d8923ea13ac6bc40db9ae2024c6c48003083607ac0f3841103da036c063873b04aa524427d930d05fa354c00c803f00ba162429d94c3019e03e414a82c511a91626208841b05fa527c20b8c6100de1fe43fb872d1016162452e8cb119ca350c6f1883f0f4e0ed45b045898c0a17ec2f986011996375c47c936d1ab1036e06d82558b1235f206dc09303da07ac00c80db000636248fb8093292235c420d81e7082207b401f805d00b2229c17e8497293e0954162826f019e145c356802300de1fe43fb90b90e5a1264340865b0f42091c6f146ad9a9637147148e050d5644ba340c0230932196c34082471bb5125e35b91e084ab229c24b82551c3e41fc0119498892f079c0f68db51c520084a43806f052a1fe406790b9263d09560f381ed04aa0a540678517092e46ec983884a892f366c6e28021216e4c7212acc811b36521c6e240db8b1235c40498d890006106c208800718c2036c12a86ad2922016424b82fd023e44d490d8c848d5b024c6b88589000e318406d8255007e36240018687197a007403787f70e5a1ab402b8dc9237648ec72146ad98c2106c2088cf1023e225472183032591125e0498d710b12001c63080db04aa00fc6c480030d0e106c208949100ba016498582fd023e1b7c03787f904de125c6588ca7194252d465b4497882e10441da81e9092e37146a18ce50a3e01e44b493691341125e3f584971a961ab466f47eb9c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x552638b9528aa8f08bc1635545a45617f4a9b5543826e181aa9bc6250a9254dc2a35541858e1ba4349870a8bc7178c0fa553f9d121082a9ec017002a03c2a9dc781236954e63c187d6aa6f127c2b653c788760c849e34357885e05141ab8d1caa6b1e448da5533806205c2a98c0c3058d54be3a2857f0679531e22d94c6aa5b0ce41db552b862a092c232903c86b30cb41ac5529862a092c84ac465212952b622794aca6a719cc9a955278b3a167c3ad84aeaa4b545c3e455238ada3f5aa90c61d2a350cee3db833b084153fe00b801101914ab600b80c8a1cf40fc49890e6a2a31d4c30a8149212d1f1638b87c4831b117c21d831522a1062621492ac801306340048188a0cb419482c813d29fd547e30b908d19e1547632191b4aa2f10dca8b551b87924fb468e5519845a09f28f4c74d23d1545e49a893b2a2b53b46eb55138f121ec2a88c22d01860b2a841c4612105543e190846108764542a86c18322b1542e19b83b891871dbc46147f38fe60fdaa84c3df076d541e14e887eaa0b137c358905caa07034417892aea5bf11a496f54098d6e19ba1a3c46728110aa61a382a8aa031b7413d54fda9fa23e2a7fc749208553f620a8c80a9db10dca7654fb866e3202a7cc2f106513a262bd857906790bd617a8e88a2b311543b791590a4953de18d848ca2931d5c8a454f5a07e24c4445841521cd53ce143908b126a20c487354f18d1a0b2aa77c7650f6153b6412892520ca53ae1a89058a9d31d6c3ab8deea9cf1d6c3d94617885e185c0a581f4a9cb112423c508b886e187441289252115439e22d90e69b8b114c6e2508b914e422c3df54e3831e0cf2a70c6b50f25537e41281f486af209c4378356a7d3061c31b839b27d20832a6ec75b0cdd536e2fb8542a9b3040c7515493a92622326f7c7211bdd535e0068172a9ab0dec01b8378a9a70c0c17f8057228d5346009800d0195533e31c845b0419318622d8c60a467116c91954cd895205bc86554cb8c4a15242fe85a2a993436423e54c788f2410498854338872117ca1954c3897e141aa60c28d015e49623ddc29b0f7552e638b80d3060152de2bb940d893e432a0d3c1a7281952d6347870ca96705a411dc23b06f952c602d8300a95b49ec3e454aba7d20e5aa54c6930e19529e198875d0eb2368244cc7b91131528e2bb94a18c4a127c2cd549f8cd21c329d7c931275e114c0f1903f126248cc1c980d310fe09fc181549d834e068400c549b8c4a410a1c9c4550c7232841c9820c9c531edc7145499806200cc1be51078c4a441a9a0c46f22d94c5e00680f09d13021c9a04e819d023a2407d81031e2549a62bf86069caf109c23d48c599c611040f3862925c2231438a8e571af14626233931682db1d7c313816c911718e422d888a85573c8c8c482aa911740fc4989268906b0ddc34b837a82db05b482142ab813a1c0c155429385261082087c835021d149e4458526a92724c46505489889e11eaa41c055035d520635c825ca8ff190c10f542d88c61f6ca165475a0c611eaa38c3290fc23eaaa35d06320b1511e28e8d00a847118482254098c8606ac10f47e98fd201c28bcd1791b594fb683984789f2b0a1c7ca53df8c2e4f7a8b2d165001a45329f5c61708524f7e0a381f4a7b3066ca0653d5887e08dc98e53cb88c21222393c6bf0e4d49b63b2817d24d94f162fb80ad01194ed621b883ea75f1c5ca1553a7886e419283dc57d0ef61d6483d53a581a21e746fc539588b618e4935942aa07b116c81e5359811e4d629c7c1c11d214dfe10d805520893cce21f8169017e07f2779c5f504353b1e16e8fe09d133a2477981091e653a067448e8101fe3b1a062c62701894db66838c9f01f6335a9b5c5810c0d4da641b893919414d8e31b845b0a4a061c935436386c610829b0c13d03b14d6681488a6a6ab0cc43c183b6a6a31b7413c534590ea0e7281ec28705fa42540698717207a48ca9a1c23911a145163229144a66b117c19083e2a65b1334367503da07a50aa991c78311bd4c7e2c587bca63b02fc16353178f1206ac1dc53118c723ca2985c6190a421efa96ec331246241a43db92dca60f11241e38478a6074bcc0da5139a2721d5286ec64508de4372979c333025e0dda976c42b0f794b7e3c887d6a5bb0cc483484650f723682967c56b20054b2e0cc81d6a5931d7c0b3837ca55b448c41f52ab813611fa174c23f01a60ba2952c429107d4a7602a81d4a5071b743d9527b9bae24ea937c19d09821722936cca124d740f4106526999424e9c10652658bda17f42a45263904a0c44928c88f08f548862279220a1cf50ac8739232a4874234453523f8f720a2c2105231887e08e43ae83789c4718e47115221924624bc908cc611bad483e0ca9282a41708e43ae837ca3f7063c9f051f78dee1d2446851efa082083213ac22b04e947762bb8f3ea3af0cac43f51d388ae083a8e6c9250f7d47160f5833320cd46ce30e843722f207d28d8c6d90eba1eba856c0eb215946b611b816306f9460606b84571ba145e68469058a2ef1d243de516da08a020470d514b8c8a3dea8a2c421208a44d60438e1aa25f055c0b48018a24741cc23d4e098c4a382288bd04108f5443e820820ea1d3144470d50dfa4a6076a86ed0df00ae4ab2869c663241542de20a840706f142b60748018a153054c00c509d8a0e) (ReplayFast.packedGroup 6 0x6c01c96232731336636d86b519ad212e36d86b51096335e3db87b90cdd212e66b884b261a1334917961b0f2e1e6c66c8e7b1ac6341c0e393251bc6327c1c5801d1aba4e64701826d1b7d3366266884b2c42212c26686b50821335e425932b0f36335c9928f1099af4cac3cd961b099a212c9178efb038e335c3cb8f1919b20e2cb10801b00764e647875621ac4e1b6c3cb86b5096212bc29a852b0b2e5882b13c5bb0f81212e425879b09be3f32425c79b1d69201e0f28731100e212a7c4cf8923b15896b1284df09e2403ab12cee509ae3b7ab11c1cf039a3a42b10d0430985490600e9240ac3f0084037561d808601c2175c45105d5586e3cd879f1f6944ee358913a8cbf1d5432f92069e9b0d547a64229805e08a2b0cd123204d50fe2278635287e56eab0bc621276d5756aea940aac2b10f4ab856138bfa17bc2cd561196921c0c621560f8c764f5ab06c5f50ca126f6b0589bd0a9e271ab05c5550aa6308ab04ca3513f2027c4f04a49948229242ec8a2e908b18c442256078c4a166ab02cf81203a0d3c80154d7802a535a244c4392ba21222b01c61f0b3617d432a56018c460812affc61f2085367621f822b1b3937ae21f84151bd551de007800d258148f6a3b870b0f7248f2afed3a72bf744a4106550d865a54329e7c33107aa4f3aafcc46b0c8a4abcafbc21b031e42b2afac6b7098557ce36a84feabe318444ab55ef885e07d21fbc89307ed4d561eb9354a9f70fd49414d478042351a38ac1e70e2908262298208a3f70f74a7d4dc982aa47ea147c28f1b9132c62208cb08b1300ac2c4546f885e51ba675c05d19d54b6e20d80030dee102416651c180a647025ffc05525b50dfe220912f1cd60dfa512c4a525420062510ca2517fe176c5104a258bba176451255ed88aa2d7aaefc4292bbd0cee0f5833aa6871a249a14ca78896329a618c5d50bba176c61855eb889e112c2248b6aabd3414c1bb55e7886a1ef2af2c43303ed578e0cf9212a39b10ac8e652c987da4b22af0c013001a033aaefd3ed03ed29be0a98a6eabbb1a5425955db8c6218cc4b8508da11a3c8aadcc44d1239569641288a7011e10fc1668415192540ee64988a7082a40ea8e9c0d723a53a0e740810101fa04147414e7d821a042c73e556d80ba1322417c82f0c953bc6362866e9d0f18cc4118825207e232c10781050c9539feab68e7f1d0e041c7785583806a12ba70cc53f1c312956adc95828deb2954ad28e87021a3c9a148c2910de9576631885e4abaf17f42f7859eabab564c49c4845908a192aae9c30f06222c4aae8c40d08060de2ae7c15f03b9032e00b8011019557362918f04ab9704cc0b955c9889e21f2ae3d499229944fe21c913eab8b021c21055c38b32150a950c57b2541330e2198cc2ab07560c4a255c1a25e11f2adfc08f2b7b10a40fb55bb88565222adcc5dd0bb2252a97ad49922c529be2bf92f494bf29bc52f830f14b529be188830d14dd56de344868d06f125de4bb89aca2af1a2c25843a188aa455c1d055b58bb62e42ad9c97f131a0c2c4da559d88ba117c860493f927e176c4b64e2dab3a38b29b5c33308320cd49b555b1888239ac897837aab5f10aca4b55ada4a6170a526c09b149956ae31987f5041556a605b8018a5430ccc95052f586664bd24fac66313e9569e226847aab4b295408081051d55568e3b08378ab4337e4237922f04351f5e20187d6a15300c485454d98d2212aa70cc6911c3139fe08080fd1cfd3c8679094d91e0a03ec75554d981fe040c73f482f905e0832790cf271de204247434a559e4253647cf4369813a026452a435f86d20d7a95ec7b506624af2acfc04f04a95676ace8f05020e3aaaacec10b021a39fa716cf9f1c5a3a8aacdc3c103b525de4c2830b12ed566604d8a5eab2f11040f395959cd6108213ac3e904e9564e459864aab2301540ec5475885651d497648638176218aac7c9251e455636ac68ab3061e2572ac6c30b0622257aac5c633089a5626325882f041d561e65c820eab0b17b409d55838bb626ea709c0131c2556063138ce4aaeb0f8436b9574aaff00540068178a9bb1d5ca6e557d999641cc72b52c1a19e0772159c2b3258155ee84387beaaf3066c12b83baaaef0584102557584a609ea690c6271a411fc601187f0aae701c441e8224aae3189c101528987be092c94488f8aadf016c12e55658fa608f4349854081db03b4a41531d845a4c72175c28105d54f2e05f815d03f94c8e2379323060a06d21d7c3af2ac90ace46f843d279611bc322821b07564dfc95780d103ce1ed4ab2842105ea0acc0fe830521b555b677f8ea301f63c8298bc00f262d55ae007800d01dd03b600b801501d955a6282856caacf08f401b81dcaacb04d43a1c7430679558ea8193cca7d30cb422993e8aac30fd40ed555f8d1e1d8aaaac62902ba5552a7dc19129f5413e8278524aabb10ac1e18cf120c7418c842555b8ebe4f3aaacc18722b153ce21d845f062e53ca65bc627088602fc65b4e2388b2388aaabc43b116153d623294f486b710941ad5555818207faaa9c3371901554621587beaa9f1b0486650e98bee43a25fcc45308b62fe2aa6c281085a214a960c43d258132061ef8c80aa97003c00b8176a4db1cac3634e3588ca092c22d8639190249b41db4d1d879238d468e5531845a54c223ac3c308e9)) (q (ReplayFast.packedGroup 6 0x161c0e782bb003a32cc15c87d323e2377433a88ed11c223a47d383bd23da01cc6f080f90d7637648f98d3719ce373c29c92f48577073c6529023057619d48f88ddc8127138402380931a2a4bc49274093839e138402384b50b0e1b24049850723c6138400f8b1b1a4e47d49018d2d1a6a19cc35d84971a61024e0e784e10b0e00ec636801f1636046415c85392406458c69a8cdd0d76024c6984cad89c2011c25a85870d3a1a6401d86c90f6e12cc99d87630a0e0cfc11583750a7214dc2af8b1b194a073c038905d0ffa0b4c7e483cf879e0ca2652cdd5039e19cc8114c6d89c2480258dc01d003e3292369c2bd18f2137436944bd807652f215ec6991aee1ee4301841f0bf2104c2f88419057a31e4643954f076e32741c68bea857b1b2413d82bd163612f47204b1b857a35dc364827b0d321ee4301841f0bf217c4aa784bd1baa3f74022891989ea417a15ecd770d9209ec00289190b0e1af42fc86990be21ee4301841f2a9e0174339869d16360af46b64b1b8ce6161c34e8de11cee011427a81cf2386242c47482e7077a34142a5806300e634d458d8cd4923319cc6bb86c904f6161c34e80051b960af472686bb1c8a246447088e90e5a0ef46878cf300aa13d40e7854b00c601cc6918cbf163703e415c80811acd24662c3869d22490af615e9140903b13d46a5465d803a042403740059fda09b40028c7f1b86383c6a480450d4a197470b881d1232381c90488e9077a0714467491998fe09b4707881d008a1ee4301841f0bf217c434c954f1c164b5c63f826d1c1e2074352891f1c2a246415d91c31c21247e352929e923317e42f887b90c06107c34c954f1c1647c468d88dd803e31a240ec4ed09c2381c70586c10b0d19760028c7f1b8601146a48fed04da383c8d7884f0e5a0ef4470865d09ea349470a91f11a36007c997465d9fda09b40028e0f1b8635248d7872d11c21a9415d91251c21095600e8673163500262918498800b3fb413687b90f6e09543b2865d000a374c6ab8045071a1abc8a081c3109a213c41083bd103a38940118071099a3af448c833f123e237411780090cdd2376a28823d1cd2198c9b788dc923f003401b8d2b24fa467a40ec26d1ba6450442783bd109a20840e1838d0eca161c00487d3067e2462004c26d1ba601143da82b9062a0c8c662801d00c601ac26680fb19f249b40798059040e13142d38008800b3fb412a865d097a20746ea867309ea001240ec6a10cba450439688e1224a12f46c540058d421b2c0028045123d001647483bd11c220746a2838f038616c400244bd8f7212f232ec26d191e31e463691af0e5a238442688b7071a1a94365865d259912f615d94a884ab3fb413684bd04aa323c63c8c6d193a1a9492e86c10e5a161c4708f8b190509563dc8603083e17e42f882551ba635146f0804303861b04aa785870d2e371c6ee8cad119d095602282550d3a1b047368d6124ba070c427872d077a238427a8e4e919f13b499f4255808a1ee43db85870cde19c434b88cf196a1a9402282550d9e35346af8b099612238a65ac8cf1aae389473481c3004648da656c7f9161342e467648cf89ea13ac71244bd9fda09b420c8413076a32b42c38f511d2a12f44678c8f18f248d464148cf897a233c65a44bd8f6e1ed46ab8d611aa2353477d87930b4e12f48de8b08919f0e2c0e18d65119e497471f4d658f6e1ed4426884f10420ef400280710b4e008c3c98e32996b374c6a28dcb1b8e070c33b9376995b3a547f6826d0d3a35946e98c791a8a372c2708cb50386138403180711966007c15c8d1523e2377494f8cad11c1359634e8e951fda09b46b286bb1cda32746b08e4d09c249740e1884f0e5a0ef44708e4f80c601c494f8cd5003e39e415c91f11a69359634e8e951fda09b420c8413076a1b1c727838b18da355c6a884e125ae3592727c5f90bfe171434e82490e5a2384136901d1c9d449633986ca9c9f1a7471f9125253e393c3ca8e48a24b13d4643501d8d3a092439688e104da40746b2cc6d1aae138494f8d650f2a357a80ec5af17e93fb613d86d704f61a3466b4f519ea2320c26f8e1c9ea313442758c869e3313a42778e209e231b042e087928e5f1af43974f0f8d761cba2c3c7b90f6e1a6433744958cf6161c28e84949df71a8c3528dca9d7b38fc71284d5191d38be33b86751c5d39ee99d855d2699226e28e867d1136156a730c2a10449380e02582db1215378e026925a9b7f1a54aff47ff874e1ffa6b1ce131c35341e38189c699b310f40fe490b8d4a449243dc44d0c66179243cc88f02f72094492817b20b1212e31f846104351ad615095728cbf10fc833923f0e51006e3cd801b1f821e6c2758eb480371e6c425801b0cbe589427893251d85197e7f693252c49006e425879b1fae1e6c00d85bb89ae3f3200dc84b0f36006c73084f1193d006e3cd87971096336443d801b099a48bc6b1961b0db61ad40e3865f09e23e0499d87e50b060f2c1a885bb1ea1197e66c879b0f2e212c43d801b099a48bc6b1961b0db61ad475e933b0fca160c1e583511d2216ee261877b0b76341c33743cb87160f2c43c865f0e5a236243dd01d09e23bb200dd61b0f36212c266922f1ac60e2c36d834f0d06006c25885830cbe071c1e5465f90f621e4485872d0cbd358e7bb84f11d39341e28785968037) (q (ReplayFast.packedGroup 6 0x3756233819725d136de3af8db69ba7425c49783fd1bad373e31480bb0409372e36e8504890f0f442434d61887235826e3c46f28b9370e314943c92a70cc423489529b1b13547564d6788de386a409c431102633c26b2d07303e9358619883d106f5357e2159306876b0cc41e8845d0769356e23094209aaf0fac7d24d5182fa1d942e44d4d919635264928cf09a8b11a49aa4d398aa6192a698c17d204934b63b28d2b8c62502a693c79b1bf1347e31d85c29a3711849ae4d1587ca44fa687c6230ca934163ca80d099ff11aca2e4cf98bd611f2679c6410c0d33be1c68f88905f18cc229882e99cf1e542e14cdd88d6411266ad08d19953346235821a999b0c8c11582ca998b113c23c44ff8dba13fa65fc5211f7932ee21b8825124a4c2c4534cb58e9204f48d94cb3811e490c69446b58cfe1ad2656d1d509ca4282035c0fb00d53296020810309e601ba633c04318cd31e63968fa725360922636c047004244aa633c021038601c2548c51f1521002633e800898c7318c7af85b11f95318e2d785ad1ed12c6e33f8e609613153c61e49f593ea3f3c26e8fc293eb13bc26b8fc4893700bc24d4919886e41d469449158ca61f82363c6a5021a1b1a24ac4952172238c8e1490b808a242a47ec2d30dbd228616e86de8e5f041c022930e80534a8c8dc400980520022393c1c721ed1c4e023801f039201c235dc011001a0e9c0da46978f721ed417787268a4738cc7ee852319a917ee8708c8b09c238ea2c3c7750dc223f448a450b8f721ed42fd4005800a142c26691b70d75142e35d850b18e2001413185270d2e161a373c0430386233a369c6d12472233a2c3cd871b1e2c24368450b9af6142c2c380048d77142c6bf45878d3235fc293c7b90f6e3bc2285cc710a1600141318d868a17138436884e10d46011c45043b386ea14f21b6c7b70f6a1b0c1d98792857700dc99e4005800a35b212ac53d0249001663882550a161cb4470800509c20aea002c50b0e5a238442783bd109242e412a86a5000a1edc2c386990a4e0db43b185990f46152c69c45278d964d9429345878b0e1edc1b686970ec6160c3d18e370b1b19dc27691e48b0f1a9471786ca8a17095427a850a8a4f19cc33a8e731cba3804724450b84aa00142c3850b0f4638dc01186ba8a1709542c386d30a4e142c6c74527808a001413582550b0e35cc47483bd248223847d391bb242a1a9412483830dbe0b4c7158cef1976020429391af1a9a01542c68e1d227647e42d380f921b601bc00f8d1e8b1b1ee43da872e8a4f38ac3dc87b51e1e38ca285c2550b0e1b4c47190b91c5e1a948f28d8d000a09ac12a85871ae61b4c47483bd00464c6408688e32172011471791e50b1a33dc92086df05aa46ec37c850b0a4e1b9a369ce2f26e91aee33b87b706da1a5c3b185830936427c9ba4587800a09ac6b9804504aa1a94002826f23761b4c35d8e59021a161c1b6836b1cea34c433a801f0d8f1b3491c93188b0f01148dd921519fe1a6435282490f72180c20f85f90be2161c73b954f1c8a4bc49208073199a14f47388d5911c23e9c89d81831ab601543894587808a46ec90a8cff0b0e1d948d786c71ab601643898ccd25e24902389c0450a7a020473891091ab204bc4748d31077a007c03746bb84aa1b4412a80050d4a011412492150da6161c35d891925e20e0c4708fa70e2524662c386bb0d7a48546798e4d1c7646bc0868d5125e20154022924100de32fc00f80812722348a369c2550d4a485402291bb0576238447483bd24821b4c36f82d322e51c4e89d85a70d4a492c2a591ed1ac234d4682805521b51b4e7d3869919fe33349988115010239148fc924b00aa356a15dc6d104ab00141378d86812747c43d74005812600146c340938d1a1b5c66b404b8f721edca0440059aee001420984190d9209ec049825518f2320c352867725fe321c15d80010096319c38e83b7193a0e343658c9d0cee1a943db88e311c242e43968911048a0b4c36985a70eea1ccc274927f1932126c635869713e91b4e02e8677081617c43698c8b022e3db48f3820301e21334a29800f002e384c24d81dd0b065252369d2d91f36318c28b803380660ae415ec11322c50aee97f8c870d4a1edc3da937311c21cb43878249193a0e0c7884255812609540238d2f1af509560498d77000a09546e38045123238743db87b51c660aec2e086c1245e19c43c984cd255109566bb80050cee13b412a86d3057a42e447186cf26ea3bec38e8de0857b35dc12a84ed0cee1c4c1de88e926ea0af240ec1cf119d1c4e0118d7704aa207415e46d389da19dc35086cf11c6238485c872d22820af66768ddc84ab13b433b80230f721edc34b82bd0d421b3c47188e111d242e439683bd23ca12648a085830a2e1d8c118822b06ea1c4c68a8dd50392095403880731966010407c916319cd0af634b84ed0cee1ee430187b7083e17e42f886d30cde553c34e86cf11c623a485c83bd23ca0af44fac58306ea1d8a369c4ed0cee008c6e5937511d20ef440e42bd9bc234d402281c9119d0aee3dc8603083e17e42f88e332a9e3872049cd770d9209ec15e86d31636024c27082bb13ea00749788d4a9637024c2cc8cac93eb1b2413d8b1b0b0e19cc33a8cd11ce60ae429f89f4963735dc364827b057a1b4c04982bb09c245ba15dc4e1008e) (ReplayFast.packedGroup 6 0x4dd263fc67922e131d635282bf8cf2499a15ec2bf05792ec626386690a292eae0229385096d1f4632087810fa12e56081911c8eef0f5c889465d821a4d2a24dc49b1d521344753449b89d6137c7db437786361f82017cc9d236e00ba06dc0212c3900be0178caf193a1ddc36480db000a1ee430187b70bf217c42ff837724921a8c24d865d067e2e54361866f0ce246144708fa7193631d25cac5ff0c0600142fc85f12492126c6d187b70f5e1a5482987631a22160c0e692bb0bbd197664e83770bfe180c00285f90be2492424d80db0eee00bc65786c90816106432e87650b862eacaf487ae8cbb32741bb85ff0c0600142fc85f12492126c3bb8caf0f721edc6de86c30cde19c48df449b800a169c2d685af1b7a0db46a0437781b61ddc64e802f195e00143dc87b7081617e43da84190bfe19e424d869520a619bc1bb869d0d861b3c2e188e321f219745d88bab044e094c0158b950ede34d232ec7770cf2036c64e8caf0f6e1ee4017849b0d2a19bc82986c30cba4424705834d1a45197632e8e168937036c3bb8679195e126c647918511d20ef46bb834f1a8e326224dc0050832102c06d8379195e2eba017ccaf0eee036c6cc8d0b1ce635ec0178e0b073e31fa017c6792726321c1cf8e491a4a00bc33c87b7217243e424d8d01000e089c2c1833f0ec61a3c3818e40990f19e43db8c87193234cc8c2833f11c642e487c849b1a02001c2c187630d1e1c0c6484d2591c6488c3ca8e4c9a1746dc64e4caf8eee327427a84dd236e321a64ec7770d92036c0028278992b0f0ca724c8f9c920d3c7054c8b963a1c0c5da404b8d16012a641c1cf2a091dde6c387b70f721dda63dc7b90d0e1c2a635c3c7298d2296a8f8aea8eef1b5c90e465d800a36f41a68d348bf7342c3bb865c8b1341ccadd40db81b631ea25bc0452c3d036e06d84b72256389225bcd99000a1e748db85fb18ea327464386790d4216248c288e10b5a3e9c25b45fba36e13d46cc879d000a35a46ca8d7f0cf247b48de92228b13137464340db9ae6366406d8e730bf6120c3d1879d114a322c27a86a50f72326464e873309ba13a46438c830a1632542c490f911c64494648869102851626352858918d600e46e08c910dc240d48924c8b8d4a1b3c47188e111d243e439683bd18e2011401086df2c3e165416980f921c522961328d6c8bf71e8c2fd4477a14a11da06dcd992256036c4524c7ba256361a48ad54d111d22966d385f90be21ed424189148bf7001433c86751b71036e06d85fb0d2e35ca2fdd12b01b609942fd46adab1e223a2fdcdf51be237ec2fd8ded000a367c33c8d37008e31ea2fdc0051b3e37ec6fa869f0cf237c42fd8527270231ec47190f90d5a00841138de90d2a1a446ff8df70dc247a2356c0051b3e19e401790a30a3a37dc34786ad1bfd17ee13291b71bea37c426c8dec892b1874aef40db8612036c24a912b000a32bc4528c8b0bf63e046d78c7509e62cd22fdcc8f0bf61b4447188e121f23e9c2ca80010042496c6434cc98d464e02647ce531cc6323c71f810d0cfe136c6364c8b861212543dc8c8a914b0c2424a87b9114a322e348870c914b0c240028cc91a4a04344528db31cc64d1c72048a59a4a04346458035000a0a846d78dab008e2292692c00518ea0a846484cafa25632ba664ce751ca932be8db8e24991700146458caf1b65322e150829f19911256002841d08160b1c8fa8e3a81b744ac6c384951b323c6471080051f021ee464584ed01b60a5438894b50a2e397468090b911c634943ce8e5e81b713b40028f81005e1ee406d85950a2e210c385889d0d1e33b472e4f1989ca35ea739c0051ad113962728c2c9c4b0c246d3c00504ed125689584951c4a3c640028da71c4e0a8420e830908160b2459a44958be2180c2a08309225636640028e730cfa45bc34d914122e612547c08e75005e523224ad173000a139489f84951b7145ce002841d0612102c1648daf1ca60a8428e8b3ca2831ee43db9140a2df1e8c6cc513f8cfa00bc150948e9ce7395473184e50f46398c00287b90f6e1a6c739913f22831a74337513f800a36cc0178028a2571e9c6cc4caf854632ba884c5ad237d43de07e89009d0f1134214861103ee20947439250a0830f247154e239bce41047114839859a0b240408838a1c31054203837692030a7c48050a1815656a284fc0b323451a4e3499484a13300448d24b099612308a846c54f185941d61ea92faa0bf0f04a7a50238622395a7cdc2871f35407607394609fdb10947f64d51a07e24c48128d5128153fb61e484789f4b0f5c4454f9b88d64eca7c5c7891c393e263218cdc9ea318f43e84cc588523312788c32121053c3e18b82c69d7b117475e42e79f2e3f841738f2e9df710ec84c4ef181720b1a69cc6311a713af61e892e89d2b0c6c7194e7987ce50ca48ec45b123939de21e92d49ceb00147c082a11be138ee20e8e3a890f10e42434e6d847a09f266ec0e719b939a6abd942a9cc3147c28e8f069cb340bc2b54e4f889611ea722cfb92b9a3f4271dc005059138de21982a303ed38ce21e84849c5f039c9574e2bab724104a4b4e1d87be512270ad0411e493846308842910f5383e307842b10f5349e69380d09bbb118c6ee4e078fb64eea6f0c4491e3d37763ed941a9bb317ac2d14dd788de0c12407c611101d)))) (q (q (ReplayFast.packedGroup 6 0x242c47188e105a643e43968595044e0a9414d885f092e3f2c02c9166844b034c0f28d911d6601142798109192e2eaa0f2ceb3044a3efc27582bf1fb208947df8685004201140f28fcb004e3c2c3638f2f261a3f54086912d1a46521c7f085170a3a0a5490d8fdc8d8f04043c642bf844a3efc342804503ca3f2c35284ed227e0afc4908fdd05a6354c7f04225804201140f28fcb044a3f6433c86a5109246ec90a8fe11e5e4dec26684f70d8e3f52424c02110921cb487c926d269e2c6c26688979e160b6e8fa8fdc844b008402281e51f9613e411288971e5e0b6c0de87f90fee43e43968b1b048e3f7432d91f5260a3c2a44bc1e51f964c349bd8fd5225a3f82112c309044208fc2788fd5044a09ca3c6c2db0d0a225c58d80071fba0a5463c82bf0f1a3f6215fc6a509da0afc36f478da4363f84275878c98f3145c29d8d231fa9225e42183bd09d606f2112c1e51f964c3427d86b706121a2c995811b21ea00343d3856d0986507c25841e583ca137c75941e59d6631e43588053004208947ea81e51e16009c083872f0cfe1e341698fdd093a3f82112c02118f21ac402991c9021a3f8425b86b30ff21fdc87c872d1636091c7ee82d323c107960108c7926563efc34281e51076225c58d82251a023f7414a85170e21079635880530e5a46ec12381e51fc20b4c797872b022a020407991f900aa473a63cc0531fb219e48e08eb300421b1c0138c791fa9470626e8fd898f33c2c35880531d660084936872d19461b7c79782d3022a020407880551ed231e48e08070a4db19e447086cc9fcb3f8c3d08fe4a25b04343c6c4b7225a1e32931c69f021a13cc99b86cd008623a47b483bd1a1601cc0e58f488efb072c0e28f491a163da219cc77d06720ee292dc6db29cd006e3d6801b0f6549462bb9472993b086410b85eb193949262759378a487004400681b48317049c1c781bf0315490619193eea47307ac9ff92daa46f113c3189524a4471904911521d88522234447903f104a40940e081f4a11b0f5c90e42b5800a0ad26dcc45f1b7141062129040961342345844d5b8872356a91ac045248148be1e2950ca447067ca9a51178c3e445a7c6c3e11f191e3e321878e9bc7187c9e1495387ae254a15dc1d10575321e26c8de284531a14114481f8fb2207a299c533190d38ee2058e3a9bbf1c1c6ef4da188ca3682864c31d2191487623294a6a4131104ae04417882e4daa901c3d725b9009e013938ca3fb1914ad051e98d0e4d0a1afc00506bd408e1f6955a9b7b1134811430588c61f6c18248eb91d636f495751e5a2da512a480c10b120147368e6888ea3c711b42104ef188863bc277ecefd292d470e91982df2855163e013858f044946fe1969558a37b186caef4475889a11d46e2510f87860cb41ad40ff885211343198e1108f603fc88751b9885258628d7c44f2bb14696217883ea3474aac95243bf88ca0efa889c7492225467ea178650a0ff0f4c83f51258ac2421277fc13d29bd3bf6446903f1262449273ec63f280539d673e8f071cea3bf41508efea2a33df41fe9150a2e70cb48a8516f8c663ca28b1c60f25d94506a358478a25710a49f693eaa24b48cca5c942aa23b18cc30884792bbe2234448808f207e22cc107864b01a6153408f51178c761942889c13d2bfd442631887c8a20b183ca3a50e3926221fc16c87c8905718cc8e946139056184a862c563231942f62b1915ca14b22ec30350a381de3c82842c62127a141b61fa81dca0cb187ca094dd78fb2375a81ac3df20a13df67be8cf09f4715743284f8d833e16927c1c42f2a353df649788931fd93c66320953a9deb157432b4e958aba453a745c34d1f1a07348824e8381f63ad2740c1c71d2539f673a8f83053e3e8a73ac2a705463df272fc3c327d1397611682729cab42b49574e538d6e4912726c9b91c9315544e64e419d023a0c73e8e8b020e3bd2683cd0712f938fe181948505f90326009800d019132e665c820c9b83004c0068dc09c4b186c04d95de9c43112c185957c9c2f1134187911723a5382e235918a9bff113c2258bfb1c5e2da26fdc60d0aa621ea6fbc46b01ce085a6b3c6451acd37d6306844d0e0636ca6f8c46b1a6937b618590849bd31f646924dc18c7e483c07182189b7b037c823484b887a188c9cf884b08f936e61f88e948f1f15fc0d185c68f171e3c3c5866e9097212c6858ce09b6710ac9f8847a9b5f10a404c92632bc936ae21590c48d270a1c17e907d0d260b1a6b2c4291aca33126d3c825124a41926d1c59f23fa166a6cfc3112b7535b681f90249ad3127c5ee4d41889e34de21295209a6b18fc8c59047043534ce4128925274e41b43de4d258c4650a2161c021008a52bc12442b5856a0b0c2104911a6361ccc41d89110ee9348e01184e7008a42f2688c2a30149342e0408031208d32be27593329953411464ec403040531ce21c9426916b19a41eb83310cd6198c6d0481f8f0631ca40bc02b0d9a205c471814925c506f60208ca881b706f406d46e380b213121c3d215225a4e5a197cf910b221d8a081cfd51e5e040c759412b82560e1c197881f03151466371807d020a14642ab850d116924f69d3893d114d326e31d9284993306440cd90a0991f04548b14c878dd6021428a4c7f89ce511a63ac6a5008a19e40108c75049231fc03883c525fa) (q (ReplayFast.packedGroup 6 0x13d402293751242238447388e91fc21cb487783bd242a48d47978f0b26f6342c3be8c630bbd010e7d9829f1f2e3acc01082651f52013400f81d11ed2010c0e293830d6a225a0e8c039025e33a40e8805b074e06d400c86430546164c8db85c2854700e478e87151efd0a7e026801f20a63f8c33a8d910d4a3acc010804526ea472c47188e111d243e439683bd0b2a089c123807106920d4c2288281038a4a4a026c4f51d65007e00f8fa9053e3ecc151804d1fb2007c7d4829f1f660b1475984f51e9219e426d92611f2d136e00f8fa9053e0b761328fb2858b1a94152c2651f2d0a7e14f8fcb009a3f6475984f5003e3ea47a482a51f0a31d49728e8b1f2e1a7c1c18fe105de4302152c04d1fb23acc27a801f1f523d2412f8f9725e2152a14fcf491d6601347ec84f5008e0a7c7d992570e250a7e0268fd91e923acc00f8fa9053e0a8e1358f84853f072c3f54213a36e3e5a0a1c0f10426571206dd13d1f2d007e06d8f85053e3cbc0268fd91e923acc00f82a302863f2c27a8f971d663f64162858f054a1af47f042c59d663e5c02282c51fb1050e75982a31f2e01140268fd91e92007c2708143058b3f540869348828701347ec84e102863d2400f804d29763f620a1c04d1fb20a7c79780db1f0a3d2400f82a31f2e0a947f086990ce6050c7ee42a58d4a011401d82dd12421cbc3398f0b1fba14fc1628c8e854701347ec8f4909e63f7433982a51fc21a7c1518fcb09c2011c92f42a3809a3f641528fe10d3e13cc7ee867301b63e1414f8f2f1e921b1426d858f0d9a3f5447483bd05450a962798fdd009a3f6406d8f85053e3cbc7a486bf04c23ecc0e493531f96136c152858f89ee466a279c04d1fb2036c7c284f3077a23a42c793651fa9163e958910289e701347ec80db1f0a3d241518fd51c02440c7e584cd008e493a151c4f3021a01cc0e482611f65036e14f8f2f009a3f647a4802b0cf23acc06d8fdd0d220a8c47190f9269e16547858295006a14fc64780751faa498c7f042a39d663f642c782a31f95163e0f28f971fb21b1426d858f0d8a0bec8f040db9d6607947cb8fd9005608841848b1b108643e41de88e305463f2c36284db2702036c34f8f691fc252949c344db899a466a151c4e119910a7e759829f099a0a8c7c2804d1fb23d240158041037a4e0c26d87f9077a3c2c7ee90f911d21a4429f8595052a01d42c7cfe10d3e4e0214fc2a31f0a07947cb8f4900560a7c7ee8b1b21f2238c0268fd90dd219e435186ca89b701347ec82a31f0a3d240158b1b10860ef427a81bc853f0a8c7c281e51f2e01347ec8f490056136c16f8fe10d7e0b4c33c83090d2247d478580fd00f24d3c14f858f1086145c1de84af001a0974759827d10ce0e9c7b444db83ca3e5c87b8f0b09b61ba68db8fca89b71a8c33c91f51fba522c58d42a39e920a8c00f8eb285473acc0268fd91e92072c111c223099a0a8c1c3cfcb09ee0a9632e8fd48547088c26693970fee3e9c0808699027e4c246438fdd1fc23f540a1c6e90285088e9cb87f71f4e0e1c7cb81010fca46dc7e5813f190e3f7429b8fd4809b3d241528f2f04463ea40268fcb1d66007c9928f9703ca3e14880805d1ed235741378fb2809b088c7d482a51e5e3d240268fd5265613f4785802505463e5c26d87e510823e1226dc2a31f2e4cac785807901fa145c29b8fdd1a222024421826322d63e12151d32b1e1613f435881e51f0a440c3f28fdd0a2e0a8c403406d91e62432026cf4904463ea41528f2f009a04140368eb3003e136c4828f97054a088c2a681231d663ea43fe8f4880db1334759801f120a072c7cb806d0ff21fdc87c8fa70976196c13482631f664c047c242db89b62e52111ceb3054a3cbc7a48041003e072c138826d04ce3ecc0ee8f85069a01ac7ea810309e201b442487f91f9643e427c8227128a19fc16d811c80d73e5c797804126563c2c03587f90fee43e43968223044e45ac14a865b1fba091c6ba82e69093010403687f71f4e44f41338f96854b3d24152805500b2015c7b48eb31f9623747cb42a5a2020a947e5478d84da3ea2152c2a51f0a3acc1318f971e92072c00f84df24010a967a482a51f2e099c7d4878d1faa4cac9868f0b1f96210614f802b1d66041c02382691f66073c47b478d9e920a943c68f968ffb043427881cb128a09a40ee478d9e921e341338fa91d6604340e5826903ba25323c6c54d04ce3ea4015868b01f21e3426684f91d6604947e581cb008e2d6435a8fe11fba1ba4926478d84ce3ea475980f90a9a00ac27881cb024a01cc8fa87f91fba43e458d42a583ca3ea4759878d1f9613e488a930d1faa09c47d984f105491e360f28fa91d6600ac15f8fd5022e4cac78581cb09be011403888f10fee3f748fc800f018d0afe0f28fa91d660afc26d80f9022612dc5ac8f0b0ff23f8487c82f1093a45ac7ee46c79d66008402a80591ed231a47e54497824e210215fceb309e208947ec81e51f523acc1388fb3039e008402280710ff21fdc87c8fa726363f8c15f8f4920a613e41e7d13d1f950afe1128fd903ca3ea41388fb31d66008402281cf00e21ff47e487f921f20d3468b8227052a196c82e82d3079d0a967598021008a073c03887f71f4e169c89d91011f95089675982251e1607947d48113010234247ee867901a6364401084f31ab2) (ReplayFast.packedGroup 6 0x486c15e8fe126263cba021c01f1f2e00747df80270046352a013c01d09d63efa00fc01d1f7e3acc27580431e9200747df82631f0a1a14759802304d23ecc1338fa9009a3f2c02380271e1601c43fc90b921f2340458d800700d6145c7ee8295003e486c5ac8fe080e300747df8023037a319c12f406b803a3efc1318f850d0a099c7d48eb3009a3f2c02380271e16008c58d80071fba0a5429d8710809b00747df8eb3004609a47d982631f0a01343fc90f926363f92026c0431e9200747df8eb3004609a47d982671f52098c7c281bd18ce3cbc7b4930d1a163f545488f0a808700747df8eb3004609a47d982671f52098c7c281c90922210c1de93971e5e010c7e5930d1faa007c273850280871354389401f9faa3acc08682671f51007675980431fb201ac7b4801d1f960174880401d803e010c7ec804d1f0a09bc7d98d93007201ac7b482631f2e011409781cf027a36446ca84df00e23cbc02a8d0b208e3c2c03b8089003a018c3f48c83273a1fe43fb85a70b52201439691d907060e241c281b9025a08542cb933b269a13f428b8fd50212028c052843305021002038c04d1f0a010c7ec82631f2e137c1378fb3039e1e3465181012716213a035c0431fb201347c2826f1f6601ac7e5891704c63e5a035c01f00863f640268f8504de05f40ed8fb3039e1a2c01c84f922024c949949053096200547cb8fe30b060f2c19f87d3205e05c2026c0431fb201347e584f9264a3e5c9908f69038a01ac36390ba80d7007c0218fd9009a3f2c9928f9703ca3ea427c90531fc600840388fd500d609c41a78fb280e3007c0218fd9009a3f2c9928f9703ca3ea402284f920a63f8c01084f100e21fe487c931b04e23eca026c4df008e12d4010804d1ed2318c0e284b900e101360638f97003e010c7ec84df01ea145c0108039025e09a402d8fb30032351c02680770ff21fec7f18805115e414c27e8fd5027e040c2ab413f84ce342c7d48f0b1d0a4c9a063c01f00863f6426f80f500421a2c01c8d931b2a31a43588f69027e3f5499584fd018e14ac78584b11fba165c33f916b054e23c441d82c318da06ec396838301f203ec67e8f2f05a60854076413f8042010c09f8fd881eb008400f80431fb21a2c01c9329095e3f2c27e8fd501ea3e5c09fc6b105b60afc79740f5803e010c7ec803926523f2c3408fe3009a09a47d9404d8d0600846a3834f26bd010e00f8043099a04fc7cb804d1f961a8c0e186811fc603d47c287eb11da073c0e288e11f663da47d3805b074e211c86d40f58386010c09f8f97009a3f2c35184cd01ea09849a6805b1f66160c3938f68838704fc7cb804d1f96010c26681c31faa07447c280f504c2015c02d8fb31e5e040c7b48c87221a4ce20e8c13f1f2e01347e586a300420b6c797805703a237cc7d441c38086133400f85390a6e3c2c7ee81c31f0a23c40dd81c5044a3da20e1c5350a72010c24f813f1f2e007c01c80f504c2005402d81db124e05ca09fc043099a007c352813f03861fe43fb90f91f4e088c24f826b09ee14e429b8fcb1e163f74925916b1ed20aec7c2426b8086088c24f81c30fee1cb436f82d3027e007c01c829f1f0a0dac13587d31f5240bc920921502f255fc9388f2e853f070c1de88e90d4a010c26693808447070c1de88e90086133400f8681123e3f8a0e1c0450086133400f81c31f0a008425b80710376088c27b8fcb038a3da411286811fc64b5c4764225825e00e424f85390a6a249c7bf42239faa089408141c3827e010c266826b1f5248d4785801f027e0dac29e8fdd0ce6010c266826b1f52380c7978d0b1ed235644708fa70d4a1df49258386827f010c266801f1f6604fc63a8fa91f0a088c0e18f0b05721f4c8f88fe30cea567c7b48d0b053e14e408c934d19c6033214fc4cd02064cca111c6a50086133400f87f7077a1cb4474925d253e3da47f1812f0d0247c481784bc838700742668d4a827f3ecc3648309027e3c2c13d801d008613340268fcb008e4e0c7c280f500ae016c7978f690386088a09fc29f027e013602f804c853f0c24364827a84bf3da46858f2e827f3ecc09f80f500ae097a09fc3090d9209f207ac1d11f5201347e580470d46010c266801f1b26365434c82611f6603d47f0829f1e160074083813f00de3f741de948511d24a7c7f1868123e21cfc39e8531056a1f3c17c872a853f3f2c3518043099a1b2414f8f690a0e14e4393858326990a7e00f8d0b04bf3cbc0808fcb0d46010c26686c9003e073c28380730a720ef434088e9253e3f8a07ac6a30086133400f81cf01ea23844748fa7077a492c8f980631ed20a7c79741d1809a3f2c16e81cf0fd6097c7c2404d8086133400f84f71faa01347f0869f03a23ea412f8f8500424e0447483bd194a3cbc1328fb3039e319c0318f69053f342c78541d1808613dc7ea804d0d8a1334184865d003e00e40e781c51f663da40978ce9074e00648bd825d215a51a2026c04309ee3f5436284cd003e01347d982651f5219740e28f6919d20e9c675917b270e4112026c04309ee3f54266801f039e19747d4825f05de3e14860867900420e0c9cc8fe3298a3f7447886d11e16238c47490f9077a089c633833f1ed204bc6b5404380860f04364801f20a61eba021c01f20a63f8c33a8fb300863e1499d858304d609847d48eb31f2e))) (q (ReplayFast.packedGroup 6 0x38ca2d451f89724aba281d0d1241913ce2fb80a28973038c25c42b39ab60aca26dc395233912f6957937b23f912e606f90d11b8512de4928825274e444c82c44998c7646d224bd0cf003212a42ce413faaaa04fa248c5b1194111de017860688eb130c2628663001a12ba200c4af1bc50ffe221902d015a11f405f8df0879f12b4255800d25ed0f2e2b4914e877b464c2e2878523350ece3ec80d087631bdc66643ad878e44aa1cfc33123110aee24f82bb0e9236ecb0986f719663cb21c5c56321250e263a487bf070f1bdc6dd43858c46194a1aac30f03110d4e2d8943e869718847d143498c42435a1a0c3c103b90be632193d685df10e489b42ed9712035c57d42c3872a0b0a173c44f0502109c23b42e588ca092c17f8efd082a0f0471a42dda07e24c48e142db8a5645fc88842d184860b1685a91a4857f1194a2242bd884a05149f681f0857718948d99059027a24b49ac928e854b10ac6ed92ec8147427c95b808c80ef01dc05142a3862a23e214fc63f293a086a14ec6d7045640dc8f488d105161d64337429b8a6e5362138c19728c2074c06f80e3219d09ae1ff829d0532097e89181f68487183469c4237884e46ba0b8c01902e205dc0569570844b110c1014223865a5042109c7d91ea10796a678c2e83a307440f289d9029628aa0f2c14502922a520e8ca79141e051c5d441c386aa070a0e4c7332599070e89c8226837b1a3c375866e8287013c8ed413f8c42194c2fb8a5d01764fec892412d83fa07fc20185eb043504262c5802b092d040e21291ae81eb1e046fc40dd8c46465206dc44110c5031e21284748147398478140779c8a398465f40758c66385a037c931207e18e4037820c80e3183c6d9406fa7ea3282035d4dd0085018e7988e831e19010e31390d1208500b611b8e6a804f03ac0748019293a554a00fc3b1075a108200ec12700921f8a004c04900f20372003c0071fb200747df84e9000e007401385091d66007c7e580470011007e0168fa9003a3efc75980071fb2007c34e86a50d3e0b147cb8fe11f660bbc02f81cf2182132ca338d031e5e0104369401f803a3efc0038fd90cee499c0038fd9003a3efc759802300523f8c0168fa900863cbc08b805900d601bc78580630376073c0e281cb1f663da47a4801f06de09940978f970dbe0924169838301e203cc86d800f042a16e40bb8d55231d01be0168fa91d66001c7ec82ed23ce23f47cb406b803a3efc0038db11fb1010e0038fd9003a3efc759802300523f8c33b80430b1a160c8b88eb3000e3f6400e8fbf0082350c7a49255119e3c2c0dd81cf038a00c47d982d11ed1010e0038fd9003a48947df402d803a009c003802d0a1100ce67c821a805b00cc7cb8eb3003a3efc011804311d20ef40de8f2f00ae001c7ec88e3217233dc28b8677005a3d2403580f9020e15ac7858081228e00c46f880f080d7010c471801d1f7e3acc01188e9077a06f479790f900663e5c0398caf0efa3ecc785826127363e12021c0070da23f62019c01d1f7e001c7ec867726ea3acc00e8fbf000e3f6402288e111d21cb41de9215119e48d4797877d1e15009e013806b1f96010c00e8fbf1d66008c0038fd90cee238c47490b9077a33dc28b806f1e1601c47ea92bf194a3f74797937b1fc21a7c01992631f5100ce00e8fbf000e3f6433b801f00660af44678f850062205c7a4407180de3c2c0038fd9003a3efc759802311c642e467b851700e23ea408c856880e323a41de88e10e5a01ac7e5801d1f7e3acc01180071fb206f4797937b23363f8436288a11f2d01be0038fd9003a3efc759802311c642e467b851711d20ef40358fcb23aa49547ea8f2f23361b147cb804500de03e42b4406b803a3efc7598007073e3f62021ceb3000e3f6400e8fbf00d6010c1cf8fca80d7001c9788fd88087010c7ea8fb3003a3efc7598023000e3f6433b8ca50dce3cbc7b4937b1fc21a7c3678cad11c63c2c85c93671a163d22021cfb3003a3efc7598023000e3f6401388e311d242e467b8517077a010c785806b1e5e010440e406b822a15a2021ceb3004e23a41de81cf00c5009e00e8fbf000e3f6433b91850d9e3f2c0038fd90d4a084a00fc045054900260038fd9003a34bc7df40079d66001c7d9800904de3e12004c01f1f2e001c7d981e504e23ea2003c01f1f2e00747df8023004e001c42783bd1a95001e00f8f97003a3efc011800700d6227a003c0071f0a007c7cb8045003a3efc01180431f9601c47b4805d21ea33b47ea8fe300ea196c33e824700123f7203ac01d1f7e1264016851d0a3e3d247ee83b31e1501c60218fcb000e3e1400f8f97008a00747df80230716481c46c82430d5612641698fe1093a3f7428e8fd504da4c347d48d5d1e5d010e00f8f97003a3efc0118043115601ae4008d4a809b01540a180ec8087007c06d400985a6007c7cb826d093a3b1c7d44007803e3e5c022801d1f7e008c34280270fe23d2402187f90fee42e487c8fa7000e089c98d829506820d2c0268fd500124c341e740099fc61a2414a801d1f7e340428b86051f4e1cb400f8f9703ca3ea43428d911e5e01ac03a8fdd00120a6c37e8f0b0232534487a8fcb0d6233f489d904d05ca15cc444873880d73e5c7f082e72629013600e8fbf1a02145c00f8f9703ca3ea402280230bf631fc7858fdd0062) (q (ReplayFast.packedGroup 6 0x301c22d85531a7221f446488cb1262249465086a7173e10c467887bd0f7e2f443a8874d0df222124f7c60f16a62dc46518b6c93d720c481f89251192090c6048cf11739279e2a98a3091ef344465788f715fa40bc4f38ce313e22bc4227860d1a72234c4498fed15a1279e2d389e68cbb1a9caa891631abe1be43a5865c93cf40bc4f389eb0bb62bca4f5d02f13ce27ac65f81e71a72234c44989ef14362b3c6af920315b5286e2a995c91a7223244988d2b0d4e234c44988cb124a357caa88a1b22c5244e3a5891293df234c4498de7158d27ae2278fed112222cc2ed8cb293cf32fc227863113de27ac2a98d390856232c2f28925061255448b18cf10dee1d2446a89e69a2332bc57188f791ee07ec51f85db189d34065f683c5189d23de60981fb28ce110c68080bf1e6607f401b8bbd205e110c14a88f71a130a1c18a82c69a0334046094d03885646ba680d02f03f633e4a338d011a06224445982431875340e6818de71abe2d9a681cde7140934068178d010bb628c2680d02f0c92154c519c7e11c19286e3a7874b0df2244a47bc425089e18c43078a1b1a022f8c5be8a3307861a3c37394ad0ea21d3447b4a1b9946176c64e8a1a9a03109422785531a7246bc469830f11263fb45024cfd881e4dfc8a14cf98c8611ac822821b034642b267bc553180d33a64928cc999e2303a65fc60b0c1a2bca659c24315e532be5d58b0718da2b443078443040240bc57a8ca315fd32b62a98af0994b35343254ca399e242cc69c4c9d87861d4c15248db8aee189446d4c978cde1cac6ef4c8f803249bc3ce8c74990f064c00c4c838982140263fc19302a2075a636cf3318d931e68a1842098eb510c00c4c6d82be29bca1280ad00320674a3c4c6999b6190c230821b0346346c230937f088603c48b6800f02e233620fdc4430c4e08940fd847c98cf02b404685ef04490f161e2917298b302b49044bf780b200625d5c1992ac11fd631987f510551f163b287c506012ea600a800d02ed2e5652285db18b10efe12583dd2a59096612c83be826b04d417e425f8852097a42cc3090a9a46ba154c859084a112c14082a92a992d6605f8018801720840054ac58ef237ba54ac3d725f51e4e3618792952310aca76949694f34ed485a8242945711ac1438443120a00cc29d90ad241e4f148224033831e05440194a0fa68a24da4a2c42f03ed249e333928c92431884326855d08ed247e0649146922f1bdc9324087810e54fc303490f88763c42486c40322d9197632e871e9217065c3c18e1c920b110c9e548fd8a9a151a47bc71b0e3223ce44b91fe91e3421c67848e7862e3452456c86b11592376307864b21663c8a46cc825207522161c98285850a221215bd12928c50ac615882b7084123463948df8919f0f1c71248b1889e11245fb48ab8cf61d563aa890f110d22863db911a913f1ccc48943ff8c460ffa44bc8f31109219e6f5865e8b1316249f5485f889a112c562429f88860a7a427c439282901de03b8e4488ff11fc4534849838a3daa423d3571e3a4222420d0ad29810fde46588d329da0fda0dad1c520d206d23fcc44f1b5d0e261e38e1e80db47fc036875482170e243de40ff886a116c307864b10fa23244658931124a3284af387bf0e661a9c33d86fb11ad01d6215807481fb3a1c07f80fd0216562a231c4630fb650821e8c3d10ff10ace3ed82b290771f74692481d88d657dc705429f8c464e7c23e803108ce0a7c040918a902f1f6c9e6480987da482a09ac135100f016c0da43878e920e1a1c9c45b03c640fc498839310fd1fe621c833119261fe2402c33107a638d23fec61d1046248c71b8d288ff718e422d842508f6223449887c90f8e1a9c88280710e9a1d4491647f9906224d465094cf0eca05f475e47f78fbe22c23f8c4a128c91e2e31290a109524a3a39fc6c10e7d196e3c5865a8fd7208c4648923114e4c2c32547e9a04a1f8e0be8f188f9f1a54255478d8f123af23bec75f29451cfe265871d00b2202a39ec74929f51ce63c2877b0cdd1cbe2a590448e4f10a40c3863719711c562bb86450b8d1c4e0cc8f1886ab112c1aa460588c2190c3028d1a8dfb110c05c820485f3066c06041fb83f605ac33c8d0b197a016417c46e98c8651b410f46e7a39a3fb2369c75f1cc91b3e2fa857b02ca42b482240c1815e030400c46cd893e157cb0985428d8f0804201945c8d6b071cad746ab897a170a352c42b0c1e374c8b146a38c66183c215844d0c9611ec082820e8b1b0804a258405080602cc053858c89e7370c05d86292aaa0544279468f87860a92344c15f14de509484f819d03a904b6096945f02ba05442a5467d8c86338c2bb862703ce19f4821847d0b3a07fc3ad840308161294197821b010a51b233ec6430aee05640b586791aaa51b400c84c105f119e632185770c4e079c10c9045195251b420992468ceb110c9e9412d83325174a2f812d081a100c071847d2b0a427a32ed2290ee9196ea36951c8c0b342c10d45fb9e460c2c83145a98afe068c0ab92908b2b110c0fe458f83a606440cd909e8b1b37242a5920f042d15ce2a58c9c8aaf58443df44f38406100c2a5821719520654279920e8a97038c940453fa8c214c4940453d82c20804aaa944b080a02bc6e4920f0032100c94e82168a7711ac856821680df0f84125806e8a63) (ReplayFast.packedGroup 6 0x19243c7902f09fe582c2b389ad045207f47a193571f72077c7554229a05e190478e8fb90452017493b92df21b108a67558007052a170c7e185ed143647b4112833f1146342c87c86f504521ad24d6c781000e40bc3208d2f0b8e17247b08225143646dc9ab89531f1e3ee41ca8eab038a13ac50c44ffa05e01ec3c086410886263c4d684ff03fa11f42f685c300ba451c37a83151a2e26de1768f2689ff19043c0898f205e04bc27f9111007207ec25990d90db2130428344ff8c821e044c7812f09fe01740d7865d03f605dc00790a283f70f5c0fd49ada05e442a4c7c5c718b2286a3c7c07b0f0219046fc878f13562d4c0d49277131d26ae4a185c88f1f01ec22191cf16a61e3c0fe4729a432328c394478f80f61e046fc864108de19248e789930d7a39643c787b503ce40bc8558681222200e499487af06c2197a4c9cb53131f348c2e149439bf24dec40546b585723e0228cc30f14110a2613c934d0a0904162a9810483f711a43c8844303ce3ccc95e92e9051206b40d28018820b2dfc03a8af480f740bc082807b03f626fc28c8cb71a4a17744a745198bb2274a0fdc6b500f60414817894303f6146465b8d25137217744a445198c1e295428c893babc61da68db8f8c8a3324ec28c8769085618c4910898f0c96153c4dd8cf11325263e22788c92422234a0fdc1fb020a01ec5d58a5492cf357c1e18940928718c435a807b020a40bc30789ab132226b4218854f0c96232c4928d470f7a1d248ee85dd12851ad6082807b02da1ad23b4c9a50bb2267a35ac9b90bb2272228cc9c30bb226da1cfc9670bb225b2145c7491a310a161eb839e80f7110c4c78201020a273c4c78105052a3544145860f099a26bc35a844f0c9201ec1f0896b1a961d2497694751246329c18494f5130d01ee30784cd135e1ad430784cd0a3224ec215844f0c6235644d19221071e1da43b691632aa211e4a56867b111a1b8481f839324660b8c03d8284927725b44b18c9d12c11ad63b287890a3318c469589391166192c49d8893126a2494227842b22c65544add84790d6a078c4348519110616144cb83c313491ad64b68cf112c10a2e4c781051aa60a2c93786b51a5e05f46ac428b82be20241f6860f0eca1ce4695828b126a24ec492889302be110c8b195512b761d2437b8309235a0b340568d5d8ff607626a9c105135d35465d5898f820a110c6a88627196e05b44c789b5129e266c21583c90cfa576c4b8915508fa11340b88cb9098205f40bf92131351263e6a8816d196e189c08284431aa6455423e81710982263c2e4817d135e35666a6896a931f05b43b28789131d354e33e8d50931f26bc2278d2b1276224c4a48d5f1fda263a6a8c1051292176c4e44d4d889e18c42158649299e32e441883c1124a458c3a48d4b8fc21eb262cc5c91a5e130462c82249a8f26c467889909a8719741124d259a4a348235ac44302be29bc35a4d2f8bda4be2692d3e723b9348e2f68224974b10546cd47098e122e925b6cb6d0031346e2278fec912b15b42a188950a8d345e2a98c3c9a2b1e543ce837a9a231ea41b787b086c700141b14d01889e1164af64b53815a2d4a65fc555185d32ce77281c51eed32be36a86d90cdd32966808bbe99470cf491f4c959762181a643c6630ec52e762bb94dd0e72129cb034b6da28649625acc24318792d4e05f946c95e717bc0464acf850e0c545674adb87be09ca567c443263914a6143831520de285c9ea85289487067c83a4a1787d20c54115944e8d47248c496892f207e22cc44986a293d71e240cf8e1c91ef109464a47fb833a321a35ac2050cbb02b45ac4529815a0062082c8f7205e041432e8c150d6a338c51f860f089a18cc61f8bbf0aa614a47f646b591ee041432e8c150d6a18cc81781e70c1e28fc4f588c9207e20ac7948b8b24062fb235ad02f089a18cc3fd86b493d7176c325855318891fee6278f7d177d1ad63078a37142e290c2a98ca48cbb041447b902f08861fec32e862719c6455465b847d02e2183c22d86330c92169c4f586b51aa213042b387e1137a3f5a35ac88d11923fb41218bb28b0f1a9c8b195510e66161a32ec8f7020a1fec32e902f03ce2b3c30786b51c4610ac63585db17c6480c5be46b59a722324469903f11261ad48124acf8c1e169c4f5465da05e197250dc4430bda15fc112847d017e05da32ec5a70c1e116c4f5865d0aa62ecc7be8c3a8cbb183c711845b0c66572432588c91196234c4988925112632847f68bb90cba2eca4f5c9eb14611fee08288f7205e110c3fd862719c6455465b847d02e2183c5678a1b19ee533c0be923301a6116c319887d0c961c5c46489311942288c5b7876502fe17245e7805f21012b3e31991d3143740fc4648243180d1fee0828a230bb6303a082c8f7020a183c636902f0ff627be2a98c3e8ff7110c10086330c96232c4928bbf0e9b33c4627410591ee1d348178c6d052a27bc3078e230b4e22145d98a1b020a1fea50dd23310d220c441b89251272458caa8942b0e661d4444bc6e123fe1a9c44b48858c665724442864a93df183c2d389eb8aa634e4ae488859192232c4698925112624c465091632aa256bc399867b18c2489a3a6c8f718da24142218201205e0a544f5882b2466034c4f7828718ce1d343c483e12af231fc00c474d93d648cc06a882b0c1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f8483d8769111e2094813813d0e56377c2c383ed0332202439c866f0f621adc2e440f1809e4abc0788993135a26aa078c7811bf211bc3da81e9087e066434285c924de1af4078865f23c202045d28d9d06ca456a4d6c5db1bce280a4d5cde71705264e0278769111e2094813813d0b0e0fb49654587885228f49ef8c4c82e71da4214804f050a05ccaf585871196234c4128893254a11ec1878b7e8b0f013c14281732bd61da4308858703122d6461f4587861e2dfc69c8b9282e71da4324807b255e345c2b593172a7a45346e38f0502e6026c7a18c3b028e28c21e6c30f14e90d862a98a9a809f161c4d7807b0b0e255c4ca89932be2013c1b0896b089a3e0c4a483cd139e113421295170f921f1c38b87651a9a05f46978da71062223c10788f708f60b7c4d1830905ca261a1e6c44d084a488c78c89a302fa0f0c65c404f80f6161c4ab8995009e264c2bb95f1040e51cc1e689a3123e11241e189c1237a14846a7499380f6161c4ca89572a3e27222c3c58718251e3e1878e4e8b0f013c03d85870a9a154c3c789930c2203f45668af12a3e247c57b499394f6295c54d84250c1e1a8c0858cf115411e3e5528bbd0c22154c2a687730aee1e3c62b82bb0c22113c7c18a312a2e34b48c9458780f6161c552861112ab03f457d491fa94632d4a5b4587977a013c3b486110b4e247c318844f10fa040c325830f1192232c4698931124a224c69588f70b0d247e30887730aee51cc3c78bed08921a3c1e187491c4a528c61f478f8aee51cc3898beb147a11247c14773aa3e31323b4c07b15491c8e2c59162809f013c4d7807b009e1c8c4ab89952be21dcc4b5844d1f061da447b89491276268a3b4c425111e20943b495bc8ee7013c391899500f61dcc44788f712ae26544d1951f0f1206aca8e89c88ee7255c4ca84252be22094ade899512ae20943b4c617124a27246d3930b0c4a2702391c07b009e1c8caf886330c96232481f902511a6224c46588250ed22a444ab476982fa25542149027292e04f41e081bf03ae2502391c07b009e26544ab95f1079b25aca8f89c90aee51cc4d1844911ee3e0c448894911661c4c3258631139d0e7e30880fc83f72a842ec8a92809f0814027864903f6077e2bb856d1fae1f8432087811e32170c02e92771f3a030e07989b6809f01ec3b9839f0c9201ec0fd856d1fae1f843c086410f86077c02783cd0e4616543c785ed0bfa15f42bf819d0e12151c8a380c30161013e324856d01e6013c0c9819d0162030c790439f8c9201ec0fd856d1fae1f843c08641073e1da41e6478f8b9249dcabf81d48ed31da448f93a11c591da618a86f48b2b171c2e1819d24ed077e324856d02ea3d0c0ef81d0873f19242b68fd70fc21e0432087c30c1e165407989930afa013c1cf86f4809f19242b6804f0ed217221cfc3f50c923f5c3f08781000e183c0be819f033a1e3c7c7825d04ce0e7a4c9c649000e15b42e385c302fa067c8db878f1f1d263ea8e87858f0a2e724b3c6312ba91dce2aa8a93174e547c61343bd8332190c1de41fb840a19242b6864303f61dcc7eb41fb840a19242b6807b03f61f847eb42059c9230b20fdd4671b8e08140ba81fa9297154c3fa493f9196234c4498a9091471294282478f8f1e56ac41780d716d11e3e1fa8fb1071a2b4c55f8ad706aa29423b9c5770fc21aae3c086aa89c313843b984d31b191dce7e284ed1d5113867db8fbb09c23a9a390c1eb24d109263c087e0809f3d842d380070b9243047c7804f0d5e0e543b9891b10a20922342c781135502c65b680b1003116560ba8649137a15bc0fdcf4303f60742170c2e112b2252c0a28996840b15545d78c332352300c8a88a2e83f719240efc5dd149101ee221807b03f6077c3138cb702c2081405687fb1e310d86319896a84a31ed414391e28453110c00c865d02ba08120efc1fb00f6077c0cf8f8d04a208a20efc1fb18da07ec03d87811b8e19043da844303ce077c937822903261974817890522861fec63380f308da0f34390836705e21c2c83e41dfa05e07ec03d8dc703be0d821cfc6630ec61eba1b0c9bd0c1e0e7c319864b1196234c49288931a8e56bc5f583c3133107ee03d868503f6077c03d86410f02263c52a41fb83be01ec1b085950c9240bc2b58a550f1e05a40fd90d909821b6628085070db212ca3c7c12f222242aa2cac5670bda0d8422181fd03be01ec3c0817d0c82170c02e865d034a26bc49f8595085618cc2268cb90782501a2cac93f085618cc22690251972268c81f888d12cd0d9e331878e86c301ec3c08df9034611bc32087b503ce19242ca88a31326396485586bd222213e432f836706c21eba451c1df14a916565a985948f1f199c332833d1f251ad602a90d883bf01ec22181df0c4e32dc78c868502c21fec05682048d0b3c643c086410aee170c02e862702da32dc221856702b205c22b3c44308f913fe3199588844b15ac68b8fd683bf01ec3c084430c92077c112819d09fd089603d878103be17241148059001a1ad48db8d2f0c920a542b3902f000e089437a960b095a0ae47b08f8f1d563ee47c086af0d0a0b0a2b3d02f0acd1ad603d878108861924937822909ff064c32e81fd032619746e3864102ba1fec8a1902f18ce03cc1e6856b05e238b2114c7810c8234bc2e3857f1a85077e03d87810886) (ReplayFast.packedGroup 6 0x19a6a33840f0c1a16a465286310c96234c4498fed1abe2e5a1b3c01f19ca17c422180b903fa519c20781e908de473c95788eb01ea068c01b803906ce1ca43758669022e1c2c03b417382e61c8c6338867154e2994185851290cf38845a1472382e6183400f886714061c8c5c58a730c62176c634864a90cf219c552844b0c1a3e0c2ed8c690c9618c45df828517da0f1c8de8919011e0ec2634cf830852232c46989251126554423c847b1abe1bdc1e083092b4a2ee49288b96975710fc46c48678896183451f8bab0c621bdc6d5417382e6219c633cb0f19aa29ca433cb431c422a920b9cb89003e05cc51e8aa5089618342148f8318b2223c4128925204e4fac09e85dd039a072c5de80f50f0211bc3da864303d2313461695510aee1d7c37b85c30b421af427b88671d9531662258479078e2fac1428bbc94db357c5364c3388960c2c72b4bab93b628fc0f084290c6257248d7864b05b2232446588d310fe209444990272b7a11e40478343199a28425ced3eb1899287621494e4822b19e408a8fd68eab1ccc3aa4173816a02a40b945a98c8628742d480e301be32f42818403016651b410d4a1d881e519c5ce8a1d078628425cec5fb143a284451c89f70ea60cb422180b9283a425a58ac4271bd9045632185770b52355407181150a0517ee21585fa8cf3190c0f385770c4e19f401786070b52037c0718bb119ce010a2d4c6270c8619e40598ca8881f190c2d4840f0166029c2a58af3a8da0862207c6430b5205a42b9946d0a96103a309c43303c20cb43094169888205a40fe45138c1e340a026c0c315e626bc63b804d0a252bce68b80c3162a2bca5b6cb2b061a2dca579caf316dd2c5632480c316292d66307864a962b0ca42b58b1495e7301ca1c8b2a8a27341c038440fa08a103c5798ca88523144c1484b53968a242461f4b159f3e2b7e632831116212b5e0838ea495a710c458a4a638f3a17223c8c79d0b8d1c560d587910e29295646588d9924a4f6c46c4a518e8631e250dd0c12b5923063f28cc105910b0e35782c28187030c4e6434f869e3d3219dc3ef04f502c61439531050e23041268def067602c250cc7b519e5274e34394f0937f17ac8e349bba2aa1972404d2530b8918062a98bb28673469c06483388b3308bc13b453793c212362ed8aaa844b2bf406b8b8a8187030c00f880904490ce695681ae859b1edc3848e3a836f07743408504831b4c842e1405780ae09ea061c0c3031a007a076c1b71d1a073475240c38186007c32480ed19b603cc19086dd07e209f4117827b1ae25464182843b0e560b3426090c12b3a1e240cf8a63206a0ce40ec83370ec61664058856b21550b3628285070ad614e46ef85370e720b342e4926f0326450a076c0c30c02007c21d832107e203b436e827b00ae4ee424646018186007c3248600936f198c963460188760c849dc86dd07e209ec86086dd06421414283856b0a7239fa0b8c60102e105ee0bd883081db12149dc846101d926ae2ed8c3293033ec40e78eaa8187007c1f887ef01851d1e0c981d88afb4d6c3a187ae8187030c00f89810afa336c079457d86420fc4182843b13561e843cd86db0dae325c2be8747081a12124d5c32107e210ec13d8057090a4ee423080ed0919260600f83210c9215b437a46eba75a0b2a2b7c6eb0e1508e611590b720dd030e00f8649018608e2246d0c122be172211cc56f0642543c37a91651c59089624683f1003d030e8178d170186183c00f933510120f9c21d8c6d277212142308239044925563cd850490130c8400f42259406089456146ab8bda34bc9df85c28b4b15dc50d40c3a05e007c6dc80c2835b095c0d685a482e317fca978420818705c43248d170ad6030a124c0190cba0232112c6330c96232481f82248473345c57d860f0fe908967948b6483bf43043cd86b92ade17220b8c01f0876190c2308cdb04364dfc5a981a319b205c401b81df050e3c3a0efcc69003d041627a84e91da501ee21b807a81fb15545fe407b82f624d200fc01f1825013e19883d719250136224844b1301007e00f89cc805b15dc2e1805d2369007e03d804d005a007c082860f009e2a9421480fd15ea20fc4128b07119634e2027c649009e007c83d875f0aee190478c87811f3a170c68b856b1bde01740ef8d810472128c90192c921b2168200fc04f0ebe15dc21f864911b6528c91588c7136e00bc0ad82490fc2190478c85c300ba450c00c90d903da007c6a2410580f601343078955020a0f347078a58809b013c0168649009a1aac3f089b704491aae23586430aee1ed495791c5215a1aac25292ea809b01ec027802d0c9201343f089b7101226aa4dbc04f0ebe1924a5189ad840a548a4d5c60f06c20f346818ab0809b0a1432181e90ebe15dc21f87b50e263c643c092af08de37e42e186bd009a45b48f08ba51b391da6227844915bd00b63b4861101fa00b457d4723889e112c5c540f1861e2e2a016c0f10ed2013c0168c4d0bb617643918c57147a30b4add83ed0612264e36e8d708e47223c41289250e46409a404c42918ae2d644658dcd187900b60278285087e07a423582871c524abc7ce825101d603a41788def270e00b481b85878d0e09da1b2c44908962d920b9d46d239d03c6027828501e257ac3b4842902e611ec1878b8882e7013c07881730c92)) (q (ReplayFast.packedGroup 6 0x20461ef831d0fd7092ca8047e995f60b746098aa50cf310a433c87e9292e208c0e38d6c8cf3409c21487e9039a525a16ec00b1b720b72309c8c9207e3ca45f542dd80162a9418f8afb086e3354182845f0c660b745a7830d21ce4ebc20a8b2707b6222a186c4370c1a1faa16ec30529e6315a088c17d2bf9002e61e811106e22e2400582dd060a315a16ec30d05020a54388800b147a335421a8f230e062a94491892b10b6176c7ef8c4d0cf2585416e9418861b04442a9830d018625e2186cb8900160c1462b81110a9a002c51e8b43064a184c230864326fe086c0d1830c8c270c9457d861319762a94ac0801e8c270c1439584590c6220c4988820f041a2fac0e381c512e50c369ff812482230c34088809d813a179e30685e68223044443c80c300160c14309430d822221e40618b0e822321e40058111061a50e418280c3169d0c36088830513a90446061860d0c62192c465892513ae1fd44c286431686183432588cd10220c3404e811093af3c8c4be49bb813a29324d5c5db171d21e6005832710f2260e00f8a3c90f321e4005898315f61184321821b28ce15dc50d83f12a01261e3188afc930b3c8c55c498397121834319864b119240fc005845709fe0834182872b147a3ca40e381c517d60c9c4b9c3db1d8a0b7c76749138bba30b2475c3272771236651f88d58bba30ba45ac5db15ed1d867918b428de71bcc28a423b8ec205bc11d489f9e4627e2444c32707c522163248a490bba26aa43ccc2d0bba28f2404c8090b85044608880d328450b7616e8afa8de71bcc21048678aa62532112c225139d09268a182488e4f114c39346cd8c4a1b3215ec3c905790a761f5829c8fd3184490e4769879245423a7cb6d01f22b7a39ac44313750dc668b89cc86c70dc41b14729887e2e921dfc465077d0bbe22e82ee8e4711343b4470b81863142231c43908c50a8e14382a28dff119483f46f988ca22d2197c695065d19f621b8da68b5310a48a043c5889a32e21d8c43710f10a2e71d8dfc805313a4014418b8896113c4c64095889237fa005c00b161230f451e8c13012a002c57d860d171210ac0c58c57194e31ac9768beb0e921e2481a418b88561134319818b154a007c78c816d02fa2ef41e48cb8831732ec2ed88310fd2313204ac095187904564f789ce81b3112c2278b80812b002c2a98c13012a030c4c386eb12f102560058c13012a103ca33867d01b22fac5de83c51899036630685a9140502563068a3d154a2e24214844b19763e0c4478c58809b0f1c50e401f8bb63132005c04d0b4e045406c83b10c1e002c04a801f0c66113432588c91196234c81f892511263ca47f6818b2b92259c35386f905162d5237cc60f12ce572435386330c96232481f8f29119624942d3816d0df22df4aa892ed0dc21d3c48946f98c1e259cae486a70c66192c464903f1e52232c49285a70517554497686f90dfe227a0c5c44d0c1e18cc32588d311263fb4464903f1e52232c4928b8116d62d7419888dd25da56bc58987490782346200fc60f15822b2422786310c96237446588d315662494449801f017255447f686f7199a2af204aca0b110a2792005c60f00160254319844d0c96232446588d3207e20944928893041a3fb43858a7114d629b446e92ed07ae0cc41458a5a812b183c5608ac9149e113c31888dd0a263e0c3258ab306122af446588d311261ca2005ca0b13ca11343198a0113ae18344b3864b2b16232446588d3207e2094449820d204e56f466281270092062c012809500150ec65b780d98c1e304c22580d9009a0ec4318864b1192234c4498c330e460b7428947238c62192c46988931fda232c49287228e5310fc66283c111b11c8e5688ab92aa24bb400f822b07d60c8c8fb43b19826036408a804d08962c1c319864b1192232c469903f104a2494449820d18661c2c5588b431fda2f2400f80b907625542385c429204e06fca4b40d9809a288c30785a701b227b208acc130e4618cc22681150c1e192c46488cb11a640fc4928893041a05f450489831fda383c21595510f7a0c2437b87490e162d8c4a98b548e173fb446e870b12a62d6a385c70b11aa2c2a08ac7231826169c39487350c1e1134319864b1196234c492889318663fb4707842b2aa21ef418486f70e92045459e47358c1e0362394cc130e461ca4319860d0c96234c449844d119240fc4c1820d02fa1e04ac581e317d611a4707842b2b5e0b5c44483c106560ee2394c60d0b4e036622686330c96232481f820d11a6224c46589252b1603640f18e0f08561ef4ad782d711121cd41a2812a8e47013457d46eb88961baa334c63315c5184e4b989850cd226322f3c8dd1e461c0c2f393b086cf0c2c4fc41738502184a08ac8d51765013661e8c1302e60d9c0268115161e2e2c334c63111b90456306811510ce192c3188b53139d045622581150cd101361b38c1302e601345018b0f12123c8c4c3892f081e224ca3383650e1501361b38c1302e61c8c39485db11d61c5402648eb939224245a048679196234c49288931e46379c4bc472988de190c20791cf255e4dfc0d180df213e140c2ed8b4117720f242fd4723889627dc375c30b0e0601c21b3cc1302e6183400f9581081e519c1b395eb0cd21bac38588911166192c31895b48e173fb46af8b508dd728144fd8c9d13f9) (q (ReplayFast.packedGroup 6 0x4f3c3d987ad066a5382036c42b0c5e11eca3a807100da223204bc30f04821dc41f68283087e1c2c14a844b0376183c78f947500e2025c2a6855506c21d2437b85cd152e36ec555406d926201b2141c15f284a02fc056920f03a5025e6f3888f104a183c225830f0c5e10ac2e6947500e219ec78f8553112222340f091b9192656f41958097012221fc141870511de23d42868819110615d40a7406d8cf650fc3e4876700d91dc64e68bbd04820fb4ae7842b0f1e223c4128b4328c62a923aac22b143514663af949a84830904215860f0eaa28544a68a09050a14646f3844b18a23c7c447854d10ce15544928a35145e17340858a408eab09043aa877116b51d563aa877113311d56225830f1bce4414038888d126221742ea875518a21c2c14283470c862c745e480d3057e1c5c8c14771850a1be21c8c44b1aa9090651e8beb177a11cc2ea8c510e160ca43a78d590f8643743c08b891abe11241e38d4f0c1e0a9433d85d5111e10ac1f58de51fd63fcc12083910e66214c14187709ab311cc2ea870b0e9e0ca41e386490fc20fac7fa4d5598660c2c446910500e2354e498875491af18c4224842b0c1e353ca7282a5295a19ec44686e1126234ac399876d11ad1d5633d86310f9234ac2ed871b0e321d525becdf701ce51545a9818f2142159436e81b70f5d222e19d825d01c6065494a486d8c823e743c094e916f90cee1f7833b04e61b6cab347bba3ae222a29fc19703a605440ae853e86b30cb4216888f0f7621b41ac4d5183ba47c43d94d4d8c3a06b448c95072bbd125e31284968f772234447887f124a1eea6a5d1e10cc6426a234c4690f060f846a3c1912a15350e24f8f2d0a1e1514a5a86cc9a73157c8554d3388ca222a09dc405027534b6008800d03713496a6e903494b7045c95741059a4a041452d4d2589c613bc2788ed49a473abc0e58f469a2f3cd40e28e8c9a2b00e42574d0380ba06c2679d21921a61d8a673c00f23bd33361918710877f10ac1e483be998b04bc8994cc1a486463a65ec19120b532ee19292d494df517c537854a9973483c2f685eb0436086420680e30a9642a409d4cb581c251a2652c33702aa4f82651d4931989327628487d304f92bce3218af2970342845c04c978a9a047263cd46500ba140230dc3e10c3531de2bb8da298db157c6dd4c698e3a1eba633c55f093e519262cc195031e2e968508b52970315142a384a90a2200625bed4a30b2915ce1e38b62877b0ef4a2f427187ba09c2124c0b90a9615cc0ca824896db110c48280b903fa2d4c0a8845296d705740ff4b63889e413a30dc19f03b5097e30d825e845f1b6c117827c8b1f512c0b0858e853b0fb4191829c96bb37dc073818f032a4ffc5a94b558632092c8fd82a307ba2d521dfc61927e50afe2349538853b0a746b8423587c21e0cabc831d2512092c8fd8273077e0afc070823500312d5607280e11cba00625a9c31d02352d460a9816300312c560be93609627020407b451ba616146c9fb4b0f8c7e473c237881f1bae358a56fc30902492b26067811c86cf0d9c51344938c7e124a560c46504960f7c3c3952c957b187c2cf4abba7fe0b2a559c4371a6508e6115906f047232d48704a4d880e0a3471e44c3949a130a54acccb1046113c82f8cc294e31dbc72f491588960f0c196891516290b9e18583c3065a0b9a536d27b281529166e28a4494d70f0c3934a5ba01213ac7704a4fa336048a526c6e30d7a46dc180493d8a121adc280447f8136034c23f4127824e24f2524c3c12b5d28ce0f3844304a128763ec944c84271e041094a1b8c8a11bc8e7937f2605275e22087b508de19144eb91cf26fe4abc70992431cd6565c89782f501a234546fc41c38d06070a0b4d1cf0a624abc0d0909f02d2152a505c60f2aa1280606594d10361197e3c18df91a8a1afc19881e908d21ed432f49fd8a96046a4fdc75f0f651d3e3a78c7693af110c05c89d693ef11bc09a880a900f11bc0f487b5050e471418c80e720d2202c40382fc93df19142379135255d27967918a64846b08d46f749d7a39e4abc9218bff03f926161888b4e92f323dc5f64887884e109458f4815902a221a4b9cacf004e0a8a4a8c649146524ae49888358a4a2faa3e2c31d04961f1494446f98baa3142337c5d5076b0bbc62843938c5e314a135c44f035a10ac910839304d634a20d6c88d0ffa395a0d2c78908ca079c22083d70df20cc483d8a95035a226433781a5211a20d4a59801906f20a341b14389884e0e22177c00b187902764e394571679002e0058371013906ae0d58f8a85bb0bbc17983b4813b002c495809d0016030c5a1400b85ba190c66e800a85bb0b7451e46138aa6237216ec2dd0186192430989510aa615ac3888fd112bb1c0c55c461385ba030c4a886130c1a18cc2a9864b11a6224c5a18dbd1825184e182861292a30b741b882dd1257030c324856b1255184e16e861312a2154c4b749518c260b740618951157602744b8495185ba030c30686310c96232c49289848c270b741b88c570c66183432588c9207e24c400594cf194205f43b28e1d0c2524ae38888cd9a0e3f4243cc24b04f1216e23291368fd3254404f895c85bb0b7457d416b82d60564229c0e101ca006216ec7e905ba18cc42d8beb1e52114c81f888d18263fb400f816d1779216e00585dd185a) (ReplayFast.packedGroup 6 0x30c83092e10c121e36388864906e215ac3fa88cc8efb0a745048a1b17120bbca0b82ef130628f422b86330bba28c41068f290efa05f43c68bd894631774418860f003e15dc3128ab30ef1286e5c4809705de19240798a1b13061df4102856d14623c9c06b95f094631fd44e64a159a16076a504c09715f52026860880893272984385417b886e05ea344c3d72a250a766288b89012e304c14e82ef15f61a24504860f07da112c50a8309154a28c44c98b08946310fc3198a550c95282604b8b89053a304c3448afb05de0fb4504412b825621fa504c2ef0896282450ac6b915491a2657d82ef0d12285235cc429237211ec09e888d207e0d9e69881d8853b025c5c48c1315f628c483d8a1506ce28fc46d8a3b1e4a0c241f6829d27fa35c435c8708947f2a9433c8a3c86cf0d9c46d8a3b18662d0a51dcaa50a330ec462643678896260c28c813d154a46e433c83669463025c5c48c1315f628543448a1b82da260a50ac6330896030c63282ed1c2a083a176c2ed139928261858b42940f56dc3d74a05924624b481f9029041a2c549d34a03817a0b2a4ffcae506162ae24efc4271c2d074e0be813d0782074a4eec331204504460ee813d0222076a4edcdbb04090ac683085f102be079c1f2843908ba0cc473b82b125a5049e1078049024e07d20c2cb5103b90026319903f18c2409410795df1aca061400449d7839a071cafe4009804a00224d5c74f28e125d60c3882e922f19f446548f5963a3c8c5da44b989720472468c1e9120a110c0198f7b26fe4d0467e8a5103fa10846fc921927111d163a2833c812f025c5de48898e7e4ad46fc42338466568a330c8a71a52023c48b4097812e118c330462b92b632144e844178c56105a430c5cd181d1986330809719b631441f69057102b17346264097812e304a369c6d318051fe644f8a308cc3198404b8c130ff228f22a4c5490bea45b23fcc4390cde2a9430286f88ef31df4549475585de181631492970c0a080a149c603052519863308097182611844444675a8ce3042330c6610cde28fc51a8a791299198651e85db0baa17746288c4d0cbf247c616465b8aaa5162207c4a9094e196a124ca7f0b9a29f211cc67519ca24140a885ef049104a60948814828f038c06f8dc9219e1e2c2a54097812e2ef206dc825124a1de204bc147012e036c20782390cde2822207c66105dd036e0a3809701b6198411c4241972614945b4423998a20e442e68b82829f10fc19a40db812e051c0a780db14e5053e0a38097029e08e4120855f140617542ee8b76847308e42ea85db171909061208a070576174c4ff42418baa177415d8b76847328142e68a06829f051ca33814f204e04f450185191355053e412888f140601345b24147812e053c0a392af01be11bc322937f02d32d44a074147828e05a4177865f087e0fac3aa4169828e05a48178aa482d302f41f58238828f051c17781690cde09044ed416982d2275a0a3c0db028e103c142842b1e4a223c4488925116614dc30788ef0c96153408588610ff2277a207c147081e2a92142c30b14cd051e0a388ef11a20a12477c62f18a123463af84290c22112c23988d106ce36cc8dc847b0bca1bdc09e888f0a9a575c41295bf2231234643088838abe0aea430c5d50f87177461a42858c22112c239828506ce51d48dc858b14810a162ea8b94828f19143da81e9050a1e0407a87c3189a28f42258147225646e41e3830b164d1f0e883877d005a49dc430473783424a82152caa30b9a2a82120c1ef0f85053e0a78097054a1cdc1208aa707da220c11c424188e619243f08240910702a405a920f03b508e6191823884831cdc21f8aa50cc21c1419a8c5117d6090462648598852184412f8db30a421792152c2a518ad206e3af88198af6056c91542a5829e025c1528aa50cea02e4799860f02ae152c08d842b10b20472152c2a518a2175451e42a588961844a338beb147a357c1e3888d1a9e354c15247f98c1e17342e989dd021627621c8c3ed20ad053e04b8391029e1cde83094250166029c65c414f829e2d0a330ca6f02c61e1a0a7c3910856315c619888d12620a04185844b22121c6438d8aa5111a24c4695888f104a06ec0f08611237256f443f802502521cdca3a8db3076219ec0a7881b0cc11e1e0cc81d48723025c1c8840f0882338c431866f1472173451d43918f0e2994553839113b51e1e3e18b430f0e28f23e1c6110856112c239866f06ce11ec44788252c1256f23c3c3910baa112c18591b9028e04f46298519189d1de671b8a0a8ee30ca43a78faa8b0318c45a24575a39e063c9578dc70c8a1ed40f486290a7a359c141c0890c0e1604335866d0ef2234213ac6110ff1090603d852480db113c30785130b9a154c0364097812e09045ab898b0aea1c141f6828301861c2c3b890dd14ea2da42248787061209d42e986dd16f11e1e215860f0c5e06242f2947500e22dfc2e985cd0a9a1d2437b8b791b762e3a3b8c43f08e6192453a8b930fc22da419a852500f62e3a382c43f07da07a423383311baa48c491f87868aeb262c588860f12122dfc9708a751b5e113c2248b9312ea2da204bc7710e16025c4ca844b061e183c78f947500e215342aa85530e921bdc2e68baf176a36ec5e040978ee21c2c120809704564b24286c5cd13a10cd61f6875f2046)))) (q (q (ReplayFast.packedGroup 6 0x54c55c435fa36237ba199c9bb06d22ad216ec18707890b1e02a94b0830b18cc4c3415382da1924235815328ba38bc80e8df7032a0fb418e81b5099607745a88cb525722df20a9c153030a4aba147c75907c506160b683ed02c703a4075818482a705b42358e7907da07a432481dd03b6054c0b1920f215a0a3482285f9051e0afe3f094fb0efd0a3e1b991a084c74114146916084b709f413c8377057d08ee1368263097908ce36e81db18d242720b7cc0d0a4a2f320b6ca3d013b175419f8483013a19bc143870b063202f483740a99b3e235c630888c813b0274054866f076a28d44f889f9113e33542e6892313c2290481f8cb11b8a2faa054ca3d0df202a40b6801e8153027419f8483015205bc30789f113f227845138435089a06b481f902502fa08cc5258953143e29140be87811e32001c52083b1071e525a119c44d035a09ac12d8a1e82df02a40b7823304761754557423b8cf2175460e4233813a08ec0b7c0a9067e120c14782c7151e08cc0b742c78cf2176c60c875f29461774601428f813a2bea12dc46506623e92054ca3d01521be211dc5d5160502a623180a90bb631743af94a311a902a604e823b04b6176c1e880a916922c9c312867d106245ba12dc5dd0ef214da054c09d047641ec1e880a90ebe1894a51867d106245bc2ee8bdc815318cc2ed860f08b60f9c21c809d067e120c5f8817f22de4e548cc8831207e22144eb87170eca209464987fd07ca46c4a2b862b066602a40d7423b8bb62bfc3af94a30bba2bba119c7890dfd06a65569363150d05be3198679089a2fac1c48a6682b70a3407085110156023209ac55f1e5902a618f80e510520c0412d92d0813b0cfc241809d02b606a418a82ef08d607a421f82871c5204d407388071f360bf434986bf016a02a40b790e5051505be143846b05fa1d7c68c824d1cd504d617781e9240610fc143875f08d604d407480eb04660d7c163816f196e0dfa0b7d14d02de490c01a821b0bea3762119c0eb01d208cc65b95b0846710fc14395c721f608ca09ac3eb05de07a4901875f026906a619f848302b607a4901809d0ebe11ac0d4823b051e206c856428f91121d7c2358649255e411451085f529421dfa11dc33f0906056c444809d018611ac3af81e9240606a41f58233887e0a1c23581e9026a03a407590ad2b2a4a8400292f2826b11ac10b81351a31087ea8090c30a0d06a631284a902de42fc2d192431de5056e4a3833f09060a3c18e83eb02b5069e318839282b70cfc241809d051e06a4073875f08d6192411d81a702b6202c4fb8e13043e034445c925b1bdd087e235875f01ce08ec10f881b0031087e67a8e5b046637bc3e5914882b711ac3af80e70476069c0d483810fc2056c20a8333026a0bf410f824d0bee0064850808c82b711ac3af80e70476069c0d482dd02b60df41bd840705fa0c0c13187aa85bb039c1b18cf505b90d8e23581e911320dec1bc8363051a1e4c00c41a781ce0cc439b81a705bb1acc00c423b8c4a12a40b7823b05ba23142d185791c7d06a638681a887030f9c639428f851e0bbc33788670c1e314431787f8851f02743af833f0906192414783eb07022062147c28f067e0c6c24147aba5721eaa147c28f07d6231a40cc9930fc2206472a48c7867e120c04e8649118e264c3f0881b1ca9264e3bf86dd13f5231e3af88c6918b12a40b7949929951e4e72d81b50e490f8e3ae89931bde034204ec09d128d0a3e19f848308d60f8a0dac24f0dae09ea04ec3eb036a0cfc241828f1f120272147c77f051e027604e8c50851f1b74235864319f20a3c10d477f8c9226b2374c5d5148106a6073846b28fe06a40d186e90d6742843be44bd86020bf435992d085bb105420394d4857f1e4c3d8409d8baa0272147c4a10a0a17043d841b5867e120c32481b506620f5c0d388c5051e1f8432292af1a8a0bec15f428f87ae0cc423581e9087222648468d6129aa0de47bf800505ba085a0dac3eb067e120c51892af1c5e19240da879b0dba1b6c6938007097a15b410282fb1bde3ec47c78fc320f630c467741b594620cfc24191cf255e03a40da82f101ea490c823823181da28f20dac33f090619148e78a190f6a38bc10e81b5255e118c13e827b04620bec67c8df90f1a1dfc50d828e836b11ac0f480c30369264e3ae87590f2a264a518c33f0906192473c87e094430c5c3f04a1b8c9242742b6820513ea3e7c83c8a2094330fac6da4a09886618440fa49e786e2383246dd0c311b60c024a3c66f14791fe632588cb124a1fe2433c86713ce251a4fbc415066227da09ac4150269103e2bb81e90c4a2864287840e932737bc6fc48db85fa424484786bd25a12226073846b03d20c64143843f1f3602f471486928f1b0174444477d851a4962386c5772999120e2418a3c8ddb1bb438644838baa002a1f2cf6b1eb6120c7ac429d88960c2c619835323dd02ce36e827c813b1734520400b98a22e245048457053a027428b800b0166264c55283e511b502ce22b86330a2e002c1f2877d01660444552477d8a2e18343c6409d853a1df45048b89013a0f940598457154a236e31981108167057ca1280a70166357204ec77d14122e2450d88db0c1e030c4e0863323a61fd44188361104a027246dc097171228243be8a1b11b62a9462684570c660bb40bd820e9437) (q (ReplayFast.packedGroup 6 0x2d920b9c3e10a7d040e66e8df701ce17ac2fb8195031e427c0518b6b003101fe5a1810300fe062c0b9809703560a5c237864505b2026460783f30fb6086c8228f0d1a16077216cc18b15550a5e4bd8959136210b40f0914b134a0cb417541ab82e601fc024829703564aba14bc1730316040c6288b410a1a2a84308902b170505ce03f817307110a163ed9562831709ac03f92af0092062c0d5c19919b611bc3c080f50d0a11148c982f519e640d40b8418b80fe09ac0b9ccdb255e0124222846f12163e743c082f502e2464a0a5c049163901fe626817300fe547c0a5804919b62e7a0a5c0490b9a2eea03fc17303c2182c08184290356025c30b814b1046209c412893110de223c47b85cd18a206640c58631089e359469591b922120f043b286a7232615c42f486e5050a119c1dc832b10fe01fc16c871f11f623fc3f688b7052e1dd4399835c850b10a44d182750f1e2c2a0c5c0970c2e2094447814b0852062c3c78b8a831711cc0c595b3237106ae0b98103050a17340d58c50850b0a14a8f844f0c1601241b98daf16310a160248285104a223c4bc8049177d0a1630b899b18de2c7a0b9c173050a2a2a0b9c129056e025c21284730206255c52f817308f617344468aa314e629947c6885d068e0a0417442b78896113c53b417388e6255c52f8a732aba2a12094ccff04d5040e0818e0702e604a40818c0f1c5e025c8a58b8303c22fc448a8b4882e72a84094c1031c5e025ca8f81031b8e17345514103853a05cc0818129056e0b9c6078097189e0e041e18be6870306643088d65027a0752173c097181e07841c08c5b17de2d1c1738b8c8703313c5f381a78a4a40c447b412982e62a82081c173009233fc6fb80e7203a069c0be8195031e0e043088103063e2ee4091811b0a9a023c32590b51289040e0d3804902062ee41d88bef18822d1c60b88b102510ec6607861100920ec422783b50c96153408e808f26e20d04aef43b59192232c49888250a4a56f4592809f17c50ec65a58bf3188a1124094c3c31985040e30881a72142047408d854d0612192c46488d31262224c0948429235e040c5e14129983604a45e8410391ee040c5f9438194fa2ab45438aa9065a1dbc8ac83a1078608fc546831f067505ce0b9809706ff547c55241738c1633fc07381a7154a05cc2e6831f0702048c30b854d07f505ce5528df7031e065467f901d01ce2e940b985cd06fe185c412888f11ee2fa21c9c04914f50e3e498852517cd0e1e1e18b628703336c1bfc049177505ce2e68c15070219d4024837f180e2cac6808bcf02e62dba1c0ccff18210dfe04b8cff17410dde6a4888e85d7452c4d292af01a61f6c9e680d10612540c38b82eb13110dce024899486c70f84a2442b7850a313214ec19720b50a1666d826b8b9a31420d4c28514e9054e6fb80e718b104a62928c10824f283c2924049824e0cfc024800b012e05b41c8817a824f05b4135860f067e01245c4845702da002c3178153025217340938aab28f605f4106903f111a30cc5474127867e012400585cd0ba62e2422b816d0c5e10dc093947b02fa0834418903f124a22344648c330c9615341b18c02824f06ec0938c18825305b4a168153067e01245c48457001618bc15b81a90706174c2e68129086a2a2c185887b053a1bac6d994750a9a2ab454c8387153d04a619f8049001617342e98b890502115c317816d037610dc66a837320b21efc3a487010df6049c21b833f00922e2422b81e3001618bc0b68377181e51ec0be820d233257f4418876b0ece04a44294377983630347328c04824f30cc8398126856f054c19f8049001606a42e68439067e05b4198902300922e2400588eb13a20adc55541a9867e012400585cd02da0fb45c4839108ae18bc0b681110351054e19f8049001605b41c88152856f0adc8c04373924624b481f902906e5049e307844d0c6606b40938d6c86e70834093d03f024d0d8e21a8f230216302a1afc3711b4a0812024c16d0722012214cc00525a501260b6804904d70fb4ae7417b8b9a2bfa0a9c5cd169104ae9b18bea80f72bfc2e68b02801318441cf844d00110126024836300922994024807b168205b40bd839281ab10dc4128925263e07d203dc04901aa05b44be9039165501260a9804914ae01240a98aff02a60354024812b02da19242ec896b20721f84577816d07da40e40a9898700f62b8c583940b0dba53ba095caf702da0fb42e685d915f20d7c574404982da04ac02480d50c1e192421a895720721f8454781fb15622aac2e68aaf06ee2fac910873d2bcd04ae1b9804981aa183c1c7838102da0fb40248c0f089a06b462e826b06fe2fc2024c33f02da0fb42e68633076205ec21981e30376304c22681ad204a395c23c820f0092281421990591a521d2c14c812a871f03540b6903913990e061c0816d071e11340d6903f072740940be83ed03b50e3e0b683ed181e17342ec8bfd06be30421c0c16d20720c1428689ca81ab03545a14373854a05b41f6835f03f503565528373070203541828389902a314206ac3730c1e18cca2c94571046399c8bc867b0df624c481f85530c66078c62b8c4d194248cca15874b0b0a1a9c06a88ad0bd10e061cf8c1286ff0cc4699437b8e4611ea1bbc78914850d7e83d878106be3e721b9c15315f50da6456888086c7) (ReplayFast.packedGroup 6 0x21c1024233a4ca432a0cbc2330106065c024844501ce473c23787b503d20ebc8a242338106065c39f8049088a039c041846f0c8a1ed403f8649239e18940f48195031e0ebc10b8899084217f414690cf241e12a42d08797296a55a42a0419781ce020c628807f009219241388df9088a11bc3da81e91a960ca43a7921904ea065c40582332a7a4c5c19e917d07c20eeca9b82530a1e34920cbc19729c509d62108293258a54da138c0831bf201fca74812d2bf108ce4a1856d1fee3fec2da8f6e842f18943038511092d020e041823300fe020c6288643033246d43638271042e0a04159855319ee0d8413a8b388567183c3b2878912ce211422a8bce850309c403f808301ce3144307804915a6190c0cc91b50eca085c318945d088e1f1c49a89251a0e1efa119ccdb18a1085e07382710106314403f81150d8e08cc2c0821714d108ce07382710106314403f81150d8e08cc55380990bce30fa138c07f0106314431281e90c8606642bb85c5236a263c3dc850f0b6d098e19683c322b1096e0b086271e7e16743ad95828467039c4e742178c2201244bf8b3f163e0856162864a81fb0aec07e408380fe020c0b9c16120d9020e04180e706e219242b5862f009205cc30783f30e222a943258fb11fa2232ca768c8a82e7020c073837112a1020e03f853d02e6020c1ec819703b5020e0418bea82e7020c0b98bea83f31b049224173832e039c03f864907c251dc0b989aa828f3a2439d90ca810f127c3128da50d9e166a041c38300fe01240a383f328ee085c04394510106127c0d5c6dd04f243042824083810e039c0a38461042e43a404b864900fe0fcca3b8aa50c220e0c31280490ada081412d8083252a075c8be95c281070fcca3b94510ada3e04017875b085e11842d381e9031e483c7b6935b0356023c04181f9279a0d343ca90010b5a3ffa0d5c62503d206ac2a182150b21020e217808f010607e4210834d0902400a043caa5042e025c073814708c201fc1f98611010e086c0eb85f5027a581c24f820504b657ba043c217012e039c0a3846121d2192403f83f328ee2a94312920f010e420c2058263093e166c2fa916d046654da135c71d12a9098e21786110c4a07a402486490ada0814ab28f8104b6098c10a8081112a0d3c7e9408780fe039c0a383f328ee483c230821721d2025c5528625010e127c11985490b35021e21784610c220e0c31281e900921924017856d040a5594b02848104b6098c10a808684c741142fa922b2c0e04f425381f9011e06aa12dc6110c5e0fea10bc64900fe051c1f9947708c20e0c2d3804902e6063c90790ad0efa411404785f5042e1d5ca28831b279a1e8412d421780fe2a94308862f01ce48acb03813d093e081418d82632105051e07386490fc21dc403f846b028e085c07580e9219e054a0a3c04900fe09ac2228383028e0fd4a3b426b81ce192415f426388460fec0fc41abaa6e1bb492c41738a7605540eb415387ea075a0a3c46b03d2063c90790ad26b6098a096c16509521682073c0e7255e037c237864526fe01fc1fa92c081cf039c14e8bea82531534091410399aa2f92073c07f02063144073809718ae149449a892508aa0cb43b08097086201fc2c68129124a04b40f0885316fe0a0459c412d93ca2a72073c0e7028e0e0c03f81030c9204b460a41478c5e04a403f858d028e025c0d383c3065a1124215860f02a6078447b8d4d2bbe24644488b3f0a42564a0a9ca69153e17ec53b414780fe11cc30781290b1a01243248cdd01ce17d42f587110fc22ac45598fdf111e23dc6454103a8be038c06f90cf0f0d039e081832d0a4a24dc43a876f08aa01fc317846b1bee039c0be819507360e841e0823f25820a3418e82fc8207149449a88250252012404b8103163229ec6658bb4825b37dc0ca80e708d60c7c1f9908311b6048c08d840716fa4ae4a1d412980fe04a4628812d0abe051a094c12900fe09c45f5412980fe13cc024815304e2025c2188c57154a183c2928935124a41643df87490dee31b4094817307e60c9c86f833a82e70fcc3d786d7064e222a0a3d45d28be10340a3412d8aee0ef2094c07f0252025c0968beb182605cc2e98b3482e7109418583870ba630ba096c07f02522d9403f812909e604b43088a74827710941c3412d80fe04a404b84f316de57ac1e185d314e6577c0d3808f0d9a2dea094ccdd1bee056c2fa8195031e125a03fc07f0252371c0b9812d0276452c628862f05660dc40d588dd169106ae4e18b3b17c630241888de082e706ac03f8129229604ec0818097239e063c957854b02ba11bc322937f213e33640b98c0f17d60f0c2fd8b48835701fc094812d027630ea0b9c07f02062e0c09dc1291b8e09aa096c4f3006615d2094cc4d025a06ac0b981290b9a314403f945f28ba100c71c85ed28ce336c68080970c62464c3b288f10f8d00ceaaa8033031e2104907403388d614ec10d8151006617d409d41ab825a05cc0d5826b19b633fc60689b5165e50e45ba41ab825a012444385cd18a2517467f9467088e025c0d595d3052f0ddc23d41ab88e62634ad9955d135105ce096807f0c5209aca2f945d19fe54f4201820301820fd4a21412d80fe04b40d58b41189601fc0d581730206025c279842d189e0a5c1c78922852f183c2ab41ab80fe04b4135418ba21e))) (q (ReplayFast.packedGroup 6 0x1c41bb834716661d4c347893b16410d1e30686330a9e192c464903f01b64092195c049032e2c6216cc19b0012065c0388049162e183c16c828516761d4c347861b16450b66038819700120ddc59885d91675066e2158009033e18cc0cb819b05b22d320cdc16103ba07541e0819a85b310ac0cf8633032e052c0fd807105b20f840ed817d204a20c42e689252c22282a16cc5cd16490a160b08d210736483425280a70ff5067e1428197832e0e4c19582d8832f0e4c16c834700fe065c3568c3311ee0e840cf878906c624244af43a19212258a1c9c2d90726113479187031246353c81f83c1204a05f40ed439b82c207521c9d561009201fc1a382d900122b340c9819f033a427c79186eb125e224c47b90c9157d0dde0b0857704b6483216cc009068e0b648ee87490726012403f807115e211345da860f28ea1a3c188837713d626821c9c34700120d7c16cc0710c1e0d1c16c8c43071f1d4c34783878c362faa1afc1611a42483401a80a70ff60752195c63300e201246fa88dd061215344de86dd06550d1e1a38253089a00241c4816106bd0d1e628825300120e240b08071070e271c1888346870f094c31980090712109c0388049069a2f940fd8bb48703274470b8b8e86ef0c444bb436780fe2be403f817a86c317344b6435f9e461c0c4918d4f207e0f041b343538b9a310a1a6c3e10b1d0bae372871f10d6240a13ac3dd10f101c66098071168502a64478925163233c45a0407184a6113413a800900920bac6de8311111a223c81f89250152383c88280710a9a15543a486f7069a05841af434da04a05f4314881518a219043c085c7055e15fc2a380c124de2e9c6788c268153094c22682eb06220024024834d18a244143a491dd069e0c4422680710e02109c6de888d220a18cc4988e171a5644240548733244d0d3e6278753177d0d36129844d05d636f4446903f204a223c492842706220d343078f1f0a9a0d4c0858cbe869b094c1758dbd0b9a223481f902506220d4c6274347889a383c882874906bd0cae1fa8c9c85d709d44e642e988da1e0c82a42818a72167213ac00914ba09d4307807f0cd202ec0248c0f15c62e7c6788923125a40fc459864b0a9a047406980db041509d60048863084602ec13a8633089a183c14080d3041e13fc81f854d111a2b7c23d4281823a15342f28309023509d603f800914ba183c6e181512aaa02ec174828100922bdc566875304ea51d2174c45316a50b9622d845716e900260048c1284e304bc0bc41a98c1a252a06dc17d2ac100260d4800901a601241298633089a083c418903f111a09c4226842901b611ea138ca91163108d60c88ca481b7184406d41a98012034c02481a904e218cc226820f207e2234540842508f6299c188895a835309c4319800901a611341078837127240fc44680491502109447b847b03520b9411a8bea85cb113423d81a906122a14558942b0e2e0b9210ac553042900266098009154a094c1cf89cc85bf562c43d82df2b910b660248bb2852f153c5d3419b82fa0f12004c009182503a61f0819b03b100265a180e900122a9414b82d90c4a2e246198c5105cf19f444742d98ba60b164418c2c852f2e247108c3c820707b410b400984a603a414b8aa516860b14073800905b2040c9118c5085b310a4226863307860f14661817d1e32311a004c0e705a600245f582d905ce133449d42d9889a311c16c8c5e801311341e1800919863122162c0490ba60b1453582e91022040a174ccd518450b9e17482e6857f10a415f42e990222faa173c44d184630e45ee82d9aafa0c2454a42c5976a2ebc6658823207e20446e28b98852f2a9412980e9058a0b6414b8c5085b3039c44182d885bb1e0c04342d994d6174c308815b0c662f7449f878308d20f8432580872af215340b2878a858b220c16280e705a6315c0048c5112762faa162c0e70ba60b1424f8d38858b0b4c226863318720024a8b87c517b90afe1e285b119450ace24f855f296e140426090ce852f15dc436428580fe2ada074c0e9050a303a149d03f12621244a67428581d22a2c024951f173d002647b8009111907ee1e182dc81d303a43b980e683a710a430888c91196234c81f8825112640940fa81d3292d03a653280e915420e4c212844d03f606a414b41fb86ee109422688f7292e395c0fd8beb07820c243f5427588962b0a074c07f04ea03a2140c9ff158d09d603f82712a3e2bda138c07f14ad094e03f8afa832f01fc074c0491599039e0248bbc810f0f84abc84651a8e006203fc08300fe039c04386490ad60dc43ed8fd680ff020c237864501ce01fc07491e501ce021c1b8808701ce033407480830c9215ac38883290e9e3fe47898d07255e034c55290f3101e2cf2074c08300fe03a40b095f9289600d40cb40e9810e039c1b886490ad603a412941978b4203ae0cb94e91bf103a6075807f01d2433c043808301ce07749d294f90e22033471688cc84a74abc04140878106021c03f80e70c9207a43da864508de4dfc8e7818f042e15e42fe83f30fb60a1492d848f22da54da043c07f01ce020c322846f04a61c4c0434253a89600cc8b64197a9d23412043c08301ce01fc0cb80870a9a081424f85091a4e1e5c3f38dba810f065c03f80e70106021c6fc854d08de08146a590e91c11021e6fc846f29d2) (q (ReplayFast.packedGroup 6 0x1c601e80a700e2055418c8073017a038c2a6812102b615dc08f80e5092e433c3a3415580e2051c214803d014e192403986250e56377c3c281550fc2074c1e082e7292d074e3d887ad0eae537465786b70b7630b20aac1470c66184448b864a80e700f4038812d099a169c2c181bb01f219242ef88bf117a200447487e100e61b4436e8ee8825b2c240714071807a19240538155017a04b418c815b0fc2038c2a681d300e2047a0e9c0a70632038c2a684c316aa589461c8c3526c62f72096c0a70646029c0aa80bd007a038c2a681d3093e319c096811e83a700f432482070c8e055405380bd25b6038c2a68121089a18cc0a3802f023e034c1078831104a409c09e81d92b22050490f80172aea085c17485790e1106f614b8bb2824311340a384290c6618441e095870242577a0aac03d089a051c319815506121ae41e083e118a20afc3938bec82ab00f4071854d089a051c58481ab07821b7410f40e38c66051c30881d30c95037e24f86cd026a151449e8757037900f601e8323014d02562d588590a360254aef40b5887e408a04ac42903c202540fe8823124653ac813409586860d148d9403d814e00f45ae8afa807b0cf457d80a703d2055495791cf1b8e11bc8a5833f01be038c0c7920f27fe049404a80b5007a303ca8f8146816b473c907878d0c9215941a090cf2582129445187a50b4102560a380a702aa10bc4778095067602d219ecafb067a304a1a0c86118210cf614e8147014e055421795eb067602d43188c568677051c46588d3104a224c8138479027a0d02094c12918590cae6808b7508a22f5205ac1470c22029c325854d0246049406f808f016a483cacd95de85f708e432542d7868607f215ac08f0a9a049211cc42f11965454469420b8f0216543e841fd88b2438a0a3c0a70c92051c1928aa5282e02e45b681250aca0c9405c811b282e082c1f992e703b626dc02a825d2a01051e0538aa5047202e45308b6d088607f486a813d056a2b940f18c1916e62e8c2e68146856b2a9405380b919ca182486a8b6d14c20ad45de844d1712313413f87530a9a2b7ca3a42b5954a029c672860921aa298411c8ad102f62bfc1c78b0284ff183c226863303c61094ac5887b0c960b5c46588d310a6249444992ed068a525a119c54d0215051e22b8c1d070e33c4494886f124610c43a9832d06ba21fc110827f06463bc2096c0590a01040e3da86410aee3c640c9819d0206125a01ec165095204b401e8233028e0ad2093c76f024d08ee346823a81ab187406a42e98c4a2e02111c6150445028e00980a285cb0f7c17442db87e60772159c43d0ea90aa63338ac0854b11341724253887a1812105c43b1975002614a8008813b06ec04e41f5867e120a005c33f001504e609c874483bf06ec33740b185f602c20e1c53505b506ae214911c83370c2c15441978bd61aaa051c017014504fe2b0813e805700ac0e1415596ba025a0a5c55307f64ed2057c54d0c96232c4128925015d029e0048b4280e3127c15985011ca61422004c2530336184405380710c6600240cb8cd500fe516432588cb138e20944928625093e02be3308ab28013094c0cd80a700e218cc00480af00fe5162057c009139901fe2a682bb06e10026129819b00120fcc053807103ba076c0a5815508b601fc66a8c4880ff157c24f8d430a0201748504071985a094c038807f014e18cc66a865b138e02bc094c5d318a102be31286110cfa232c726864a80e300240538cdf152e183c00483ef00fe094c31980a719be256c2aa80710c962ac446589252bce1d243ed801a80ff00241298633014e01fc0248327015e108cab0906d02fa04f40cd861103ea208c412903f1196082c32580d30251066e053800919be2a920cbce070011039e8248018815f066c9dd832707de23ac19d956120da016c0b28155037209740ef86631cd9029e5a18c4d04a618cc00480e7032e029c1f981ab0c2617346288c7f015e30f20d5c0091bba0fcc1b98cf1124624c44ea8ca10eca17344e58c7f015e1b746dc906d0c361ebc34091f1035502beaaa90b1015e31d2073c37f01cd0a1619e8e46822328540ee40a7989a044400483f303ba05740a8843d284e01242e68c5118ea186c05390af0bda17ac40483270675065e2ec8c2c829718cc0ee81db027a05f4afd8a08822304440cb8633029600241828aa118ba116c124d56120da05f409e95fc8223052c088800900920fcc12485d92a3e2a4a0cbc07f15ee01fc08885d9032e052c004804907e609260ee819f032605e401b83270165052e1b38111085a002403f8049054a183c0a541918ba6309a0a5c63307e6052c0ee81db027a05f40c88179006207d44118825207e232c105864b01a6325a088c00900fe012456682490c660fcc1828a7b02222f22124c04900fe0024566824907e6381c1428bc085b30a4c49142858c6617345e3811188b604420cfc3f303b5066e1f99426832f2294529414b87e60774abf81db01ff04bc0dc40098012304a038c6330fea03fa004c197033e002421580711672052c226863303362324469903f1126409410788f7292e11ec0be80d3164e0f0418494fd0e9d066e306864b0aa625f2004c009032e01240cd82d906560d1c142861b06c62c9405488f686c718343a9868f17d50d1e19582d90c1a066c004819f032e) (ReplayFast.packedGroup 6 0xb7c65389a7137a458c1f08749250502c600189d480d7077c4a6400380d603ac024816d01ea000a00ec37116b1000e03580eb02da01240aa801d01860a1c21f87b508da4714324822b142e14a418a906f1f2a04a4964914729a61bdc29982fd0f9a000c058841720cd04a60aa80eb02da00740358049050e10fc2368a17062a41bca69914702f602c417e40f587da0a3c09440eb81d62ef2035c0eb025a00940fa8097159a04b401281f5007a03ac07a81470cf22a042ea8bc500d6176c5e04147804a2842096c0eb012e04b404e8acd025a02740a3412d81d6025c57d80eb171203d4096814703ea1c2c31980f5085608ac96485cd0701051e07a80eb171201d44ca412d8c66012405389f313be250207ac0eb02aa03d401281f5173d03d6075815501ea02745d140f5825a03d42d380eb02aa289c5d185d30da60d02096c0eb012e081a07ac0eb02aa002c38580a7141903ae07a80eb03be096c30885d528de20b4497820f079219e47c18d1d07fa0c241ab82210bb634a437b82a1028e056c5018ab9169a04b45a4414784b603ac2ed820f0c223e0c22585d5028e0d940de8b84828f083c12d80eb0c223e0c2258679158504b607583c903be15dc0c840f581d6077c0dd812d067e055410783c9028e11bc8e792af034618442ea814528de3e0c68e8c510e16209c1fe85db01ea519c22282f510de0d6c0d581710e9209c20d1c12d02aa03ac0dd8147255e473c23781e903be0cfc3da81d918a21c2c07a94670346111417a817108424d6c24682718c4a368a0ecc5d501d505260a48aaa828f083c07581470c2219e42ea8d1d0e160ad44b7414781d6083c09681470e162964319827f04e1051e8208a5881d728f40aa801d014e1c2c31781470c92083c212825b0c220764485829702961dcc075807f0c96232c11c8825124a1124af789450f7e2f9409e808f057d0a5e053870b0b9a184431789d1134e112414b41d984b618440538155003a1094385862f025a1924157877300fe192c46583f7104a249418795ef128a07643de87bf027a023c3a482bf8dee5512157c0a70e161734308862f13a2262c225829785f601fe03f820484b704b45524217995a25aa0a3c079042e1c2c0a34217841e2bec096825b0c5e183c10b812d12ad096e1cf8aa4842f24fc325820500fe14320bdc64913cd05ae3078a8f1366052c605412d825a00f410b85db02d6147c626416b841e085c096803d017605ec0358297055e05ac12d87c2855f183c01e80bb084a217c7f6888f0bba24943de87490d9a30a214bc5d5042d05ee10b85db041e05ec57b82170bb6083c096803d0c5202ec62587810792183c2128633089a525c1e286e7112205f437b88b3055e23f4325417ba08205ea0b5c46d0c52110c37e8319050e05ac17e80b12801085e03c812d825a191410781e70f6a085c0ef83c90bb631342ea8296842f04b410b8a3c852f31442bb91070a22064209cd0d5014d04b60968139052e2bea15ac31115710a5e053820f0c6628f413fc425079241041e287e318a104e6096820f084a0cfc0618443205e32dc62881df0c5e0dc4307864b1196234c49288930f7a1d2413f896f13e21e3c0818ac7015a3cfc51982dd027109fe1b8860f0c96234c44988f704fe562c0698beb05462e22096c3890186083c13888b5025909c613886a319e23132138c0a713a21da44a6406b8f0219040f387b50aee441c2e1850f0a2200b403590d10d7a1f5c6e7425b8abe350a10fc40724b1085e2378645067e1ed40538a2b11a1083e0aa8c12840f055430789b315ca2dcc67b87f483fb40bc05341f38b9a26c20ecca75254a2dfa0d5c9d106222d2209ac1350a2206aa0e9c2ef0186029a0dec715170506aea5b849f190643420c8c1e90c821ed4883840f2c26432c09e87490d49061654e895b14ea06a452c415582aa0c1437c4155a78e051e0538a3c825b029c4f64129a35a57e2090d5991651047e3178631148d040e313957681c734b413840df80b2046a06ac25b289502f62ea8078814b056c43180bb19ea140a03cc025147901ce05d84b880e340fc49887bb041e0b8ca15403d928e0096053801d064a10ec1f98485088e420c40b81470c22061401282db03b604f40be820d106240fc41288c903e60ad43254025814e0074192843b21062bea00ecc13004a00f40388517089a051c21486330c22002407c801d0012051c01e802500e2145c05380730a9a02f42268633024201e40d5811f01a6083c41894ed01aa2eac5e04079807a00240a3802500e2145c05380730a9a02f408180df025101ce319861103a501c605380710632038c2a68b0902421b74667950100e6093428384cb0f023e74a7487ae80e3051c0388309089a18cc42c8c3c80e3051c071807102aa01e40de800b0b9a064203cd51f184e153c61d407181c615340908b090dba540428390c324464302012c071007a11340a384290c66184400480f9025a145c0ec801d861246e423d888d111e40fc4129025041e56f403c8025003a02920ecc12d03b2153405380bd089a051c319811f01a6083c41880d51899076628b81470c66184400481d3ab16384432588c9119640fc41290252b7a409c03c80250e62007600e8802825b11340a38429025a0c2428c847a825b04b40aac0e30a9a029c0908073845e02cc855822d0965))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c21d94f32116420c4658cad0c95007604e80a5012a002c31780030c921f84058844f04720072058c2d10c22002c31780030c9233dc32588c9119624c4a76816f07c24b3a04ac09d014a029c0048095062e10eca79908312dd025604e80a5001618bc0538009016248dcaa480948163007c0b540a5814a027400585d3000602c461780b58c4a1844005862f015d02c600585cd023d02be24f80af0575029604e8611001618bc00180b10296312204ec01f1549025e00f81df016902560d389a28123007c5514083804a01d600f89e080e71fbc004407181d6007e00f8071013a2ef200fc00900e2077c00f80a5003e01cc03880f51a362244459888f124a18c41e4844f03be183c6a792ed0c961bdc3a4854d13b5007e00f807080e7304c6dc800880e328f40388073010607f403a8009014e28ac00580910c1e113c65688450ede2faa048c09700ea113c00480a71456183c143844301222b2c2a980948123079c048409780ea002c00480a71456183c0d38beb089e002407c8217012b552443e409182be0f54969800510b501d600480a7145601d45724083800601cc00480a714562bf2039c1fd00e2183c005807326c62fac03980092a56029a039c073001602540418091012e37140c38831105e209449285cd0ba6154c062409780062fea04ac0730012029c143844303ce000c23288a1012a2f240af906907aa0a6204ac00908ca192400184730fc2029c143842518921a8c3df85531bf60f8497686f72b160c243a482c901a608ec3d94091800618044ba8b9a810718bc001842503f62fea039c0a70012000c04180731829020e00580a700123bec0018c0d17aa154c4ba40759df6029a039c3171ced01c603c894903ce0024053800b14563bec03880730106113c03a8961205e480c30789630ede085c422407580e6002c9b1809100ea2faa048c00b00e64d8c00481e7014e3bec0388091240617344d240918b9a265a041c99112ca480c9b1899c80e700240538efb00e2002c51581e70006266c4b8902f2406183c4d48187022a20ba038c009014e28ac0058071016201cc03a81a717d501d60538443020602b40b08627046a03a4114407380160d8400581a7014e00242e6952b134901c60588009014e28ac00581f301222592027c3c30445002e05380250e1500265c480f5009e03e400486310016025c03880730bb63134307864b00fe2a92039c8cb104a51bc5524071801601c400481df04a61be2038c00b012e03d400485db189a17740ef85d518a2304c2128d1b185a223ca5189250c1e45da027c00903be013c4e68071017a2a9462885dd0cbd01c600f8008809f013c00481df282e2732027c00901ea002c04b804f154a11643088f831825013e00481df01ea002c4e6902f18262d0c30785db061608dc626854d00e5002651e80a70012243c00540098106025451e80f501f2002c04b8009014e1c2c0388425061e013c4478891124a22cc12185d30b9a183c03a851315422a6c1198a9280e303e4053870b15160b442e68c07181e1894038854d01f90256041812d147a002c04b80f508b218c405380250e1657c404a85cd1392255c11c85d30c96153415d89b8812b0094af880a70e16109422c863112ae0784094864b2a2e1f1c04a89c0825b288c01289ae8253078421284591192232c4698825112657bc23d82d708f1020e0418a3d001604a46288cdf1029020e07a80830016025c09681fd14461094187804f111e24946788a390c1e1ef43df85130e921bdc2a685551b7628a2096c083147a03e40e98c5101ea002c04b8139025a234c449804f068104b61218352810701e400580830b9a272409c89488253336c15940838e16000c0418948823f000c62740b5816a000c01e81d313c628dc4a7811f042902d600186110c1a2a7a005cafb1712002c01281f5007a04a403c85d5025a02d45dd891f0bba2e9a05ac00b01ea04a403c8633025a19e421b845703c600f4a378145104657f481f893102fe1774919942b11062f6417180b517f904b601289828253002c03c85db189a2a942ea803d18a2244c05d855f026901d61878de7287e01b444787670ed616ac91b88810e32249441288a720b201d469440b587b604a2048d3630886040c0b0899d046a03a432e4075812219ec456400b80162bea038c4370c1e1164318864b10fa2114465871b0e321d9c4128925156607dc82c857101221d441b4404f884a1e3a005c071009205b421f8b89001602d441581a91062209449285cd0ba603149b1812d009e408c6db83311ad1013e0b681a9105617344188825124a174c0629363009210fc5f88075009e30641588aaa825b012421f8be513ba310a062c16d0092000c6248c5d1872059c062849f281a198455840b580e2002c0b68049000627549b189a70662173405a89d080e301c45c4412988ba1eea038c60f139a20ac418892500e21fd42a68129177a0814218810a8253260c05388150e1503d60018c5681d7000c553407180e22e240e981df000620ac0d480d7106220dc49289390c1e31446248bb5146a21a4a15843100121d9c3b587190f7a1efc3a888f280e3262c4e3806b03a6272c22b80eb07e618cc058936303c626644d384310b9a11744e88cdf030a01c418640eb83a6272c035860f0c66000c32489b30fc210ac058899503f6) (ReplayFast.packedGroup 6 0xcc4d1832d078655644b5403d801237a400d800b003e00cc8178079004b305439189d517da26141e180c70049007e1fa80090036169c00f803d079601d4027807900da04f403f807b80f62faa036c06d211101fe03f83c30276088c0d5407f934a173c4cf407b94e20ad409d4079999224ac491407582c2512c036d4d100d9013e004801b1bd2013c60f406da112075c06581b8809f002c0ee815d00d6013a01ec0090016006c2d38173007901ae31f881c809f109457e863703f62faa01ed06d0dba05740a881db007a06e48568e0a807b016c02e8288803f00245b081db00b601540be90d50c46110c23e813d00160a1c00d8de9062a0bf416384470e2e007c01e86350f9224dc43a88c317d500f65f5804f18b9007e00490d51bd2305431a87c919d224d200ec3152a01006e0b9801d001200f477a9555205e343c31683e1001611949d48de90b4e47ec1259049003e0064262939f051a101421183b70eca01ac184806d04ea1b6c3cb84b1003601d42279033281501d624d8c388037006c6028e3515c101b61368d5080d701d417f403d801200741f0800b279201ac1f0824b26a21b746a8401d82e6002400585a7003a555481783e10c46079c8fd9049003e00649cf8511080a01ea00ec009007a211c00e83e1001611949d48de90c46169c125904916c213143888a4d00f20c2403f806d1c7203bc178840505220edc1548da10f2a1e6c34d406d8c6a0c1c38b806d084a113c81987c880db01b42188ae31cd2185430c8c0880ff0f84824824b0ad2119413681dd03b613840ae91f1047a1ebc84783af060e38d48a3807715cd01e63118a4d0496119447c82ff2ad601d6847823d04e500f600483e1001601ac01e939f080a01d201ec0090c46002c1f0806b149a4ea42d394d1228e00f2036d61119e2248c498942b15c901ae5b0902d120a02b400a80e6803b0024005806b003a4354100840500ea15a406a85f5231901ae1f080090c46002c2d381e700d601b4844939f02ba054420293d9003201e4288807b88ca092c1db879b0e8209e4490956480f30024036939f080a01ac1f0800b08ca37a42d3824b190201d41db8f6d108e1e6c13c947d09c2273c1108309166e0aac612407587c21194125935119020edc3e9826a80db0f84005806d003f47ec00f406d801201ac9d48de90c46002c52694d1228e23e4184843115fa307c226847b111e24943a6403d87c2119412586dd060e4ad4144400b801251045de800b00124ea4425803d00f237a4036874f00ea05845b88b9102762d9a03cc03d0012002c42593a90ea637a46788923125224c44378075027a062c039cb5f0a4a2dd201ec0090016212c9d485a7007a01cc03c807b0e9e01d40b08c4f02762f9a03dc07900e6002c004884b27521d3caae8bea80f3002c004884b00f201d40b08c1880f300240058073109618fc59585cf00f20d245fe4079980e50e44e640758c4618fc844890d08f901ce005800900db2d840ca9560809340bc2b4403da39e063c23792af0f6a188c31f81e722da386ca258282801700f4005847300da012486a958d06522b1c0b09089011e43544b78de71ade3cf4447819b157101b601e8ac3001601b401e8de700e3223c4928cf115fd01b601e896e8093000c582403d8092002c2398431007a37a486a874f089a11ec446903f052608946e8401d82c242241f0801c809310c400589cd007a0124226863703f601b423d888f124a33c45c1406d88e61d3c5f5806ba0962d82024c6371c2d00f60018b870016273431b84311c2d00964098b00803f4124060401d846a0be40eb400b80162b0c0058009003a20ec66f8b8b17060b64678401d96de002e57d89cd0012078c06b8457182610f48c387df1d7e0c845f5832d041220c4aa68b4280133154001c01d009205b4004803d0e0a002c14a843f067e03d4035800300da0c2404e908b126a20d2001c06b01ea00740b6800b009210fc004801f000614943b78935287e0c248454003803a05b400580490b9a1924001800911ce1f8401280c3007a1c1421f833517e1007e3248003003a01240b6800911ce1f8401280c3001610fc00f83350b9a2562035c01d009205b401280c30012239c00186490fc2053c1a0403d803a01240b6800911ce192401280c3087e000c3f0803d066a01ea01ec01d02da01ac01e812b001501ae004801d00920a1c0b688e7087e000c32487e11b2e366442d403d80e20074024816d0012239c32480250016030c21f80030fc2307c2e6803d066a2c0201ec01d02da0094001839f13a900765de806b003a00f403985dd058a1dcc035407380f20072035c01d00e617742ed85d5003e01d40388a930862183c01e801f0012157c24f810b124624bc4498d1b0122528c0358a8b0eb61d5c22f831f1f124b448738a5680e7020c00e406b897e57ca00ec01d00e601ac04e809518a2184431887730c4a19f4465807f0c950256a8f85d30baa18c43748a2f0c4a18440574075803e2a82035c073003a01d403582d103be28d2035c01d00d501d60ef807480e70074001809700e2547c0398c51023e247c46c407380061754525401d814e00741f98072803b0274052801d0c22002c2e6862f012a113c11c864b00fe313204ac00b0ba6025405a8c02812b2184005401d814a0274308800b0c5e029c0048095003a)) (q (ReplayFast.packedGroup 6 0x38b44e6409783d2469ca48408384d2020c8db89f4812b12bc6df84ac810746dc00481270106190c04a81550b85025604181270c86025411f817d07821d9404b839d10e62094329861f07d607bc0e893a6812f0e9c02d802504ba020c4388095030a0f045ef899f012e18845eb809b014a0fc45e54097824e190c3294083812a0e9c02d8185024e08fc0be83c101061d942df809701522b540388bde81530f041ce887310ee209441b81e513d2194c30f8c8515d502561d3805b030a049c11f817d0782025404187650b7e025c0548a53153227640578a828153188c3ce8650812f02c404b80a9016a02be31c8e311e510256004914f152500960c2812704d20e9c02d823f29861b1436189f50106190c2e185ed0c86194c012408382fa0f040d781370b8618b431d80b1012e02a405a80c31e5220cc43a8397065a02541f38083015d049e8618127030b424c004412784d2141c0c283a7047e05f41e08c3517ba049c61c418584d227d20c1c42925da34a43a486f71aae346409e93c10e5104a62d4912b295a04a448c87330dc21db445541658ac605920bdc1c1078905de8e78055255d022e045842082e728f40b8c17501d905960b28111024505160a28400824343cc0908099151105166f180392bfd04ae5de814502550006357800082df49d432a416d82da3dc40e28ec882db071c0e78e9682d7302404d8a8c82cf1b7424f850482cb158c09241639ee6071476540779d761d2409e837d1d6e162c03b415f911e20945ce41558bda4bba0a8d3f9224901ee03d81c7039e3a4a0a7cd170396070474941358c7204d20a5d0bb2642005400681db03aa0fb40bc41498bde49e20a3c62129b6500a09cc4b7111d04d6214844d078a08341e088311dfe0772096d441147904ae0a48bbc8253113c536411f82c6382a08ac43d0fed042e2bb857f02ed040e31f90c481fb1f7c6ad40fb9d5e3c1c07d8f2a81eb198ca4f40eb86362e22074cb4f0e063122073c95d15e9038e5338703153903560c0818315b9034642580088007139c0014001871a1ccc48887750002246c428870e818b212c00f40038006226a061c00317f1030600185e0817b000c2ad40b98006156205ac00317b502c60018aec815f000c60040a9800628b204bc003186d02560018bac810718e422683c702fe31ac79483f9295501de1a881cd1425015e02b831504960f7ca804057862a015c04b9529015e020c05489d3095e0254202824b08ca54243cd800300ee38b40928657138902be02b9529062a025420280af136e0b9487240af80ae54a418a809705464dec16587e513ea01dc61040a9aa52015c18a822d0596092c91d868707be09ea04bc057062a54a412580a9045a025c16540a9aa5215a45aa8a3d00ae0c5404a8443080a0a1c18a906f07be32048c780ec813b3bdc79e8f391e8624047a24057813a25cc1ef80b9003628f418a82a3228e015402b8e1d0f36586c0e38f6a813b0c54125809d05822b6a053c8491d6902962278494813b0c54a9482a304960a1c232809d01ca48e49ff833704a21084847923b1c75027606494ff229a20e411680978b0e48ea04ac2872a8241f200fc62320c2007a048c63b0691021e092811d063a0502041c687247501fe3ec807f08da4df203fcac50fa901f67cc8ad71e0101ee7528f5b03b601e60e28a3c80df188c6bc406d8012013c3ec94130c3e17cc40f87b500da21c423791cf11be0344702818f0e861bc4210806f088901d631a844f03c218740d68cd5207e24c4a679233194250ac3b585b30bd201f4175404f809e3142038d369299d01be4388dc1053a41b4191956107ea01bc0c781791cba5204a8c406da0da038cab0404f80da013c62b406f9b8241b41919561025e05949ff89fc809f2ef414e804e80db315c5528afb0c6a113c124404f97d6036c131403d80b24ad200fcc1300163144004863b0c46195400d801f28be0664a2e8cff2a7a100c9cf8e39018201645319442803f002c62880090c464654027803d0c760d2449d801b085637a400f82b5159a01c41bd403d8aee01d200fc0090016314431d804f069224ec00d801f01522c7447b8bea803f078c0048de90016314431d804f069224ec39195551b7a223481f806d19a648cc2bf80d3007a004c1fa801e80db2fb45df834f07860d62027c01b00163144004863b0c4646542b4806f009e01b2037c01b001631440f391dd0402512c69084a5081622ec197406d956e2424578404f968611341888e57111e24945de890919e230ea01ec6290182006410f8202806714e49ab4025800630aa00dc00b18a240bc48280090c76188c8ca8b610caa004c00a801a803f1fec0ed401b991e15a2005c0030016510462a400b80160024a1a801b0012007c817800b006637a45cf8995159a113458c8bbf1b3e4d8c446806f172d007e00d801f004a00240058de9007a2b34035815d20d900f65e48293124623d2012c00900160ffc00d8acd205a02b44828b611bd22f249b18b9908ca095c043903d0eca0c24a1f401f973e006e004800b286a00246f48623003600f46638d0f0cae17d400f902f00ea01b4027802480eb188c0b08281289501b603c8c14807b0024311801f007a0584a25806d0f460772036d22b0b4217d429c8652807b002400f902f001600cc00d8de9004a00f4027c07b0016) (q (ReplayFast.packedGroup 6 0x37476e82131dad024e0a590c10e3a024c13c40dd846e0894803400186460024388809d03b605f40e0863b0b4e0c748cb919501ba195c0aa8609101207dc78e822f04da1e6c3d081351fba0004771823720150006118822b1d823ae40008eea84633b341188ffc826b027c191822101ce038c09a80e8845f070478e810483df43d43cd85c2813f07bc1208327024e08bc1918309046a296c1038205187a092404f8b428493097c61e4235845e090461e8235013e00240f78241187a08bc09383270612424c103825f040b0c9c60941ef801218fc233918b022e4634089822f048230f41918b43013e4ea410d81ef1e1a28f41ef817301da3314082879b0f420812120ce7d001108d61918b42845f2a940048273229d08b633284a70a2908861938323165a1c0c61e421584463aa2107c20f201a08ac76c420f832e08dc772408981123ab2102c3d7066209b413395d12a1105ee227842902f507ce121864f04a209220f5c7890eed07860f081eb1f76083c7e241eb89ca08847db41e19f863ee410a8fce836b07acaa141a78c42331a0c7c52b0b2d009e18a83df0546081412580272a2209ec36b8708825753ec1fa87b103b61c740db4111838a3d62086c3f504f9041e2bd859e8007043400140b98d5202e2062d4ff0371022611a8ea6810b3ba41118ede80fb3aa41098ea680cb002c6284037810a0a32011c0090c7e031401180f9061200dc3a7807d18a2019423792af239e063c98b916d13de41bc836906502f101f631f81e928ba0664a2f93172a7a104c03583e900fa05e40ea407d8c3e15dc9eb80890c0d01ae0cc81da80cb008c01b80f90e9e00249d480c5061201941f4807d061e07cc035824080fb008c01b806507d200249d480c5151e2f4c60f8525126a03e43a78309175501ae5d5893480cb00249d4802300ca0c3c5de8b69034e2e4a032c009275200dc0118207018a2a3c0f08b7317a62ef460f832d0a4a10dc3b78935126e214c43a82d529da0e6201bd4310011008e004846b03d203e4184863f1c1601aca2e8023050e08b40958c5107ea08bc05981b503ba044401c8e2d059615a4383852d0e1218847c890cd006e001c2d68ea8806f0c24083806500fa3c249248f0280470c248c3846b00d6004470593a9018a07a418483f5004606d40ee8111088a00dc13e86db19ae0a14493828f9cea2d0a03ec07d1f5e00d410b8fac851b14bc28a428b87ea28f205cc0b904710a0e31d910685031cb4470932c8173447c05c427f82860e548f5424984923eea13ac6e3024509ce00486230c7e046408b8ca883ef1b740fb42718c76187c32a95ff0f460702135c831207e2eac4468a4884c718f4a01425b9d4a07147ad42578c46002c9db8c5084a71e7432a4251846a051c7dc4249832e3f3a121cfc1046a3f6a11fc5b11ec508ee30f952682a3307c60e8bbd15ca46fc5e940258bde009208fc151023d030626680c0817b133405e40b9899a02e211cc4cd097508de2758c2c846b13a4616406580ca30b2119c551185908c62738c2c845713c461642298bae30b2112c4df1859088e26e8c2c84431364616421f89ae30b210bc4d5185908562698c2c84271344616420f899e30b2105c4f51859051e2778c2c825743ac095411f8ac2051a011c3e9023d000e011800280db11cc036420987ea4d42062c0f90189007e07c801e840f57ac19542058cda0aa2100c00d0fe105ee31c861d13ae05ec6b241fd8d1634520b7d099231d02760048a1d04261f6404e8781283e4edc849816f1a5e017487a8cf30f51065e2718c2c832b1d745034163832a058a0c6d1b50aee063204ec0090c821e043ec881f1bae080468886dd03fa194404e820b032d07f63c087d90402344436e81fd2c2e15a2100c3eb038107f610987d90f024edc0b7838b20d634ba0fdc56302aa037479f815d096631e20fbc56303eb076c0ee81290a121a0463441f3879a2a3a038c0e900e2039a0f2c6f30c0d077e09781af0f1245d20ecc6dd03b2077c0f1c5050252157434041df8fbe04bc38e805d0f620fcc1ed83e703be06bc249817483b31f7c3d983f307b60f9c0ec81df81a2075c08a81b283b305d4660861f18ed05be31d816e80d301a461641d78c4650da02fc0090d3200ec02f91b709ee1b1426581d38cb246520e8cd0b01d907362628f6d03b6535a0e0c1dd046104ce0998137035506f6a6b8082835707540414195839e06520d4cafb030231420d1ccaf04f9066e0888124820b04142848c2c832b071c74c4191800a1f9499d852b220d062e0e78eb4830f008c33b84ed266d04ae861924505f902ee25980bb024904a628389f51859049e438800881871384616408981122fda05ad4ff2a6502c63ef8008815f0f1c227842b1a6e04a2054c09b187902961368488813b17b4b0640978c76467a043c3330fd225a2041c14f147900962fb8654802f0fd4004812704d2020c28385bd013a0e1407c83a700b602940d7801721b2469c04b8509099a009412e82d304ca46541a48087232e048c87f8a3d019e0bdc179828b052a04ac79e91271e890276012826504d2020c2838127014a0e9c02d81af21fa00242de8349232a188c19c8e4104c2465c86c825d05a60fac04e40a5874e09a40418127004a016c12e80a51c9633e204ec2e1013902961d3800900b6009412e887104ca) (ReplayFast.packedGroup 6 0x93432e83ff049606cc12784430c4601ec13082690f323e540b48e1902b2041a03fc049003a093c1268315159e110c143877b020201fc099907d2a8e1c242b7413380122b3c00e824d0092040403f824b27ba006c22183ff0c4614cc7ca8261299200249ee801b021701ec51e4101849e0c5471d82cd18f60024002863b0c46094c13e407f801218ec9ee801b0886188c0f386070e42042c32e9600809301240cb80090c760074126824b27ba006c22183ff0c4619742bf94c90b8d0126004807f07fe007412593dd003606cc126831508860a1c8178a3d2322040402486dd222a073a080c8c10d02414203fc01d049a110c13082691a123e5439a8e190093430c0ce401d801207bc00e863b009205849ee801b08860ffc311820308fa195405f807b21b245a4016879b03ad007600493dd003631440248a3d003a08a2024c0090886188c024847c80c301849c78e9c80c3072c0e28f3680930024311804927c64f7400d8161062a110c1ff902f0406195c8ca8a3d015a1e9c094810504ee241c02c81010601012600493dd0036058418a844307fe188c02486dd0aba09dc51e8005040602b403f8e7b120e164c27b80610d6a583c6288c630f3a029a030c00927ba006c1ff862303ce018418081b31a7607ea03fc00927ba006c0b083150dba09dc2218623040600142cc807f147a0ffc0f3813303ee0c0469d810103f718ec303410198a206cc4e681012572001a0fbce43228d04ce00493dd00361b742218623040628f42fa81330b4a195432e8c5103661e747218007139a040608085b11d2507c608585c6809300249ee804883df00249ee801b14790796004844327c9075e18a827a839f17240d4c22918a1067628280c2832f40b400441938d4208fa0b4c1690992030a0b4c4cb0a09037e263800101bd0456000825504ed043e00086b7149d03ae006929881af455c01ac001006903460b48c5100124e8c0478309022a03440758afb01ae043c8c0416983ae00220b0d02f00ad045608a800882030714080411581f2045451e87df04ad04560eb8115037603440d980f9087a05843ef848b08be03cc0d481019e3604047ac416182c204540dd8309078203440d981a907c9058608a81bb01a206cc0ad415f8756326a0aec1cf1aed056e0e7825a817702ec4e6413f8456087c0cb8ed082733c74257822d0b2d04d609a8e510416322209ac22b028e3232096c3db0fbe10e43af8331090e1ecc136837882571b74095411f9eea16c480b4035806a049204cd0f31672026454d4027804e015a08ec1251c320412045c08b03c904663118413081634d423e41178a5600e42cb915682273be40e38f1481eb091c454823881cb000409240e3804252fa05dc233187901f603e8237044a3eda05bc6af04fd02ae0558ed3044a4012055c23704263b6a04fc5b70f81024e327847680db1a2c05d4001800201b4628408d9a2a165c027c663045a004c2634001864e304c04e80090c76000404f8323061202341c294030232454c0498b0701d211340274093889e0374027408d8856027c04e800906122a94046861f01260b9cad34093960e04e4add408d954a10ac000809f013a0c240468af70b122c1a046c15f2b4d01ce02e917501d901b619383090002023460995b9085640fc44695a6809f2ef41df8c3c800328f40048001009e04b40048561280601cc4df8093015602dc1c8806d02521b748ab40738012158413186570722024c70c81050d0e0c8c3d0826d0dee044c047808d280618b43109195064e0fb40ed95d1216e426c133817d19320c1c103926b064e081c0ed817d242e0c9c0ee813d0646208c42b807316860ab4609407380e610ac0f88a7280e701cc6084093801215841c88621232a027c1919085023a024c673811f0dba141c07a9244812700242b0811d02b603940b4408d813e2bea036d40f07d250145a8404f8012000431085610646052402791950402559436e812921860822027c0090ac218848ca813f00da0812012c0c3235604d2000c001004a00240968a3d07ba07dc82d817d281e04f41ee90570c363db4666809301c500960048001103e28f4000820507ba00248258cbd20b6186c0e0804f069a427c0ae8161273e12b400c8f6d080a100c20380c304ce0edc9618117011a1e6c012416183ee002209ac1350446082c76e41359dce089480840ff8f4e0412000c28b001228f404f8323000204d42b181dd03b603fc0978d2d0a0204a40dc868b0d02004c02a81fb159104d60008a3d026a03fe04f81db0382017407f413b9d6a3f0410b8fcc826b28f400481c10002076c0be83230e2204ec09681611bd204d4071413b86461c4409e83270126038c1c8806d182504d6191830901d208846458beb02763142000c0011479038e78e813481bb215461e40a3a3de0dea049c09f06460c2411080e701c610ac226847b111a223c81f88250bc60832000c1db02fa027c1918309013a000411080e701d210aca67903f111a0dea000c001022e00242b183230e22076c0ce81c10c760c7404986231a1e0d7c0ae88470ff6028c2fe880903de09e48f887af0b82037476e82231dcd024e19180090e2236240008563013e0c74193809d08e2076c0c9819d0c76024c30f83912582507c2bb8445101207bc13c857d000a022e04586068127070478e8093026b)))) (q (q (ReplayFast.packedGroup 6 0x1f9414186f7004902860618001026603ac08580df02421f94009812702b209dc13e87ff04b9005600081210266030c3f2803723560b2c1474013821a28f409081330fca073c01b8001001a12b48d582cb002615dc2c98015038239d41e08b2d169a2ae42158e2a802b003400a800113f9004e0998121001a12b40af8013095e1a5401b859f23561f9401780a1016604e46c282231af902867e68fdb1e1a3e1c0508fde821b0484099810c8187042c06f80eb0185037e01b813301bd030e09980c2821704cc08591b701d604843618663023612ac061411b826646dc090810d044e067468a84af03561aec0e0410b81d604cc04481210266000463e40eb826600dc090800102364c34075810b147903ae0dd80370002046c98686db024204cc03e84ab1a2a12bc0d581c104e203aa085d06d03fa01f201bc0370266042c055815f00fa022485d9321029606f2085c1f7042a00dc09981fb00fa1e9c99081db021508560fb8037026657d403e41f7806e04cc0444037826604840008037026a04cc090932b000200dc049cead044a3f1201bd28b0cca00dc33191f50fca4d5c263847502c207dc2bb809303ce102420d82c92bc1068623381a10e5d0226044820b046e3eea09ac20b042903ae1ef9242809f013c07590ba809f0a5423a802f0aee05840af81350c0e013c2578d15001a08ea14ac14d095612b4331841102510a4e82981dc851b028c0b0828b8162032a143c0b10f6108ee0af823b026a003c64a41ed814607b483b427b8852569a02fc27b00be09f2142c7a701a10a0e0008aba821b00040ce87e5021904b60b08590801304b4004427fa5860022049c093001107ce0f9800884e309c40044273ac1e002211dc23b001109b61418008834f069c0044269853e00220ecc1d90011078e0f18008812302440044265a54e0022131cabd001109861a58008812b02540044145828a002204bc097001105960b2800884bf124c0044257a0ca002207ec0fd001109561c2800883a7074c0044253876600220aac155001105260a480088207040c004406f80de002200fc01f001109465878008849f0ffc004424d9bd20022125cd0f001109268c68008848f12dc0044239a7c6002211ac499001108ce1a480088463445c004422fa17a0022116c81f0011089e64d800884433bd400442179c160022109ce95001108466f18008841b39ec0044209ac060022102cce10011080e8ca800884034e7c00441fba76e00220fbd41f001107c69de800883df504c00441d7a30e00220e7c211001106de9398008835f422400441a3a29e00220cad1970011061e32c800882d3457400441618c7600220afc61f0011057631e800882b318fc004413f8fba0022099c563001104862b080088233157400441018fb20022068c6570011032e32a80088183194c00440b58ca20022059c64d001102ae3118008814718840044099827e02aa012c0090ac2158c000819d004a0a6c9d591f50022053c0e0811b2132057ca41403d807a048a020d24521860c0200dc0090c76445c3cd818c8017347c0044005801217e42f886550c06107c2ff89210126158c00d804108fa080c018800b1c72534406580050fbe0ca43a78d72800b0024209918b0c06107c2ff85f90be2195404980050f7210743db87b50132099410483070f3a0fac1ef850b009202d204cc2fd0606423c898401b801217c4020847d040600c405681190c06107c2ff85f90caa024c2b1801b001600242fc85f10caa1e7451e803107d60f7c04c916921b200b40d94099801217e42f886550bfe1e4404c400b801201042fc841f0c0617fc2f886550126158c209800b1c6603444e6400b80121edc3dc85f90be21954301841f0bfe024c2b18041195e11f410180050016006c51e827900f604bc02d865c8017002405185f90be2195420f86030bfe024c20987b70f7224842b18041195e080c0028e390e220ca4a6880cb231609e443c8697049e335c33880b30376007c0058d071cc639c4060869f21e24cb205ac1af020d02ce51e81af00f5028e00485f90be2195420f86030bfe024c3db87b9000a068a04ccc5102022bea020c09907ea002404c85f9083e180c2ff85f10caa024c49080410f6e1ee465780050be217fc10481db0146166c3d784a30e720db2051c1b70d8a5372020c009013217e420f86030bfe17c432a80930ac6248400287b90f6e10643ef8caf03b607740be812f016a13dc02e871d0f5e01040ca8527041101063db87b9195e001420e841302f2557c3b18031059e198c56984cb0c365174ab580b30612028c4e08d070a4632447318e2719f61a84020818681471ed407d80e701d218e422d80a3024232aa05ac1dd03b604bc0ce81b700720de40bc4099813228f400481591a1a0cfc2fc841f0c0617fc2f88655012631c40ae836f1b1e39cc3418021044e210c87c889d11c633b46bd84fd09ee361c4768d7e81330024301841f0bfe17e42f88655124228f40498563000a107409981591a1a02d40ba923d059e02646554159839631c2099c0090c06107c2ff85f90be219544908a3d0126158c09980ed0f4634342cf82e08267001420e841f0bf217c42ff80b502ea48f41678d071b15041e6318c508203060469e407f8cba065a024c0090c7643640f8401d801240b400e807f009200249ee801b147a) (q (ReplayFast.packedGroup 6 0x3ce434c81d3036601840128ceb212a0f4c11e40958002004409281231d5600ec0e281cb1ec2342c7a14085800202140648fa0810b000400980df00221b2409181251d4602047258a3d0222072c8238f3c80ef3abc28e8ea6806f00dc008818500ee037c51e8013045e049c103810318262a945f583ad189901de00980110a620254a3380c280db0044000812303a2049201bc0110345002e00880990026002c0b38129094200dc008800100d900de01c80df002628f400880990016059c66280ec80170044000812301be28f40428011013200dc0768011013204a4345807701be002c84c818700aa06c409b8085006e004c40686d88017002c042c01104fe04a203bc0110132004c0818241006a1b62030d0990362061c0da403980220a14094403781be004401c8bff02c2095401b40538d62014c07a400b80220554005403b81be28f2019c5c1240900961378128802b3dac7da81bf1e9500360068025041e0054019901b04563ba2019c20b028e3b9200ad5f502c208c405a80a3029900360068015006602141058225202500ce0198243005e027a019cc9f041639ba00ac00d04863dac01d85b118a205842e491b5041a0a6c0198015236e01847748ec30ce602da030c20b1fd23c5c7f8867f054e0b0a01dceef04164082006c00d096a04ec01d80610072455c13981a88077003425a813b005e3dac11285af193e31440b085c904e61e7c3cb915723a23bb40158e910322042403b400d9ed604b40068edf0276071401c803b1e9e3f9c09a8c510266047a09cc04b147904ce76f81c5026504d67b585c902671e5c0849014801b04b400690f4825b04b48ab813304e602346284133a532455c295932b002600bc98695f504da4db44e6412d802615a409d80a303f657d2090cb4f0622307a02fc0130dba0044000810500be04a208dc1e70a7208040d78441031e070a08bcc51045228f2087c0a303f502560ac8094821b028c145410b8146080a04cc501013103ce243845d0d12099c0f540c7867e0e0c2d3922f02a2031c58340df87ea037a075c7a304c503960808257013a09340ed81d51ed631441f685b1011a55fc863800681c7076c0b080bb82aa1e42052c42904f65224583408d9f9a16bc7b54063803a028c060404b87e602c4031804b01ca02ea031c3f301c5012e075804b01620fcc3d681dd03b60764829807c8097075c025806307b207740ed80b103b204ea031c04b01ca05a4008806501620fcc3cb820903ba076c09780a5063655fc0bc808d0371012e0b48011265613f405883f300960c6c0d380f300c62732075c0eb09f605a2075c6b701ca55b40cf40a581620292072c3f3051a076c0ee80df02d207642b440e383ba07640ed4093826a024a06fc00102ca004a06bc0110ad10016205800481ab4c8498681b6809f04140278128806f00dc00540c98dba004a061c03528c902ee3d887b30f820a4c0ce4097813204140ed805d2229015e2278c3b119e2f9a00ec0c9003a015c61e854d139a2bec5528437107e208c81f80bb012e31442e8891d189a315c0af815d027e02d204bc0bb187a00745528437139a20fc411903f00ae2bec2a6809d18ae4c44a678beb02fa02c43c48096817730f400e8aa5086e273441f8823207e015c57d854d182656e4628816102aa334c04e8c56803b015c61e854d0156273457d8169182602ec6288909168608e42158c571c4631ac5c48beb034a007205dc05715f615340b48c13089a10ac4e680ab2b7240fc11c888d18ae3fb47118c6b177a2e244028bea80af15340d189cd0186304c61e8aa5254a209444780bb147a0d54484804d17122d0c02b8bea819302ec51e40c38a9a05a205dc0bb0a9a0fd436e81f4816f1a8436591210285028606a8bf502fe2c0a04ac4670342086a046d317040900860108b1b107a038a00ac0151d5e08947e3404b83fa0702015c11703f9005600a82371d5d006e05580a30191005604680150096006c7de8095236e3fbc0518d8904564064295802b1fba02847b68c510b623de2050c6af1b12169c0b086070b723de41ca8143109a208445b8b0d03923d4c829901e812b3ef4046801500963624afa90bb001a455c136852b0329023600a804b1b123ef423a8161011a0254007800d098e2ec433184ab0b220512025ce630096389a00dc0151dae3b9c34586b700361044257401b8d1632446c495f521760034258826d0a56006a00acd8904163b5c64881471dc6005477590531d1e02dc051852b005646dc7ee8ec10142169c0b086070b72136c74d40b78d2a1f3c257800f001a11d45d8812c802b051c7718c911b1200547ee809fac4e00ac36087c1011a131c00680948057028c295809e802b051c7718c911b121ccc01580a30a5646dc76080a10b4e058430385b9002a3a6a050cc511eda16c474d402b992236243f28eb9079e160c0158e8f08ea0584046c08d1e3900de2bb95ca802700440008013024500960128edf043e3b92012c22b044a403a009c025002200d40728037002604a494c80d702aa034400087a70f42066c9158a3d1a1605b410f8162806f057c0519356804b004404c8011021e00440f081f30025005639980b68027004400080c102c209d2008c0eb0186042c06f812102661f9401b8001002a02840088b430e2239d2008c0130022043451e81210266) (ReplayFast.packedGroup 6 0x28c61e809b1e1a006c062400d947a010c0068c5680872a9457d8009182605ec51e4041977a2e245f5920316850036080809d045a31440d9800c806b002c01a403f8ba2314201ec0f1003900ee005801d0076111c15b847f208900ee00e8189156100e600e80691d4900de3778724806b1b8c7b682188067022406a807c805f0134057888f0c6a091c628402d80022802006c5a7001900561f58014804b02ac499401f82024c8a002c0051b05005e025801e802b18740c1400987e20022006c0a11ed5002600580b103e202c4a7b800b002e0a1c004925301620034130871d0511002609c8015001602c400b82870f660024125804b02ea535c1ba884f22be09e200bc6dd001b0004006856902d10036005810c8013012c51e800b016200243c48287214e0634005804b0162092c00480f302e100260058025001202c400b82610019005e00b800b000202c412595570199005e05895570016009400481390162092c6288711005a044c00b80e6805b0004043801718a100560588014804b002c058824b0096097c07e8172801304e400480ec803b00044e640098016012c84c80b1049605bc0048f7e8017002c00e80b3005a009409c402d87e2002a00ec1690017056457d800102ba0074152816100160194628815905da374481f888d154a304c052830900421d3a00ec15d003a315a010d03f111a20c4548826b17790076609800102c231449b182d3001601945528beb00ea54ac5a14013844204aa005c16102b2007495980130042007451e800b0166029a005c0030752002a00ec01d147a05840ac807300f50086009801d147a05842f585f50d6e57d427c84cb0b3601743d2807a8027004c010802d003a28f40b0802f01da0734a6b84cb218e1b543d7402f87d6004a016c01d147a05840ac806f02ae340c1f5807a8043004c00e8a3d02c20564010806f02ae0dbc681807a8043004c51e816102b2008484c8d3f1efe03b2010c14f06de01ea009ca3d005a05d40a78013003a058402e8020805b004c51e85eb005a159c0ff80ed029e000c3d18221005d00b6009801d02c22ea4010c4cb0cd6321a009c001003a28f40b08c5102b205740108ba92a96132c86384c501de1b543d787a9078202cc4e686f5061240d40094021947a053c00e816102b206cc38e90351ed9007600e816118a2008400e816118a20344631879b02510086059808c803b0074016816102b206cc84c80330b9602cc08c80212bba1ea41d587b2806700746e5802c805f00040b08159140100b60b08159213201f48ab8092803b058408b815902c206cc51e801d07be03b200ec00102ce00740b08159036628f41ef898101661b740f19282804b062c7da402189fa053200bc1811ed5004e5f580c71779002e00083f5147a002c00e8c5119661e7400385b11ec1002e00080030016024400e400b8016038c068400b82c202ec7b580791dc9000e001800b0125000e1fa8a3d0352000c005804f0216000e00083f507d615a4001879d0f4600bc00980a307be058400b805d0b72131c33180210a5612c430381e9234d00860058088802f00041fa800307d615a43ce87a3005e004c00b817507ea020a00bc3f5001600042b4802f02c2046c0444013814605842bb8235005a07b40218da28023000409089cc80170fd408b87a701a2000e08780d68003002c001803505a6008400b80370026037c008800101f2048c7558eb11d5a394c75480b900a6014475092871d25002e010800b01920092001c6c900060096008812880070084001800b8022000401e40038042430c36480350006004c0088001060201640708039004a002c01940398042430c0008035060207e400380410d3a005c00180131d423a9c33b932d11c21cb400581431d2500d600b80030026004400080f902463aac01a8059007e3aa405c8eb1093a04a201ac037002200040918b1302490096008800102390086001800b002203441018d2f0f3a017a00bc021004a005c0008011024a048c0408003002604a408280591c3200ce5128114804b000c0108001002204940098129020a392c861869103a5008600b80df002228f406887a702b5005e001800b8002004409181251a16034400581950382386407f400b8022055406880010246049402a8d0b0026519470c80eb0381000e0428013002203e401d800b002e07140ad8f65000604a47af826f008e00847aa4003801600ec00b81c5010a02547b280031eba053c0008011024a048c04080370026016427c80f71ec60b4c3398025218649147ab869d05021b7a012c0310026037c008800102c202440ca8255019e05d49a68da8802f000400881250076002c0a780310246020401b801301be3a4c0e38ea5002e016407b8019026200940b08091032a0954067817506d636a2012c059006e491486382590141005e01d800b1d26071c01c8ea48017009400b800a804b00ec0368001002204940918d0b1a4600940e58095029201dc1328c3c802f004401d806d002e000409281231a16348c01281cb1d42037c01b8033000e1abc042809501020504169801301f213e475686730d962384472872d10ca22bc1228313017a0e0c150851703663a7c0ca934c804b00040088123024a020401b8141002e01546858095010a052400980df01f234347468f3b000601147a08021006a))) (q (ReplayFast.packedGroup 5 0xae4a804005801604bc065801b000a1e9c3ce819d0026089c1f591108027002c0d98d3f074a0e8c5d485930115003e02e800f03ca04bc03f400f803a002c02e80ab0182000c06b84f70022032c00b801b000a003c3d18013002a45d401681ae802b00740058001002e079c05582110b7242940124013803a005c1ef91a6801f002c00e800100061c4402e871d0156030406b84fb002e28f400881ef03ce006c002800901da1ebc09793bf22ea12fc2dc860721da00dc009800f006238f473f80fb080a0ca40748e3501cd004e00e800b000202ac0608017003222ec14894dd0049000e00e800b0156030400b801b000a08cc08d8a3d00060224990807c8007007403480031d0200e2008c01d002e28f40048c130022004c00d8c3d002a00744848b42802b00740cb80bf04d2093c04780ad17d62e2421583c7061e15cc3f98c5101a62bca009c0ab0081004600e800b0156030400b801b000a084c08d8032801b002400680210022305400e800903de095c04e91cf02ee004c0518c51004628f400f85d102d50046010800d00220054553801383de0614080809d045a094c8e78177255e028c7d58d1301ae004c7094015803a008c51e8ab104ae027401f8aaa802300740058021001a0024214802b046600d40dd8015015230f49528825111e4c1c0178cd1043a007c008802717f5007e0008101003e53fc786402f8002094401e4015801600040dd802b046610a400d8009008600bc12883290076036430e847b1f06223c5db8825124a0052017c02f0039010e005801d005608cc00d8042806b0034010802b003600d451e40439f5604040178042806b002c00e8023046600d40098101008700ec61e4035801600740118233005f085c06991a3187900ae0018043147a002c035803503d2006c002802f03ba024c03e80a300560302021c01b008a035c051804183de315a010c01d001a006c55280210046010c188830f147a010402280d716862e246a090711779011600e80691d550106005801d004628f41878311089e07a411980a9187a46f415e83c700810086552800d00120084609402f801628f406b806b04920a5404b4021803a10a4a44888f104a113c446893103124e9c09e802f0042054c0cc883518a100be00e84292912223c4928d2920b219ec4128dad089e2234498818928ce314431a943f0ece225c3e44021904a28f4005801d08524f7c010823317c200bc02b4021a74e04f400180ec80370004005854d00c50036552801b001a2bec06d8009299e40fc446845b086e304ca4481ad061200845a140438012304a00dcaa5003a00040068c5703de040404e822d01ca) (q (ReplayFast.packedGroup 3 0x4c26087910afe01fc38883eb009255ac01880dd01f5004e00e8c51014208fc7498f671eba064c03380288013002c00680050156032c004879d14c6041a004c01d001a003c0028017147a0044004801315c62b641e3825a802700740068017147a00140ad8e93003a003c00b8a3d02fe2faa007c01d002e28f400283df00f50016005801d0002005c0018a3d0156030406b801103de003c00287110026037469186b521b2534407d401380020074388817d147a1b741ef819d01da1a0481a876503be01c4a68805501f50016005801d001e005c00180ab0182035c00881e70886065c0f2812f00fe016c00286dd04f2) (ReplayFast.packedGroup 1 0x1d001a005c51e8005001201ec0058001003a005c0018a3d000a02ac06080d7029e13dc27d800f0022032c3d1879d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37122 : (runProg 6 (evenMask 217) (s37122,get4 s37122 0) p37122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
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
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h62 h64 h68 h80 h84 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4633 u39 39) u56 56) u103 103) u120 120)
  have u81 := (R (R (R (R Z4634 u39 39) u56 56) u103 103) u120 120)
  have u33 := (R (R (R (R Z4635 u39 39) u56 56) u103 103) u120 120)
  have u97 := (R (R (R (R Z4636 u39 39) u56 56) u103 103) u120 120)
  have good : Claims4 f s37122 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,Z7710,(R u1 Z3 1)⟩,⟨(R Z720 u80 80),Z4970,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5712,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2324 109),Z6486,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1647,(R Z5990 u68 68),Z1647,Z1647⟩,⟨(R u49 Z2530 49),(R Z6719 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z359,Z3823,Z359,Z359⟩,⟨Z1197,Z5297,Z1197,Z1197⟩,⟨(R (R Z1866 u68 68) u108 108),Z6158,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u62 Z2752 62),(R (R Z6935 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z519,Z4814,Z519,Z519⟩,⟨Z1359,Z5558,Z1359,Z1359⟩,⟨(R Z2133 u97 97),(R (R Z6318 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u124 Z3031 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3427,(R Z7842 u64 64),(R u1 Z38 1)⟩,⟨Z883,Z5002,Z883,Z883⟩,⟨(R u93 Z1499 93),(R (R Z5753 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z6540,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z268,Z3642,Z268,Z268⟩,⟨Z1108,(R (R Z5165 u39 39) u103 103),Z1108,Z1108⟩,⟨Z1751,Z6030,Z1751,Z1751⟩,⟨(R u49 Z2577 49),(R (R (R Z6780 u16 16) u68 68) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3868,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u84 Z1238 84),Z5444,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1940,Z6198,Z1940,Z1940⟩,⟨Z2828,(R (R Z7070 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z550,Z4840,Z550,Z550⟩,⟨Z1386,Z5602,Z1386,Z1386⟩,⟨(R Z2186 u108 108),Z6358,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3089 124),(R (R Z7428 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z954,(R (R Z5038 u56 56) u120 120),Z954,Z954⟩,⟨(R u93 Z1532 93),Z5796,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),Z6584,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z291,Z3733,Z291,Z291⟩,⟨Z1138,Z5226,Z1138,Z1138⟩,⟨Z1800,Z6070,Z1800,Z1800⟩,⟨(R u113 Z2615 113),(R Z6813 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z465,Z4738,Z465,Z465⟩,⟨Z1309,(R (R Z5481 u39 39) u103 103),Z1309,Z1309⟩,⟨Z1971,Z6240,Z1971,Z1971⟩,⟨(R u113 Z2933 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4868 u39 39) u103 103),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1413,(R (R Z5634 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2235,Z6402,Z2235,Z2235⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3545,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u84 Z1017 84),Z5092,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1582 93),(R Z5954 u68 68),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6626 u64 64),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z329,Z3793,Z329,Z329⟩,⟨Z1160,Z5258,Z1160,Z1160⟩,⟨Z1828,(R (R Z6110 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R Z6857 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z498,Z4771,Z498,Z498⟩,⟨Z1336,Z5522,Z1336,Z1336⟩,⟨Z2071,Z6288,Z2071,Z2071⟩,⟨Z2992,(R (R Z7299 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4917 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1449 124),(R (R Z5672 u39 39) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6444,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7484 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3378,Z7742,(R u1 Z9 1)⟩,⟨(R Z745 u16 16),(R (R Z4975 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1487 93),Z5718,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z6498,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z233 65),Z3596,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z5139,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1655 u80 80),(R Z5998 u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),(R Z6736 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z366,Z3841,Z366,Z366⟩,⟨Z1201,Z5418,Z1201,Z1201⟩,⟨(R (R Z1870 u68 68) u108 108),Z6170,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2779,(R (R Z6943 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z535,Z4819,Z535,Z535⟩,⟨Z1365,(R (R (R (R Z5562 u39 39) u56 56) u103 103) u120 120),Z1365,Z1365⟩,⟨(R u44 Z2151 44),(R (R Z6330 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3035 124),(R (R Z7411 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z908 u17 17),(R (R Z5013 u39 39) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1503 29),(R (R Z5762 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),Z6554,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z276,Z3649,Z276,Z276⟩,⟨Z1116,Z5172,Z1116,Z1116⟩,⟨Z1756,(R (R Z6042 u16 16) u80 80),Z1756,Z1756⟩,⟨(R u49 Z2587 49),(R (R (R Z6784 u16 16) u68 68) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3876,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1251 u120 120),Z5455,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1950,Z6210,Z1950,Z1950⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7076 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z556,Z4848,Z556,Z556⟩,⟨Z1395,Z5610,Z1395,Z1395⟩,⟨(R u44 Z2191 44),Z6366,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7432 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3500,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5047 u56 56) u120 120),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u29 Z1554 29),(R (R Z5813 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6592,Z2435,Z2435⟩⟩,⟨⟨Z295,Z3758,Z295,Z295⟩,⟨Z1143,Z5234,Z1143,Z1143⟩,⟨(R Z1815 u97 97),Z6084,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2628,(R Z6830 u68 68),Z2628,Z2628⟩⟩,⟨⟨Z475,(R (R Z4743 u39 39) u103 103),Z475,Z475⟩,⟨Z1316,(R (R Z5490 u56 56) u120 120),Z1316,Z1316⟩,⟨Z1975,Z6252,Z1975,Z1975⟩,⟨Z2946,(R (R Z7200 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z579,(R (R Z4876 u39 39) u103 103),Z579,Z579⟩,⟨Z1425,(R (R Z5649 u56 56) u120 120),Z1425,Z1425⟩,⟨(R Z2239 u108 108),Z6414,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7457 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z159,Z3555,Z159,Z159⟩,⟨(R u84 Z1024 84),Z5101,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u93 Z1592 93),(R Z5962 u68 68),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2511 113),Z6664,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z340,Z3799,Z340,Z340⟩,⟨Z1169,(R (R Z5269 u39 39) u103 103),Z1169,Z1169⟩,⟨(R u44 Z1832 44),Z6122,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2708 113),(R (R Z6873 u64 64) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z4775,Z502,Z502⟩,⟨Z1344,(R (R Z5528 u56 56) u120 120),Z1344,Z1344⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6296 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3012,(R (R Z7305 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4927,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1453 84),(R (R Z5681 u39 39) u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6456,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3320,(R Z7556 u64 64),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,Z7782,(R u65 Z21 65)⟩,⟨Z750,(R (R Z4983 u39 39) u103 103),Z750,Z750⟩,⟨(R u93 Z1491 93),(R (R Z5726 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z6516,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z249,Z3618,Z249,Z249⟩,⟨(R u93 Z1088 93),Z5148,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1712,(R Z6012 u68 68),Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R (R Z6763 u64 64) u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3850,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1215,(R (R Z5427 u56 56) u120 120),Z1215,Z1215⟩,⟨(R u109 Z1906 109),Z6180,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6970 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z541,Z4827,Z541,Z541⟩,⟨Z1375,Z5571,Z1375,Z1375⟩,⟨Z2170,(R (R Z6341 u16 16) u80 80),Z2170,Z2170⟩,⟨Z3044,(R (R Z7417 u16 16) u80 80),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z923 84),(R (R Z5021 u39 39) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5768,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2385 45),Z6562,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z283,Z3675,Z283,Z283⟩,⟨Z1122,(R (R Z5189 u56 56) u120 120),Z1122,Z1122⟩,⟨(R Z1762 u97 97),Z6050,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2591 49),(R (R (R Z6789 u16 16) u68 68) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1281 93),Z5464,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1956,Z6220,Z1956,Z1956⟩,⟨Z2893,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z560,Z4852,Z560,Z560⟩,⟨Z1403,Z5616,Z1403,Z1403⟩,⟨(R u44 Z2199 44),Z6382,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7436 u16 16) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z970 84),Z5061,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1564 29),(R (R (R (R Z5824 u39 39) u56 56) u103 103) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2482 u108 108),Z6606,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z299,Z3763,Z299,Z299⟩,⟨Z1147,(R (R Z5243 u56 56) u120 120),Z1147,Z1147⟩,⟨(R u44 Z1820 44),Z6092,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6839 u68 68),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z486,Z4751,Z486,Z486⟩,⟨Z1323,Z5509,Z1323,Z1323⟩,⟨Z2043,Z6260,Z2043,Z2043⟩,⟨(R u62 Z2964 62),(R Z7271 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z594,(R (R Z4885 u56 56) u120 120),Z594,Z594⟩,⟨Z1440,Z5656,Z1440,Z1440⟩,⟨(R u44 Z2246 44),Z6426,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3258,(R (R Z7463 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3569,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1033 84),Z5106,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1604,(R (R (R Z5972 u16 16) u68 68) u80 80),Z1604,Z1604⟩,⟨Z2522,Z6676,Z2522,Z2522⟩⟩,⟨⟨(R Z349 u103 103),Z3811,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1184,(R (R Z5277 u39 39) u103 103),Z1184,Z1184⟩,⟨(R u44 Z1836 44),Z6134,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2720 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z506,Z4783,Z506,Z506⟩,⟨Z1350,Z5535,Z1350,Z1350⟩,⟨Z2083,(R (R Z6302 u16 16) u80 80),Z2083,Z2083⟩,⟨(R Z3020 u60 60),Z7344,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4933 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5689 u56 56) u120 120),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2316 109),Z6464,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,(R Z7622 u64 64),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3417,Z7803,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z772 u80 80),Z4992,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6530 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z261,Z3633,Z261,Z261⟩,⟨Z1099,Z5156,Z1099,Z1099⟩,⟨(R Z1735 u33 33),(R Z6020 u68 68),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2558 113),(R Z6771 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z395,Z3855,Z395,Z395⟩,⟨Z1230,(R (R Z5435 u39 39) u103 103),Z1230,Z1230⟩,⟨Z1927,Z6190,Z1927,Z1927⟩,⟨Z2802,(R Z7035 u64 64),Z2802,Z2802⟩⟩,⟨⟨Z545,(R (R Z4834 u56 56) u120 120),Z545,Z545⟩,⟨Z1382,(R (R Z5594 u56 56) u120 120),Z1382,Z1382⟩,⟨Z2182,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2182,Z2182⟩,⟨(R u124 Z3082 124),(R (R Z7423 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z927,(R (R Z5029 u39 39) u103 103),Z927,Z927⟩,⟨(R u93 Z1527 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),Z6570,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z287,Z3726,Z287,Z287⟩,⟨Z1133,(R (R Z5218 u56 56) u120 120),Z1133,Z1133⟩,⟨(R (R Z1787 u33 33) u39 39),Z6062,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2605 113),(R Z6801 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3885,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1293 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1963,(R Z6232 u64 64),Z1963,Z1963⟩,⟨(R Z2916 u61 61),(R (R Z7188 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z564,(R (R Z4860 u39 39) u103 103),Z564,Z564⟩,⟨Z1409,(R (R Z5625 u39 39) u103 103),Z1409,Z1409⟩,⟨Z2230,Z6392,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7445 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,(R (R Z5069 u56 56) u120 120),Z980,Z980⟩,⟨(R u29 Z1568 29),(R (R Z5839 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6616,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z317,Z3769,Z317,Z317⟩,⟨Z1152,(R (R Z5250 u39 39) u103 103),Z1152,Z1152⟩,⟨Z1824,(R Z6100 u64 64),Z1824,Z1824⟩,⟨(R u124 Z2668 124),(R (R Z6847 u64 64) u68 68),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z492,Z4761,Z492,Z492⟩,⟨Z1329,Z5514,Z1329,Z1329⟩,⟨(R (R Z2055 u39 39) u56 56),Z6278,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u124 Z2976 124),(R (R Z7295 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4911,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1445,(R (R Z5664 u39 39) u103 103),Z1445,Z1445⟩,⟨(R u44 Z2253 44),Z6436,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3296 124),(R (R Z7477 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3581,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z5117,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5980 u68 68),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z6704,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z353,Z3818,Z353,Z353⟩,⟨Z1192,(R (R Z5286 u39 39) u103 103),Z1192,Z1192⟩,⟨Z1847,Z6148,Z1847,Z1847⟩,⟨(R u62 Z2742 62),Z6927,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z510,(R (R Z4805 u39 39) u103 103),Z510,Z510⟩,⟨Z1355,(R (R Z5547 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u109 Z2115 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3026 124),Z7383,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z696,(R (R Z4962 u56 56) u120 120),Z696,Z696⟩,⟨(R u29 Z1469 29),Z5701,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),Z6478,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,Z7662,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,(R Z7711 u64 64),(R u1 Z4 1)⟩,⟨(R Z721 u80 80),(R (R Z4971 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R Z6490 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3593,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1057 29),Z5128,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1650,(R Z5992 u68 68),Z1650,Z1650⟩,⟨(R u49 Z2531 49),(R Z6723 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z360,Z3824,Z360,Z360⟩,⟨Z1198,(R (R Z5299 u56 56) u120 120),Z1198,Z1198⟩,⟨(R Z1867 u68 68),Z6162,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u62 Z2754 62),(R (R Z6936 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z522,Z4816,Z522,Z522⟩,⟨Z1360,(R (R Z5559 u39 39) u103 103),Z1360,Z1360⟩,⟨Z2136,(R (R Z6320 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u124 Z3032 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z5004 u39 39) u103 103),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1500,(R (R Z5757 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2359 109),Z6546,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z269,Z3644,Z269,Z269⟩,⟨Z1111,(R (R Z5166 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1752,Z6034,Z1752,Z1752⟩,⟨(R u49 Z2578 49),(R (R (R Z6781 u16 16) u68 68) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z3873,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨(R u84 Z1239 84),Z5445,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1943,Z6200,Z1943,Z1943⟩,⟨Z2831,(R (R Z7072 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z551,(R (R Z4841 u39 39) u103 103),Z551,Z551⟩,⟨Z1389,(R (R Z5604 u56 56) u120 120),Z1389,Z1389⟩,⟨Z2187,Z6360,Z2187,Z2187⟩,⟨(R u124 Z3091 124),(R (R Z7429 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z5041,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u93 Z1534 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z6586,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z292,Z3735,Z292,Z292⟩,⟨Z1139,(R (R Z5227 u39 39) u103 103),Z1139,Z1139⟩,⟨(R (R Z1812 u97 97) u103 103),Z6078,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z466,Z4740,Z466,Z466⟩,⟨Z1310,(R (R (R (R Z5484 u39 39) u56 56) u103 103) u120 120),Z1310,Z1310⟩,⟨Z1972,Z6242,Z1972,Z1972⟩,⟨(R u113 Z2934 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z573,Z4869,Z573,Z573⟩,⟨Z1414,Z5637,Z1414,Z1414⟩,⟨(R Z2236 u108 108),Z6408,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3211,(R (R Z7453 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z146,Z3546,Z146,Z146⟩,⟨(R u84 Z1019 84),Z5093,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1583 93),(R Z5956 u68 68),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),Z6656,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z331,Z3794,Z331,Z331⟩,⟨Z1164,(R (R Z5260 u39 39) u103 103),Z1164,Z1164⟩,⟨(R u44 Z1829 44),Z6114,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2687 49),(R Z6858 u68 68),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z499,Z4772,Z499,Z499⟩,⟨Z1341,Z5523,Z1341,Z1341⟩,⟨Z2074,(R Z6290 u64 64),Z2074,Z2074⟩,⟨(R Z2997 u126 126),(R (R Z7301 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4920,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1450 84),Z5673,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2297 45),(R Z6446 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3317,(R (R Z7486 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3382,Z7743,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z746 u16 16),Z4978,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z6500,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1077 93),(R (R Z5140 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1656 u80 80),(R Z6000 u68 68),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2551 113),(R Z6740 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z369,Z3843,Z369,Z369⟩,⟨Z1203,Z5419,Z1203,Z1203⟩,⟨(R u45 Z1879 45),(R (R Z6174 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6944 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z536,(R (R Z4822 u56 56) u120 120),Z536,Z536⟩,⟨Z1368,(R (R Z5565 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u44 Z2152 44),(R (R Z6332 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3037,(R (R Z7413 u16 16) u80 80),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z920 84),Z5014,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5763 u39 39) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2381 u126 126),Z6556,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z277,Z3651,Z277,Z277⟩,⟨Z1118,(R (R Z5174 u56 56) u120 120),Z1118,Z1118⟩,⟨(R Z1759 u97 97),(R (R Z6044 u16 16) u80 80),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2588 49),(R (R (R Z6785 u16 16) u68 68) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3877,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1254,(R (R Z5456 u39 39) u103 103),Z1254,Z1254⟩,⟨Z1951,Z6212,Z1951,Z1951⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7077 u16 16) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z557,Z4849,Z557,Z557⟩,⟨Z1396,Z5611,Z1396,Z1396⟩,⟨(R u44 Z2192 44),Z6368,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z3100 124),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3501,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z967 84),(R (R Z5053 u56 56) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1555 29),(R (R Z5817 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6594,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z296,Z3759,Z296,Z296⟩,⟨Z1144,Z5238,Z1144,Z1144⟩,⟨(R (R Z1817 u97 97) u103 103),Z6086,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6831 u68 68),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z478,Z4744,Z478,Z478⟩,⟨Z1318,Z5493,Z1318,Z1318⟩,⟨Z1976,Z6254,Z1976,Z1976⟩,⟨(R u62 Z2952 62),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4877 u39 39) u103 103),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5653,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2240 u108 108),Z6416,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3242,(R (R Z7459 u16 16) u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3559,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1026 84),Z5102,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u93 Z1593 93),(R Z5964 u68 68),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z6666,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z343,Z3800,Z343,Z343⟩,⟨Z1172,Z5270,Z1172,Z1172⟩,⟨(R u44 Z1833 44),Z6126,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2713 113),(R Z6875 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z503,(R (R Z4776 u39 39) u103 103),Z503,Z503⟩,⟨Z1347,Z5531,Z1347,Z1347⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6298 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3016,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4928,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R (R (R Z5683 u39 39) u56 56) u103 103) u120 120),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2313 109),Z6458,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3321,Z7567,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,(R Z7786 u64 64),(R u65 Z24 65)⟩,⟨Z767,Z4984,Z767,Z767⟩,⟨(R u93 Z1492 93),(R (R (R (R Z5728 u39 39) u56 56) u103 103) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z6518,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z255,Z3619,Z255,Z255⟩,⟨(R Z1091 u81 81),(R (R Z5149 u39 39) u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1723,(R Z6014 u68 68),Z1723,Z1723⟩,⟨(R u113 Z2555 113),(R (R (R Z6764 u16 16) u68 68) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z382,Z3852,Z382,Z382⟩,⟨(R (R Z1224 u20 20) u56 56),Z5430,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u109 Z1917 109),Z6182,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2785 u126 126),Z6974,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z542,Z4828,Z542,Z542⟩,⟨Z1376,(R (R Z5583 u56 56) u120 120),Z1376,Z1376⟩,⟨Z2171,(R (R Z6342 u16 16) u80 80),Z2171,Z2171⟩,⟨Z3051,(R (R Z7418 u16 16) u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z924 84),Z5022,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1508 29),(R (R Z5770 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z6564,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z284,Z3677,Z284,Z284⟩,⟨Z1124,Z5208,Z1124,Z1124⟩,⟨(R Z1763 u97 97),Z6052,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2602 113),(R (R (R Z6791 u16 16) u68 68) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1286 93),Z5466,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1960,Z6222,Z1960,Z1960⟩,⟨(R u49 Z2895 49),Z7110,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z561,(R (R Z4855 u56 56) u120 120),Z561,Z561⟩,⟨Z1406,(R (R Z5617 u39 39) u103 103),Z1406,Z1406⟩,⟨Z2205,Z6384,Z2205,Z2205⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7442 u16 16) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3519,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z971 84),Z5063,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u29 Z1565 29),(R (R Z5827 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6608,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z300,Z3764,Z300,Z300⟩,⟨Z1148,Z5247,Z1148,Z1148⟩,⟨Z1821,Z6094,Z1821,Z1821⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6840 u68 68),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z488,Z4753,Z488,Z488⟩,⟨Z1325,Z5510,Z1325,Z1325⟩,⟨Z2045,Z6262,Z2045,Z2045⟩,⟨(R u62 Z2965 62),Z7278,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4888,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u84 Z1441 84),(R (R Z5659 u56 56) u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2247 44),Z6428,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3260,(R (R Z7465 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3574,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 (R Z1036 u68 68) 84),(R (R Z5107 u39 39) u103 103),(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1606,(R Z5974 u68 68),Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z6680,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3813,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1186,Z5278,Z1186,Z1186⟩,⟨Z1837,Z6136,Z1837,Z1837⟩,⟨(R u113 Z2726 113),Z6889,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z507,Z4799,Z507,Z507⟩,⟨Z1352,(R (R Z5538 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u45 Z2084 45),(R (R Z6304 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3022 u60 60),Z7345,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4953,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u124 Z1458 124),Z5692,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2317 109),Z6470,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,Z7641,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3420,(R Z7807 u64 64),Z35⟩,⟨(R Z773 u80 80),Z4993,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1496 93),Z5737,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),Z6534,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z262,Z3635,Z262,Z262⟩,⟨Z1102,(R (R Z5157 u39 39) u103 103),Z1102,Z1102⟩,⟨(R Z1736 u33 33),(R Z6022 u68 68),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2574,(R Z6774 u68 68),Z2574,Z2574⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z3857,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨(R u84 Z1232 84),Z5436,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1928,Z6192,Z1928,Z1928⟩,⟨Z2805,(R (R Z7053 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z546,Z4837,Z546,Z546⟩,⟨Z1383,Z5597,Z1383,Z1383⟩,⟨(R Z2183 u108 108),Z6350,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3083 124),(R (R Z7424 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z929,(R (R Z5030 u39 39) u103 103),Z929,Z929⟩,⟨(R u93 Z1528 93),(R (R Z5789 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z6572,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z288,Z3729,Z288,Z288⟩,⟨Z1134,Z5221,Z1134,Z1134⟩,⟨(R (R Z1788 u33 33) u39 39),Z6064,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2612 113),(R Z6803 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,⟨(R u93 Z1299 93),Z5474,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1966,(R (R Z6234 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u113 Z2921 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,Z4861,Z565,Z565⟩,⟨Z1410,(R (R Z5626 u39 39) u103 103),Z1410,Z1410⟩,⟨Z2232,Z6394,Z2232,Z2232⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7447 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z981,Z5088,Z981,Z981⟩,⟨(R u29 Z1569 29),Z5842,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),Z6618,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z321,Z3771,Z321,Z321⟩,⟨Z1154,Z5251,Z1154,Z1154⟩,⟨Z1825,Z6102,Z1825,Z1825⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6848 u68 68),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z495,(R (R Z4764 u56 56) u120 120),Z495,Z495⟩,⟨Z1330,(R (R Z5517 u56 56) u120 120),Z1330,Z1330⟩,⟨(R Z2056 u56 56),Z6280,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u124 Z2986 124),(R (R Z7296 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z4913 u39 39) u103 103),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u124 Z1446 124),Z5667,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2255 44),Z6438,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z3297 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3582,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 (R Z1040 u68 68) 84),(R (R Z5119 u39 39) u103 103),(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5984 u68 68),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R Z6706 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z354,Z3820,Z354,Z354⟩,⟨Z1193,(R (R (R (R Z5288 u39 39) u56 56) u103 103) u120 120),Z1193,Z1193⟩,⟨Z1850,Z6152,Z1850,Z1850⟩,⟨(R u62 Z2743 62),(R Z6931 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z511,Z4806,Z511,Z511⟩,⟨Z1356,Z5550,Z1356,Z1356⟩,⟨(R u109 Z2116 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3028 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z714,Z4966,Z714,Z714⟩,⟨(R u29 Z1470 29),(R (R Z5704 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),Z6480,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3353,Z7665,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,Z7733,(R u1 Z5 1)⟩,⟨Z722,Z4972,Z722,Z722⟩,⟨(R u93 Z1485 93),Z5716,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z6494,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3594,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1065 u17 17),(R (R Z5130 u39 39) u103 103),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R Z1653 u80 80),(R Z5994 u68 68),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2532 49),(R Z6729 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z363,Z3825,Z363,Z363⟩,⟨Z1199,(R (R Z5303 u56 56) u120 120),Z1199,Z1199⟩,⟨(R (R Z1868 u68 68) u108 108),Z6164,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2757 u56 56),(R (R Z6938 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z524,Z4817,Z524,Z524⟩,⟨Z1362,(R (R Z5560 u39 39) u103 103),Z1362,Z1362⟩,⟨(R u44 Z2139 44),(R (R Z6326 u16 16) u80 80),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z3033 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z906 u17 17) u20 20),Z5005,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u29 Z1501 29),Z5760,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),Z6548,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z270,Z3645,Z270,Z270⟩,⟨Z1113,(R (R (R (R Z5168 u39 39) u56 56) u103 103) u120 120),Z1113,Z1113⟩,⟨Z1753,Z6036,Z1753,Z1753⟩,⟨(R u49 Z2579 49),(R (R (R Z6782 u16 16) u68 68) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z3874,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1241,Z5447,Z1241,Z1241⟩,⟨Z1947,Z6202,Z1947,Z1947⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7073 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z554,Z4842,Z554,Z554⟩,⟨Z1392,Z5608,Z1392,Z1392⟩,⟨(R Z2188 u108 108),Z6362,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3093 124),(R (R Z7430 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5043 u56 56) u120 120),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1552 u126 126),Z5801,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2424 109),Z6588,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z293,Z3739,Z293,Z293⟩,⟨Z1140,Z5229,Z1140,Z1140⟩,⟨(R (R Z1813 u97 97) u103 103),Z6080,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2617 113),(R Z6818 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z471,Z4741,Z471,Z471⟩,⟨Z1311,(R (R Z5487 u39 39) u103 103),Z1311,Z1311⟩,⟨Z1973,Z6244,Z1973,Z1973⟩,⟨(R u113 Z2939 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u44 Z574 44),Z4871,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1416,(R (R Z5639 u56 56) u120 120),Z1416,Z1416⟩,⟨(R Z2237 u108 108),Z6410,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7455 u16 16) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z148,Z3547,Z148,Z148⟩,⟨(R u84 Z1020 84),(R (R Z5094 u39 39) u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1590 93),(R Z5958 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z6658,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z332,Z3795,Z332,Z332⟩,⟨Z1165,(R (R Z5264 u56 56) u120 120),Z1165,Z1165⟩,⟨Z1830,Z6118,Z1830,Z1830⟩,⟨(R u49 Z2693 49),(R (R Z6862 u64 64) u68 68),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z500,Z4773,Z500,Z500⟩,⟨Z1342,(R (R Z5524 u39 39) u103 103),Z1342,Z1342⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6292 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2999,(R (R Z7302 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4923,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1451,(R (R Z5676 u56 56) u120 120),Z1451,Z1451⟩,⟨(R u45 Z2299 45),Z6449,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3318,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,(R Z7747 u64 64),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),Z4980,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1489 93),Z5724,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z6502,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z244,Z3614,Z244,Z244⟩,⟨(R u93 Z1082 93),Z5141,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1657 u80 80),(R Z6006 u68 68),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2552 113),(R (R (R Z6749 u16 16) u68 68) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z372,Z3845,Z372,Z372⟩,⟨Z1204,Z5422,Z1204,Z1204⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z6176 u16 16) u80 80),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z537,Z4825,Z537,Z537⟩,⟨Z1369,Z5566,Z1369,Z1369⟩,⟨Z2153,(R (R Z6334 u16 16) u80 80),Z2153,Z2153⟩,⟨Z3038,(R (R Z7414 u16 16) u80 80),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z921 84),Z5016,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1505 29),(R (R (R (R Z5764 u39 39) u56 56) u103 103) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z6558,Z2382,Z2382⟩⟩,⟨⟨Z281,Z3661,Z281,Z281⟩,⟨Z1119,Z5177,Z1119,Z1119⟩,⟨(R Z1760 u97 97),Z6046,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2589 49),(R (R (R Z6787 u16 16) u68 68) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z429,Z3878,Z429,Z429⟩,⟨(R u29 Z1255 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1953,Z6216,Z1953,Z1953⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7078 u16 16) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z558,Z4850,Z558,Z558⟩,⟨Z1400,Z5612,Z1400,Z1400⟩,⟨(R u44 Z2197 44),Z6378,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7434 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3503,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z968 84),Z5058,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1556 29),(R (R (R (R Z5819 u39 39) u56 56) u103 103) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2469,Z6596,Z2469,Z2469⟩⟩,⟨⟨Z297,Z3761,Z297,Z297⟩,⟨Z1145,(R (R Z5239 u39 39) u103 103),Z1145,Z1145⟩,⟨Z1818,Z6088,Z1818,Z1818⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6834 u68 68),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z481,(R (R Z4747 u56 56) u120 120),Z481,Z481⟩,⟨Z1321,(R (R Z5495 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2030,Z6256,Z2030,Z2030⟩,⟨(R u62 Z2953 62),Z7240,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R (R Z4879 u39 39) u56 56) u103 103) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5654,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2243 44),Z6418,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3245,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z163,Z3564,Z163,Z163⟩,⟨(R u84 Z1028 84),Z5103,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u93 Z1594 93),(R Z5968 u68 68),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),Z6668,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z347,Z3808,Z347,Z347⟩,⟨Z1180,Z5272,Z1180,Z1180⟩,⟨Z1834,Z6130,Z1834,Z1834⟩,⟨(R u113 Z2714 113),(R (R Z6882 u64 64) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z504,Z4777,Z504,Z504⟩,⟨Z1348,Z5533,Z1348,Z1348⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z6300 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3017,Z7323,Z3017,Z3017⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4929 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1455 124),(R (R Z5686 u39 39) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),Z6460,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3323,(R Z7611 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3408,(R Z7795 u64 64),(R u65 Z25 65)⟩,⟨Z768,(R (R Z4987 u56 56) u120 120),Z768,Z768⟩,⟨(R u93 Z1493 93),(R (R Z5731 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6524,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z256,Z3620,Z256,Z256⟩,⟨Z1095,Z5150,Z1095,Z1095⟩,⟨(R Z1733 u33 33),(R Z6016 u68 68),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2556 113),(R Z6766 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z383,Z3853,Z383,Z383⟩,⟨(R u84 Z1228 84),Z5432,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6184,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6987,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z543,(R (R Z4830 u39 39) u103 103),Z543,Z543⟩,⟨Z1380,Z5588,Z1380,Z1380⟩,⟨Z2179,(R (R Z6344 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u124 Z3079 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z925 84),(R (R Z5025 u56 56) u120 120),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5775 u56 56) u120 120),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2394 45),(R Z6566 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z285,Z3689,Z285,Z285⟩,⟨Z1128,Z5213,Z1128,Z1128⟩,⟨Z1765,Z6054,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R (R (R (R Z6792 u16 16) u64 64) u68 68) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1287 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1961,Z6228,Z1961,Z1961⟩,⟨(R u49 Z2902 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z562,Z4858,Z562,Z562⟩,⟨Z1407,(R (R Z5621 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2209,Z6386,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3521,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z972 84),Z5064,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u29 Z1566 29),(R (R (R (R Z5828 u39 39) u56 56) u103 103) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6612,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z302,Z3765,Z302,Z302⟩,⟨Z1149,Z5248,Z1149,Z1149⟩,⟨Z1822,Z6096,Z1822,Z1822⟩,⟨(R u124 Z2662 124),(R Z6842 u68 68),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z489,Z4755,Z489,Z489⟩,⟨Z1327,Z5512,Z1327,Z1327⟩,⟨Z2048,Z6270,Z2048,Z2048⟩,⟨(R Z2970 u60 60),(R (R Z7293 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z4900 u56 56) u120 120),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1442,Z5662,Z1442,Z1442⟩,⟨(R u44 Z2249 44),Z6432,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3261,(R (R Z7466 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3575,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1037 84),(R (R Z5111 u56 56) u120 120),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1627 u16 16),(R Z5976 u68 68),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2524 49),Z6692,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3814,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1190,(R (R Z5281 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u44 Z1838 44),Z6138,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2731,Z6893,Z2731,Z2731⟩⟩,⟨⟨Z508,Z4803,Z508,Z508⟩,⟨Z1353,Z5541,Z1353,Z1353⟩,⟨(R u45 Z2096 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z3023 u60 60),(R Z7369 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4957,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5694 u56 56) u120 120),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2318 109),Z6472,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,(R Z7642 u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3422,(R Z7816 u64 64),(R u1 Z36 1)⟩,⟨(R Z774 u80 80),(R (R Z4994 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6536,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z263,Z3639,Z263,Z263⟩,⟨Z1105,(R (R Z5161 u56 56) u120 120),Z1105,Z1105⟩,⟨(R Z1737 u33 33),(R Z6024 u68 68),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨Z2575,(R (R Z6778 u64 64) u68 68),Z2575,Z2575⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z3861,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨(R u84 Z1233 84),(R (R Z5439 u56 56) u120 120),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1936,Z6194,Z1936,Z1936⟩,⟨(R Z2809 u56 56),(R (R Z7068 u16 16) u80 80),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z547,Z4838,Z547,Z547⟩,⟨Z1384,Z5599,Z1384,Z1384⟩,⟨(R Z2184 u108 108),Z6354,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3085 124),(R (R Z7425 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3489,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z934 u81 81),(R (R (R (R Z5032 u39 39) u56 56) u103 103) u120 120),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1529 93),(R (R (R (R Z5792 u39 39) u56 56) u103 103) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2411 109),Z6578,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z289,Z3730,Z289,Z289⟩,⟨Z1135,Z5222,Z1135,Z1135⟩,⟨(R Z1789 u33 33),Z6066,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2613 113),(R (R Z6805 u64 64) u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z459,Z4733,Z459,Z459⟩,⟨(R Z1304 u81 81),(R (R Z5477 u56 56) u120 120),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1967,(R (R Z6236 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u113 Z2927 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z567,(R (R Z4864 u56 56) u120 120),Z567,Z567⟩,⟨Z1411,(R (R (R (R Z5628 u39 39) u56 56) u103 103) u120 120),Z1411,Z1411⟩,⟨Z2233,Z6396,Z2233,Z2233⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7448 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z988 u81 81),Z5089,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1580 93),(R (R Z5849 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z6620,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3773,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1155,(R (R Z5254 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u44 Z1826 44),Z6104,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z6851 u68 68),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z496,Z4769,Z496,Z496⟩,⟨Z1332,Z5520,Z1332,Z1332⟩,⟨Z2067,Z6282,Z2067,Z2067⟩,⟨(R u124 Z2987 124),(R (R Z7297 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4914,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u84 Z1447 84),(R (R Z5668 u56 56) u120 120),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u44 Z2260 44),Z6440,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3300,(R (R Z7481 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3585,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 (R Z1041 u68 68) 84),Z5120,(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5986 u68 68),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R Z6713 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z356,Z3821,Z356,Z356⟩,⟨Z1195,(R (R Z5291 u39 39) u103 103),Z1195,Z1195⟩,⟨Z1856,Z6154,Z1856,Z1856⟩,⟨Z2744,(R (R Z6932 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z512,(R (R Z4809 u56 56) u120 120),Z512,Z512⟩,⟨Z1357,Z5552,Z1357,Z1357⟩,⟨(R u109 Z2121 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3029 124),(R (R Z7399 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4967,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5709 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z6482,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3355,Z7692,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,Z7736,(R u1 Z8 1)⟩,⟨Z724,Z4973,Z724,Z724⟩,⟨(R u93 Z1486 93),(R (R Z5717 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z6496,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),Z5131,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1654,(R Z5996 u68 68),Z1654,Z1654⟩,⟨(R u113 Z2549 113),(R (R (R Z6733 u16 16) u68 68) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z365,Z3830,Z365,Z365⟩,⟨Z1200,(R (R Z5309 u56 56) u120 120),Z1200,Z1200⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z6166 u64 64),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2770,(R (R Z6941 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z531,(R (R Z4818 u39 39) u103 103),Z531,Z531⟩,⟨Z1363,(R (R Z5561 u39 39) u103 103),Z1363,Z1363⟩,⟨(R u44 Z2150 44),(R (R Z6328 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3034 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z5008 u56 56) u120 120),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u29 Z1502 29),(R (R Z5761 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),Z6552,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z275,Z3647,Z275,Z275⟩,⟨Z1114,(R (R Z5171 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1755,Z6038,Z1755,Z1755⟩,⟨(R u49 Z2586 49),(R (R (R Z6783 u16 16) u68 68) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1244 84),(R (R Z5450 u56 56) u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1948,Z6204,Z1948,Z1948⟩,⟨(R Z2835 u120 120),(R (R Z7074 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z555,(R (R Z4845 u56 56) u120 120),Z555,Z555⟩,⟨Z1394,(R (R Z5609 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2189,Z6364,Z2189,Z2189⟩,⟨(R u124 Z3096 124),(R (R Z7431 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z5046,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1553,(R (R Z5803 u56 56) u120 120),Z1553,Z1553⟩,⟨(R Z2433 u103 103),Z6590,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z294,Z3756,Z294,Z294⟩,⟨Z1142,(R (R Z5231 u56 56) u120 120),Z1142,Z1142⟩,⟨(R (R Z1814 u97 97) u103 103),Z6082,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2626,(R Z6821 u68 68),Z2626,Z2626⟩⟩,⟨⟨Z472,Z4742,Z472,Z472⟩,⟨Z1315,Z5488,Z1315,Z1315⟩,⟨Z1974,Z6246,Z1974,Z1974⟩,⟨Z2942,(R (R Z7197 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4872 u56 56) u120 120),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1419,Z5642,Z1419,Z1419⟩,⟨(R Z2238 u108 108),Z6412,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7456 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z152,Z3550,Z152,Z152⟩,⟨(R u84 Z1022 84),(R (R Z5098 u56 56) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u93 Z1591 93),(R Z5960 u68 68),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),Z6662,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z334,Z3797,Z334,Z334⟩,⟨Z1167,Z5268,Z1167,Z1167⟩,⟨Z1831,Z6120,Z1831,Z1831⟩,⟨(R Z2705 u61 61),(R Z6869 u68 68),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z501,Z4774,Z501,Z501⟩,⟨Z1343,Z5525,Z1343,Z1343⟩,⟨(R Z2078 u103 103),(R (R Z6294 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3011,(R (R Z7304 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4924,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1452 124),(R (R Z5680 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2303 45),Z6454,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3319,(R Z7538 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3393,(R Z7775 u64 64),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),Z4981,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5725 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6512,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z247,Z3615,Z247,Z247⟩,⟨(R u93 Z1083 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1658 u80 80),(R Z6008 u68 68),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2553 113),(R Z6759 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3847,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1209,(R (R Z5423 u39 39) u103 103),Z1209,Z1209⟩,⟨(R u109 Z1905 109),Z6178,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2783 u120 120),(R Z6958 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z539,Z4826,Z539,Z539⟩,⟨Z1370,(R (R Z5568 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2156,(R (R Z6340 u16 16) u80 80),Z2156,Z2156⟩,⟨Z3042,(R (R Z7415 u16 16) u80 80),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z922 84),(R (R Z5017 u56 56) u120 120),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1506 29),(R (R Z5767 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),Z6560,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z282,Z3668,Z282,Z282⟩,⟨Z1121,(R (R Z5179 u56 56) u120 120),Z1121,Z1121⟩,⟨(R Z1761 u97 97),Z6048,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2590 49),(R (R (R Z6788 u16 16) u68 68) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1278 u17 17),Z5463,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1954,Z6218,Z1954,Z1954⟩,⟨(R Z2839 u103 103),(R (R Z7080 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z559,(R (R Z4851 u39 39) u103 103),Z559,Z559⟩,⟨Z1402,(R (R Z5613 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u44 Z2198 44),Z6380,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7435 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z969 84),Z5059,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1557 29),(R (R Z5822 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2475,(R Z6600 u64 64),Z2475,Z2475⟩⟩,⟨⟨Z298,Z3762,Z298,Z298⟩,⟨Z1146,Z5240,Z1146,Z1146⟩,⟨Z1819,Z6090,Z1819,Z1819⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6835 u68 68),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z483,Z4750,Z483,Z483⟩,⟨Z1322,(R (R Z5505 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2041,Z6258,Z2041,Z2041⟩,⟨(R u62 Z2963 62),(R Z7264 u64 64),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4882 u39 39) u103 103),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5655 u39 39) u103 103),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u44 Z2244 44),Z6420,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3257,(R (R Z7462 u16 16) u80 80),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3566,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1030 84),Z5104,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u93 Z1595 93),(R (R (R Z5970 u16 16) u68 68) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6670 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3810,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1181,(R (R Z5273 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u44 Z1835 44),Z6132,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2719 113),(R (R Z6883 u64 64) u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z505,(R (R Z4780 u56 56) u120 120),Z505,Z505⟩,⟨Z1349,(R (R Z5534 u39 39) u103 103),Z1349,Z1349⟩,⟨(R Z2082 u120 120),(R (R Z6301 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3018,Z7335,Z3018,Z3018⟩⟩,⟨⟨Z671,Z4930,Z671,Z671⟩,⟨(R u84 Z1456 84),Z5687,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2315 109),Z6462,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3324,Z7618,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3413,(R Z7796 u64 64),(R u65 Z28 65)⟩,⟨(R Z771 u80 80),Z4990,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1494 93),Z5732,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),Z6528,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z258,Z3632,Z258,Z258⟩,⟨Z1096,(R (R Z5153 u56 56) u120 120),Z1096,Z1096⟩,⟨(R Z1734 u33 33),(R Z6018 u68 68),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2557 113),(R Z6770 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z389,Z3854,Z389,Z389⟩,⟨Z1229,Z5434,Z1229,Z1229⟩,⟨Z1924,Z6186,Z1924,Z1924⟩,⟨Z2787,(R Z7026 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z544,Z4831,Z544,Z544⟩,⟨Z1381,(R (R Z5590 u39 39) u103 103),Z1381,Z1381⟩,⟨Z2180,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2180,Z2180⟩,⟨(R u124 Z3080 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,Z5028,Z926,Z926⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5782,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2395 45),(R Z6568 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z286,Z3691,Z286,Z286⟩,⟨Z1132,(R (R Z5214 u39 39) u103 103),Z1132,Z1132⟩,⟨(R (R Z1786 u33 33) u39 39),Z6058,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2604 113),(R Z6795 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1292 93),Z5472,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1962,(R Z6230 u64 64),Z1962,Z1962⟩,⟨(R u49 Z2908 49),(R Z7187 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z563,Z4859,Z563,Z563⟩,⟨Z1408,Z5624,Z1408,Z1408⟩,⟨Z2229,Z6390,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7444 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3527,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,(R (R Z5065 u39 39) u103 103),Z979,Z979⟩,⟨(R u29 Z1567 29),(R (R (R (R Z5834 u39 39) u56 56) u103 103) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6614,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z308,Z3767,Z308,Z308⟩,⟨Z1151,Z5249,Z1151,Z1151⟩,⟨(R u44 Z1823 44),(R Z6098 u64 64),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6843 u68 68),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z491,(R (R Z4760 u39 39) u103 103),Z491,Z491⟩,⟨Z1328,(R (R Z5513 u39 39) u103 103),Z1328,Z1328⟩,⟨(R (R Z2053 u39 39) u56 56),Z6272,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u124 Z2975 124),(R (R Z7294 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4907,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1443 124),Z5663,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2251 44),Z6434,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3263,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z194,Z3578,Z194,Z194⟩,⟨(R u84 (R Z1038 u68 68) 84),Z5114,(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R Z1628 u64 64),(R Z5978 u68 68),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2525 49),Z6696,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3816,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1191,(R (R Z5285 u39 39) u103 103),Z1191,Z1191⟩,⟨Z1845,Z6146,Z1845,Z1845⟩,⟨Z2734,(R (R Z6902 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z509,Z4804,Z509,Z509⟩,⟨Z1354,Z5545,Z1354,Z1354⟩,⟨(R u109 Z2110 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3024 u60 60),(R Z7376 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4958 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1468 29),Z5697,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z6476,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,Z7652,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3424,Z7834,(R u1 Z37 1)⟩,⟨Z776,(R (R Z4998 u56 56) u120 120),Z776,Z776⟩,⟨(R u93 Z1498 93),(R (R Z5749 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z6538,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z267,Z3641,Z267,Z267⟩,⟨Z1107,Z5164,Z1107,Z1107⟩,⟨Z1749,(R (R Z6026 u64 64) u68 68),Z1749,Z1749⟩,⟨(R u49 Z2576 49),(R (R (R Z6779 u16 16) u68 68) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z402 u68 68),Z3866,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1235,Z5442,Z1235,Z1235⟩,⟨Z1937,Z6196,Z1937,Z1937⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7069 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z548,Z4839,Z548,Z548⟩,⟨Z1385,(R (R Z5600 u39 39) u103 103),Z1385,Z1385⟩,⟨(R Z2185 u108 108),Z6356,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3087 124),(R (R Z7426 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨Z88,Z3491,Z88,Z88⟩,⟨Z936,(R (R Z5035 u39 39) u103 103),Z936,Z936⟩,⟨(R u93 Z1531 93),(R (R Z5795 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z6580,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z290,Z3732,Z290,Z290⟩,⟨Z1137,Z5223,Z1137,Z1137⟩,⟨Z1799,Z6068,Z1799,Z1799⟩,⟨(R u113 Z2614 113),(R Z6809 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z460,Z4734,Z460,Z460⟩,⟨Z1307,Z5480,Z1307,Z1307⟩,⟨Z1969,Z6238,Z1969,Z1969⟩,⟨(R u113 Z2928 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z568,Z4867,Z568,Z568⟩,⟨Z1412,(R (R Z5631 u39 39) u103 103),Z1412,Z1412⟩,⟨Z2234,(R Z6398 u64 64),Z2234,Z2234⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7451 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1016 84),Z5091,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1581 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),Z6624,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z328,Z3774,Z328,Z328⟩,⟨Z1158,Z5257,Z1158,Z1158⟩,⟨(R u44 Z1827 44),Z6106,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2681,(R (R Z6855 u64 64) u68 68),Z2681,Z2681⟩⟩,⟨⟨Z497,Z4770,Z497,Z497⟩,⟨Z1335,Z5521,Z1335,Z1335⟩,⟨Z2069,Z6284,Z2069,Z2069⟩,⟨(R u124 Z2988 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z618,Z4915,Z618,Z618⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5671,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6442,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 Z3309 124),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3589,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1042,Z5121,Z1042,Z1042⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5988 u68 68),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R (R (R Z6716 u16 16) u68 68) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z357,Z3822,Z357,Z357⟩,⟨Z1196,(R (R Z5294 u56 56) u120 120),Z1196,Z1196⟩,⟨(R Z1865 u108 108),Z6156,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 Z2751 62),(R (R Z6934 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z518,Z4812,Z518,Z518⟩,⟨Z1358,(R (R Z5555 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u109 Z2122 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3030 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4969,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1474 29),Z5710,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),Z6484,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3357,Z7697,Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37122 ok37122)
