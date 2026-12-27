import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s34748 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506477) (lf 1107994367903989830) (lf 57349)) (node (lf 11611234443) (lf 105558351282192) (lf 11611234443) (lf 11611234443)) (node (lf 47834058006599) (lf 14227767374) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927751) (lf 7305586270103599759372) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490004101) (lf 3260771) (lf 13490004101) (lf 13490004101)) (node (lf 26941189365777) (lf 112160789856286) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912724033677) (lf 666610818430959630) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192058031) (lf 6789149494732342476814) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 13087522846) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 7822320302841473335342) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 1130533261190987832) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 738672809240461334) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 999903581552427150) (lf 13690830915) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8389140541) (lf 123157516910646) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 8707538817509052563464) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 936838889426518052) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 1080980466318344208) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 40136939708425) (lf 136353669906516) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860044872) (lf 792710507210866700) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 42334217707533) (lf 3252619) (lf 42334217707533) (lf 42334217707533)) (node (lf 12953460911) (lf 9298275992726942973982) (lf 12953460911) (lf 12953460911)) (node (lf 61028197523471) (lf 1130500273425743892) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856716849) (lf 7305793436785970806798) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3691241495) (lf 1116999921649516590) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322663) (lf 123156980039726) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 138002668781648) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798705064517816729654) (lf 828744801788035094) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 10773348923200854310916) (lf 14362632278) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592303) (lf 8855392024062220468288) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 7674638242969750470664) (lf 14967038111) (lf 14967038111)) (node (lf 8121098305) (lf 9076861025044543668262) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 774706002561171486) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 138555109113976) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129722466349) (lf 9076861010750892507148) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43433863667727) (lf 95668450738192) (lf 43433863667727) (lf 43433863667727)) (node (lf 16308920467) (lf 105564659515436) (lf 16308920467) (lf 16308920467)) (node (lf 62127843385361) (lf 1130537656955863062) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507124990128) (lf 6125057704176870785044) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 963870386419851398) (lf 1116999922186387510) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8120639541) (lf 109963242962996) (lf 8120639541) (lf 8120639541)) (node (lf 991319) (lf 5239505895649074839560) (lf 991319) (lf 991319)) (node (lf 8121147509) (lf 7231871364596804927524) (lf 8121147509) (lf 8121147509))) (node (node (lf 10846928735012479320070) (lf 16644333688) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575609) (lf 963880277192065096) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 9076680864566774104072) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 1071953475720249392) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 4765048839) (lf 4765048839)) (node (lf 131403519221927) (lf 8264961087021922041886) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 1130538755527983112) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 7674521152677973508110) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361898505) (lf 136350381572112) (lf 44531361898505) (lf 44531361898505)) (node (lf 103916265447573) (lf 136350985551916) (lf 103916265447573) (lf 103916265447573)) (node (lf 7718215763) (lf 828759092217905179) (lf 7718215763) (lf 7718215763)) (node (lf 2007157) (lf 882786897804951572) (lf 2007157) (lf 2007157))) (node (node (lf 1548437) (lf 918844286085726280) (lf 1548437) (lf 1548437)) (node (lf 1007667) (lf 105565330604086) (lf 1007667) (lf 1007667)) (node (lf 1810635) (lf 9002650693891923230728) (lf 1810635) (lf 1810635)) (node (lf 991289) (lf 7674674287159932289060) (lf 991289) (lf 991289))) (node (node (lf 12416589991) (lf 783720896249823248) (lf 12416589991) (lf 12416589991)) (node (lf 97926681115943860034904130) (lf 138551887888456) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 6051171644292049518604) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 9076861034940148318264) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 1107999865462128720) (lf 1138821)) (node (lf 8633859947400709554314) (lf 109956397858832) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023060679) (lf 1117024657037197390) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 9076473701182937939980) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3211625) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688721) (lf 1080950779504345118) (lf 62125695688721) (lf 62125695688721)) (node (lf 121509793800333) (lf 1130500273023090702) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436268718) (lf 7231916388498450808846) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1220629) (lf 1080971124496269356) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 954858784151945262) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 1130512371275055172) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513108) (lf 7305658333195195957270) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1843393) (lf 131952334995534) (lf 1843393) (lf 1843393)) (node (lf 12953559221) (lf 900825483825446976) (lf 12953559221) (lf 12953559221)) (node (lf 1810645) (lf 6493992579054663139336) (lf 1810645) (lf 1810645)) (node (lf 1139548161054703836) (lf 9076734923155465437220) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 1117010363385823248) (lf 130303739125925) (lf 130303739125925)) (node (lf 7047028807) (lf 131955757547606) (lf 7047028807) (lf 7047028807)) (node (lf 16040960235) (lf 828739304229896204) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758472331) (lf 3187075) (lf 13758472331) (lf 13758472331)) (node (lf 16174686381) (lf 7895990184446622285868) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412365) (lf 1130534358286712852) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194641) (lf 9076689875064563744782) (lf 7584194641) (lf 7584194641))) (node (node (lf 47832447049751) (lf 819754099167117364) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 9298276001523035996206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068439) (lf 1130538760359821392) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775440087) (lf 9076680872263355498518) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11611185285) (lf 1135030264486920288) (lf 11611185285) (lf 11611185285)) (node (lf 4228243487) (lf 8855446067257749012544) (lf 4228243487) (lf 4228243487)) (node (lf 15101305041) (lf 7231952413996934955016) (lf 15101305041) (lf 15101305041)) (node (lf 3162371) (lf 828759095439196208) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349391) (lf 7084333437505344225310) (lf 26941189349391) (lf 26941189349391)) (node (lf 114362699792580) (lf 1130484879457419272) (lf 114362699792580) (lf 114362699792580)) (node (lf 139104396091627) (lf 6493920524759159963662) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 81605370723245044590043142) (lf 109955995164688) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 64324987412517) (lf 112161729380396) (lf 64324987412517) (lf 64324987412517)) (node (lf 101553901350691461298454544) (lf 1130517866685792292) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132506990543024) (lf 7305649324896429572116) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 188437) (lf 900827140743299136) (lf 188437) (lf 188437)) (node (lf 12953526455) (lf 12080234548) (lf 12953526455) (lf 12953526455)) (node (lf 794697) (lf 6789032397843495747592) (lf 794697) (lf 794697)) (node (lf 8121147497) (lf 8781397866791225835556) (lf 8121147497) (lf 8121147497))) (node (node (lf 88859811120685952352403462) (lf 16912449603) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 869299194305118384) (lf 8265096218100487585864) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925315) (lf 9076689871766028861448) (lf 1925315) (lf 1925315)) (node (lf 3244303) (lf 7305793459875714990136) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355786375) (lf 3244369) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 864777995108745246) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 1130500272888872972) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 6125057700878335901710) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 44533509398541) (lf 1597456) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025301) (lf 7084369475098456277038) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 1130512369932877872) (lf 14430150867) (lf 14430150867)) (node (lf 68727329169461) (lf 8707800032884510294036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120958896734348) (lf 1080973874818842696) (lf 120958896734348) (lf 120958896734348)) (node (lf 1548467) (lf 8265060179407863906358) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 6789068426640514777096) (lf 2056415) (lf 2056415)) (node (lf 136905708437688) (lf 9002839860469435924516) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11879620745) (lf 1008900880973791248) (lf 11879620745) (lf 11879620745)) (node (lf 125907840344261) (lf 8265096220299510841420) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 7674485122781442850828) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 891820485338775620) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 1099008059235991656) (lf 1138823)) (node (lf 59926403964965) (lf 1117002666804314128) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575462789314) (lf 8265105231896812109908) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 7231862344203410636812) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3342697) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446929) (lf 8265105202209998159902) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707800064226900869260) (lf 1130512367651176462) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946281) (lf 8707655914397899292686) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295408787) (lf 13087637548) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091735) (lf 1116988373153202222) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653364884) (lf 1130537660042870852) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298262528114529304756) (lf 7674638250666331865110) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 417827) (lf 1335374) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 918839882334961728) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 6789149491433807593480) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 9076861023945032040484) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 16107044880) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 9298240000213807661152) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 882782499758440460) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 8264952087519248678956) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 1130500273559961622) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584161841) (lf 9076861011850404134926) (lf 7584161841) (lf 7584161841))) (node (node (lf 100615985488007) (lf 1116999922052169780) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 8264961099116549947444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 138005219033192) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805189939383) (lf 9002947939163911618582) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15369281669) (lf 15033983072) (lf 15369281669) (lf 15369281669)) (node (lf 12819292335) (lf 9150666030031676768320) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 8781478916191355863048) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 7674737344151785357360) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 8264925058224903012382) (lf 25841409253391) (lf 25841409253391)) (node (lf 114362699792520) (lf 1130504670667014152) (lf 114362699792520) (lf 114362699792520)) (node (lf 139104127639725) (lf 666610817155891214) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86871016292486) (lf 112155286855696) (lf 86871016292486) (lf 86871016292486)) (node (lf 93089501971846011145191444) (lf 9298113870836938735660) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353741) (lf 1130511269750145062) (lf 132506252353741) (lf 132506252353741)) (node (lf 111830139851395719213236274) (lf 6789194534027151147028) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3825377289) (lf 1008911880586788928) (lf 3825377289) (lf 3825377289)) (node (lf 136902151184565) (lf 9298167918430513791028) (lf 136902151184565) (lf 136902151184565)) (node (lf 778333) (lf 5534662808028219293704) (lf 778333) (lf 778333)) (node (lf 8121147449) (lf 7674638258362913259556) (lf 8121147449) (lf 8121147449))) (node (node (lf 15503646887) (lf 819741997224149008) (lf 15503646887) (lf 15503646887)) (node (lf 680003) (lf 117661166649416) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 9076734907762302648328) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 891813888269008952) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 7010555477762724118670) (lf 7527172388865490616350) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939107644646129676) (lf 1130511268005314572) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298226494919463764140) (lf 7305649321597894688782) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10035389090457605750796) (lf 954852741804097566) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 6936804533563976614036) (lf 8855256906177794457646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 1130534360165761072) (lf 14430134419) (lf 14430134419)) (node (lf 136905641320629) (lf 9076861015148939018260) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10551960982613777399830) (lf 13422362691) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564843) (lf 12214452278) (lf 1564843) (lf 1564843)) (node (lf 1126021967398977738) (lf 9076464691784659927048) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 16712106168) (lf 882795693897973796) (lf 16712106168) (lf 16712106168))) (node (node (lf 101166882275492) (lf 864786790262095888) (lf 101166882275492) (lf 101166882275492)) (node (lf 125907571875973) (lf 9150548943038434689100) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 5534689831825006821388) (lf 16443547813) (lf 16443547813)) (node (lf 3211559) (lf 1062957271447568452) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 9076897092324469669996) (lf 1204363)) (node (lf 33538124849165) (lf 136347495546896) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035945575395639430) (lf 123159530176596) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820872) (lf 6789149493632830849036) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 24740152582155) (lf 3482023) (lf 24740152582155) (lf 24740152582155)) (node (lf 11216124835161333661712) (lf 123155906297886) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 61028331806791) (lf 1130537656418992142) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856913489) (lf 7674674275065304383502) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087049461892) (lf 900827139535339566) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 100617327796375) (lf 9150548926545760272430) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667543) (lf 1130533262130511942) (lf 7986667543) (lf 7986667543)) (node (lf 66528440148023) (lf 9076590800270807924758) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1466531) (lf 1080980471888609364) (lf 1466531) (lf 1466531)) (node (lf 16980091053) (lf 112163071557696) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 9076545756577952743432) (lf 6376054815) (lf 6376054815)) (node (lf 8389533793) (lf 9076680881059448520742) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 9463472261) (lf 9463472261)) (node (lf 6936768500368374268044) (lf 6420241643651337650206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047094345) (lf 138553498501216) (lf 7047094345) (lf 7047094345)) (node (lf 68726792478797) (lf 9002902897670079692812) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 25839664226315) (lf 3244417) (lf 25839664226315) (lf 25839664226315)) (node (lf 12148170899) (lf 100067101294636) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 1130517865746268182) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107185) (lf 7674521155976508391444) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 819742003734659206) (lf 900819991971561526) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 66524279136309) (lf 9150449850652492824628) (lf 66524279136309) (lf 66524279136309)) (node (lf 712789) (lf 1108015258960576620) (lf 712789) (lf 712789)) (node (lf 9150697582724241866934) (lf 1107967979624923158) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8412526040113556504708) (lf 16107462768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 136352327729216) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 7674728314962298044424) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 8707800048277673082928) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3440973) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169870) (lf 6715425577628246376478) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772262603) (lf 137997836943368) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 6124994650483552600078) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9346855575561) (lf 117653516083216) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025331) (lf 8855446056262632734764) (lf 134702591025331) (lf 134702591025331)) (node (lf 131956429430988) (lf 1130533259983028262) (lf 131956429430988) (lf 131956429430988)) (node (lf 16577880275) (lf 828743702276407316) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261038683465875464) (lf 1135012670153392192) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 499755) (lf 138550545711156) (lf 499755) (lf 499755)) (node (lf 1007691) (lf 7231763262812585050120) (lf 1007691) (lf 1007691)) (node (lf 66528306077753) (lf 9002803831672416895012) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8486322024707295297670) (lf 954849988058529808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 9298239987019668127816) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 9003074032256896827400) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 8781587028970692018232) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1140924423) (lf 3539291) (lf 1140924423) (lf 1140924423)) (node (lf 8781505959783715618958) (lf 9298059819944828796958) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871749) (lf 1130533258238197772) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030076637231) (lf 8781388847497343172622) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 82814444134824463330082835) (lf 1116999920575774750) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424645268) (lf 8855301942174068244526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7852433477) (lf 1130512370469748792) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028053) (lf 6789140491931134230550) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12819095703) (lf 1080976071694614604) (lf 12819095703) (lf 12819095703)) (node (lf 2056363) (lf 9150548930943806783542) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 7231799291609604079624) (lf 8389369941) (lf 8389369941)) (node (lf 1007723) (lf 8707755005684329529380) (lf 1007723) (lf 1007723))) (node (node (lf 101166882259080) (lf 11677319184) (lf 101166882259080) (lf 101166882259080)) (node (lf 8412634141899923931268) (lf 131955086458956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 9076464693983683182604) (lf 7449944167) (lf 7449944167)) (node (lf 3326247) (lf 8781587036667273412678) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548871) (lf 3522861) (lf 9076861042636729712710) (lf 548871)) (node (lf 15772000427) (lf 1008911876090232848) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821735768226848834) (lf 1117010363385823310) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927719) (lf 7674521151578461880332) (lf 7449927719) (lf 7449927719))) (node (node (lf 109960357789828) (lf 3309923) (lf 109960357789828) (lf 109960357789828)) (node (lf 62125695688749) (lf 954849988058923038) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960662733) (lf 1130485979371716622) (lf 130306960662733) (lf 130306960662733)) (node (lf 131957436268774) (lf 7305658328797149446158) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 109962840309806) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 1130534360702631992) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 9076536757075279380502) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1581215) (lf 13691805772) (lf 1581215) (lf 1581215)) (node (lf 4094074925) (lf 131953610063926) (lf 4094074925) (lf 4094074925)) (node (lf 1843421) (lf 8781325793804024987656) (lf 1843421) (lf 1843421)) (node (lf 8389566573) (lf 8707800041680603316260) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307602444) (lf 1117009263874179088) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436416071) (lf 138552693194836) (lf 5436416071) (lf 5436416071)) (node (lf 13282196226605860028488) (lf 7231952416195958210572) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 9887652990688889487364) (lf 3277175) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686383) (lf 136350046027806) (lf 16174686383) (lf 16174686383)) (node (lf 100948774286038799349235726) (lf 1130511268542185492) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194665) (lf 882783599270068238) (lf 7584194665) (lf 7584194665))) (node (node (lf 5838725143) (lf 11678277678) (lf 5838725143) (lf 5838725143)) (node (lf 135802505322647) (lf 9150666020136072118318) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116164759) (lf 1130533262801600592) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798700558169410289718) (lf 8707691947592964833302) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10773348927598900822020) (lf 14362001475) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592287) (lf 9150539929242110165056) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 792708308187611144) (lf 1843297) (lf 1843297)) (node (lf 8120967233) (lf 7231952435987167510576) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 8264916051025648255006) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 110514274869385) (lf 137997836312584) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792429613) (lf 5534689832924518449166) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 81604190059559036492267526) (lf 105564055535632) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8929043885775664726162) (lf 8855337969871575646252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192721) (lf 1130538756467507222) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367919390896) (lf 6493992585651732906004) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7896026205551422750854) (lf 12215148598) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120705081) (lf 9298077846437966217268) (lf 8120705081) (lf 8120705081)) (node (lf 794709) (lf 5460866824533992112136) (lf 794709) (lf 794709)) (node (lf 66528440393833) (lf 7305658340891777351716) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10847144912193109418018) (lf 16643981379) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575601) (lf 1008916274136858696) (lf 12953575601) (lf 12953575601)) (node (lf 1892547) (lf 7674737322161552801800) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 1107982273276084272) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 9597689991) (lf 9597689991)) (node (lf 131404458762415) (lf 8855256897381701435422) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928820162629) (lf 1130481581190922252) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 675618016410648590) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44533509398543) (lf 136352529055760) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702859493557) (lf 138550008840236) (lf 134702859493557) (lf 134702859493557)) (node (lf 5704933395) (lf 828759096714264624) (lf 5704933395) (lf 5704933395)) (node (lf 68727597867093) (lf 9076680871163843870740) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1810581) (lf 109956397858883) (lf 1810581) (lf 1810581)) (node (lf 1007659) (lf 900819986267308086) (lf 1007659) (lf 1007659)) (node (lf 2056413) (lf 9076437670186895654920) (lf 2056413) (lf 2056413)) (node (lf 8121032761) (lf 828752498369429540) (lf 8121032761) (lf 8121032761))) (node (node (lf 11879637129) (lf 864785690750451728) (lf 11879637129) (lf 11879637129)) (node (lf 97926681079912863791333380) (lf 1008918473160114252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 6493893502061884063756) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 9076870042139403075640) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 8781713142954398154832) (lf 1204357)) (node (lf 1417261) (lf 963880277192015888) (lf 1417261) (lf 1417261)) (node (lf 118210990497927) (lf 16107044942) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 6125057699778824273932) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 3228009) (lf 11476770955) (lf 11476770955)) (node (lf 35737416605713) (lf 1116979577060179998) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886822541) (lf 828740405016592398) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436235950) (lf 7305703364793423233038) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3556941843) (lf 1116987276527599660) (lf 3556941843) (lf 3556941843)) (node (lf 93696104730989123407855638) (lf 963865983540903982) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 138001863475268) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 7674593214670058078230) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15033958558) (lf 136350381572174) (lf 15033958558) (lf 15033958558)) (node (lf 12953559213) (lf 8265042170506912530496) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 7674584199774221926408) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703804) (lf 1071946878650482724) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 14362001424) (lf 130303739125901) (lf 130303739125901)) (node (lf 4899528713) (lf 136353804124246) (lf 4899528713) (lf 4899528713)) (node (lf 15906726091) (lf 8781478918390379118604) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835723) (lf 3219847) (lf 112711552835723) (lf 112711552835723)) (node (lf 132504104607917) (lf 8264925065921484406828) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434573) (lf 1130538756333289492) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194609) (lf 8781587005880947834894) (lf 7584194609) (lf 7584194609))) (node (node (lf 100615985488019) (lf 864790095440904244) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 136351119769646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 138004547862632) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775440055) (lf 7674737329858134196246) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15369347237) (lf 15033172003) (lf 15369347237) (lf 15369347237)) (node (lf 12953575607) (lf 9150593972437638709312) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 7305739390291907379208) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195139) (lf 9076626843361478115376) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (node (lf 26941189316623) (lf 7379481342685233922078) (lf 26941189316623) (lf 26941189316623)) (node (lf 936859236700815496) (lf 1130485978969063432) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057873101) (lf 6789068429939049660430) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 96217938911371) (lf 109964249595920) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638464533) (lf 1008900880974069804) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901350691461164236816) (lf 1130533259848810532) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1990771) (lf 7674584206371291693076) (lf 1990771) (lf 1990771))) (node (node (lf 3825393673) (lf 105564055650368) (lf 3825393673) (lf 3825393673)) (node (lf 136902151184567) (lf 116560312827956) (lf 136902151184567) (lf 136902151184567)) (node (lf 991329) (lf 7674476113383164837896) (lf 991329) (lf 991329)) (node (lf 991351) (lf 6789194542823244169252) (lf 991351) (lf 991351))) (node (node (lf 12282355879) (lf 16913031292) (lf 12282355879) (lf 12282355879)) (node (lf 565315) (lf 9150539933640156676168) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 936823496263729160) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 7674728341350577111096) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134610055) (lf 3293521) (lf 10134610055) (lf 10134610055)) (node (lf 105015105872015) (lf 8855301933377975222302) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 828739301008433164) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167084) (lf 6493992582353198022670) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 44533509398537) (lf 783715955963707422) (lf 44533509398537) (lf 44533509398537)) (node (lf 103915996881045) (lf 7379517380278345973806) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309199059) (lf 1130517867491098672) (lf 16309199059) (lf 16309199059)) (node (lf 112434528969722038816768052) (lf 1062930883168501780) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1302559) (lf 1117002671837872200) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 9298077847537477845046) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 7674512142180183867400) (lf 1728715) (lf 1728715)) (node (lf 136905708437688) (lf 9076626836764408348708) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12416491657) (lf 1080958476085461008) (lf 12416491657) (lf 12416491657)) (node (lf 112713432342661) (lf 8855392030659290234956) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 639588119879991308) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 8707755023276515573828) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 1108015258624950376) (lf 1204359)) (node (lf 26941055082509) (lf 13422362640) (lf 26941055082509) (lf 26941055082509)) (node (lf 963880284776317062) (lf 9150548947436481200212) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781927) (lf 7305649320498383061004) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3309933) (lf 13624500363) (lf 13624500363)) (node (lf 11216124835161333678124) (lf 8855401012569777553438) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8707854109071898132620) (lf 137998239596558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211053) (lf 8781442890692871716878) (lf 7584211053) (lf 7584211053))) (node (node (lf 12147925125) (lf 864786796906020910) (lf 12147925125) (lf 12147925125)) (node (lf 135802505339063) (lf 11677581358) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 1130538759554515012) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 792716004769005590) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1351843) (lf 639043) (lf 1351843) (lf 1351843)) (node (lf 1548469) (lf 7822338327135587500096) (lf 1548469) (lf 1548469)) (node (lf 6510338127) (lf 7305658325498614562824) (lf 6510338127) (lf 6510338127)) (node (lf 8389599345) (lf 7231916401692590342182) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884133) (lf 1135043453861691408) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047028805) (lf 131956428636256) (lf 7047028805) (lf 7047028805)) (node (lf 15772246187) (lf 9076680866765797359628) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758734477) (lf 3441021) (lf 13758734477) (lf 13758734477)) (node (lf 3691421747) (lf 9297969755648862617644) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192783) (lf 1130504671606538262) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 6493929535256949604372) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118208171532423) (lf 12080930868) (lf 118208171532423) (lf 118208171532423)) (node (lf 1515577) (lf 9150404814656219037748) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 1130534364192292972) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1117028513516142806) (lf 9076734915458884042774) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 99517413499013) (lf 1117024659922944112) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 9298239982621621616704) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 9002839845076273135624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 891809490222497840) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 8855220868584682405918) (lf 61026049810471) (lf 61026049810471)) (node (lf 114362699776136) (lf 1130511267736879112) (lf 114362699776136) (lf 114362699776136)) (node (lf 130307900154029) (lf 8707529813608332689422) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95667109314694) (lf 10939383824) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025198314593337380) (lf 116559775957036) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353737) (lf 1130512369261789222) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577896691) (lf 7305703368091958116372) (lf 16577896691) (lf 16577896691))) (node (node (lf 172041) (lf 1080969474624847936) (lf 172041) (lf 172041)) (node (lf 16711622837) (lf 123157382692916) (lf 16711622837) (lf 16711622837)) (node (lf 1007709) (lf 6051171642093026263048) (lf 1007709) (lf 1007709)) (node (lf 8121131113) (lf 792723701350400036) (lf 8121131113) (lf 8121131113))) (node (node (lf 100617059360903) (lf 864777994168942608) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 9150593976835685220424) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1062924286098735112) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 9076689898154307928120) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715651750) (lf 7896107270340352737310) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082885) (lf 1130512367516958732) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007367613317292) (lf 7674584203072756809742) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10035389090457605750792) (lf 963857187447791646) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9002857885867424759972) (lf 100067235512366) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309182611) (lf 1130537658700693552) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576213) (lf 9076897043945958047764) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960982613777399822) (lf 13423370312) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056383) (lf 116560447045686) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 6124994647185017716744) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 8781532974780047196196) (lf 2056315) (lf 2056315))) (node (node (lf 96768164659336) (lf 1008901980485435408) (lf 96768164659336) (lf 96768164659336)) (node (lf 125908377247941) (lf 117661435084876) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 6051198665889813790732) (lf 15369543845) (lf 15369543845)) (node (lf 3227943) (lf 1107993268392362052) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335435) (lf 3424565) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 138546787237904) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 9150666041026793046100) (lf 1646665) (lf 1646665)) (node (lf 13282196226605860044900) (lf 6789194529629104635916) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 42332338626571) (lf 3424627) (lf 42332338626571) (lf 42332338626571)) (node (lf 11879702701) (lf 9150666011339979096094) (lf 11879702701) (lf 11879702701)) (node (lf 44535523106831) (lf 1130538755930636302) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856913457) (lf 828740403741523982) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 95668451000366) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 117659421818926) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003847) (lf 1130534361642156102) (lf 65426781003847) (lf 65426781003847)) (node (lf 13798705064518622167094) (lf 7231952421693516349462) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 1351717) (lf 14228414548) (lf 1351717) (lf 1351717)) (node (lf 2072765) (lf 1008911876090347584) (lf 2072765) (lf 2072765)) (node (lf 6375989279) (lf 6789194527430081380360) (lf 6375989279) (lf 6375989279)) (node (lf 8389533761) (lf 7674737338654227218470) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486564) (lf 6641602572536254922782) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436416009) (lf 9298276037806919712880) (lf 5436416009) (lf 5436416009)) (node (lf 68726792478765) (lf 9076689873965052117004) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 25840603766799) (lf 107212987154448) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308936883) (lf 8265006130714777223212) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 137998776467478) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507191877809) (lf 675621314945531924) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963857191810515078) (lf 100066497511478) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543159) (lf 105565196386356) (lf 4362543159) (lf 4362543159)) (node (lf 6510272585) (lf 1130537662861443182) (lf 6510272585) (lf 6510272585)) (node (lf 1117028512710705334) (lf 9076861016248450646038) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1368103) (lf 16107044931) (lf 1368103) (lf 1368103)) (node (lf 4362592305) (lf 138551351017536) (lf 4362592305) (lf 4362592305)) (node (lf 1876163) (lf 882780300735184904) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 8781587024572645507120) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 4764852231) (lf 4764852231)) (node (lf 97318524510351) (lf 98966650126366) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 1130533257969762312) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 6493929531958414721038) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 26939175854093) (lf 123156241842192) (lf 26939175854093) (lf 26939175854093)) (node (lf 99517816152213) (lf 123156845821996) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080987069898653896) (lf 1130534359494672422) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16577880243) (lf 8781478922788425629716) (lf 16577880243) (lf 16577880243))) (node (node (lf 253979) (lf 12886237248) (lf 253979) (lf 253979)) (node (lf 516147) (lf 8265006136212335362102) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 7305550239107557474312) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121131065) (lf 9076590807967389319204) (lf 8121131065) (lf 8121131065))) (node (node (lf 11879637157) (lf 963857187447488528) (lf 11879637157) (lf 11879637157)) (node (lf 1613893) (lf 131954818023496) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 9076861008551869251592) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 9076734934150581715000) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4899086345) (lf 3318163) (lf 4899086345) (lf 4899086345)) (node (lf 8781505959233624260750) (lf 109961766567966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 1130534357749841932) (lf 112713566560397) (lf 112713566560397)) (node (lf 61029808201775) (lf 9002749776382260445198) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 10134659219) (lf 1134996726899245086) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 9150449847353957941294) (lf 1499191) (lf 1499191)) (node (lf 5704818709) (lf 1130517868027969592) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028021) (lf 7231862349700968775702) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14966579351) (lf 1080976073842098252) (lf 14966579351) (lf 14966579351)) (node (lf 1126004373065187498) (lf 117659958689846) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8389369933) (lf 7305586267904576503816) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 8781541981979301953572) (lf 2072827) (lf 2072827))) (node (node (lf 1400875) (lf 12080021520) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 136353133035596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 6051207673089068548108) (lf 7986815079) (lf 7986815079)) (node (lf 3375405) (lf 9002947965552190685254) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 1062963868517335120) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 1080969471201902608) (lf 11745452171) (lf 11745452171)) (node (lf 98531217785703672605851654) (lf 14362001486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 675616916899020812) (lf 7986798663) (lf 7986798663))) (node (node (lf 1138699) (lf 3342691) (lf 1138699) (lf 1138699)) (node (lf 35737416622097) (lf 963857187447881758) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306155323533) (lf 1130494775464869902) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080995317913796782) (lf 7674593210272011567118) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161436819) (lf 918841537910636588) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 8265060175009817395246) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319253) (lf 1130537659237564472) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461493) (lf 6494001593950499291158) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1843359) (lf 116559171977294) (lf 1843359) (lf 1843359)) (node (lf 8389107765) (lf 136351656640566) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 9002686722688942260232) (lf 14832804045) (lf 14832804045)) (node (lf 114852565098911132447113276) (lf 8781587017975575740452) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1089541) (lf 3473719) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 14227767312) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874311) (lf 9150593984532266614870) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 7305739392490930634764) (lf 1925227) (lf 1925227))) (node (node (lf 9887797105876965343236) (lf 3342711) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132504104607919) (lf 138549069316126) (lf 132504104607919) (lf 132504104607919)) (node (lf 100949364644900102929465358) (lf 1130512368053829652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 7674737325460087685134) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838921751) (lf 11677491246) (lf 5838921751) (lf 5838921751)) (node (lf 135801968320663) (lf 9298239972726016966702) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 1130534362313244752) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775538391) (lf 9076626829067826954262) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 88255274414894044026257412) (lf 1080987063388209219) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 116561118134336) (lf 4228309039) (lf 4228309039)) (node (lf 794705) (lf 8707655911099364409352) (lf 794705) (lf 794705)) (node (lf 7584096321) (lf 7305739412282139934768) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 8855211861385427648542) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 1130480481410842632) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792233005) (lf 6051198666989325418510) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81605370651179753903570950) (lf 107215269134352) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1482805) (lf 109962706092076) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298487368) (lf 1130500274499485732) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1085498367919390896) (lf 6789140490831622602772) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1543675913) (lf 12214362166) (lf 1543675913) (lf 1543675913)) (node (lf 12416639157) (lf 112162266251316) (lf 12416639157) (lf 12416639157)) (node (lf 696393) (lf 5534653800828964536328) (lf 696393) (lf 696393)) (node (lf 8121147509) (lf 7674593222366639472676) (lf 8121147509) (lf 8121147509))) (node (node (lf 10847144907794593103878) (lf 16644595832) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953559225) (lf 1080973869248528456) (lf 12953559225) (lf 12953559225)) (node (lf 1892515) (lf 891787499989942280) (lf 1892515) (lf 1892515)) (node (lf 3162383) (lf 8781713125362212110384) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3539279) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221903) (lf 9150404802561591132190) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 1130485979237498892) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 8781325797102559870990) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 26939175837705) (lf 1335312) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973625493) (lf 8264952088618760306734) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718232147) (lf 1130504673351368752) (lf 7718232147) (lf 7718232147)) (node (lf 68727597867061) (lf 7674737328758622568468) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1548429) (lf 963880284506996808) (lf 1548429) (lf 1548429)) (node (lf 94905178124558540946620442) (lf 8265042165009354391606) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 5534689829625983565832) (lf 1827027) (lf 1827027)) (node (lf 136905775554745) (lf 8707691955289546227748) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416508041) (lf 900814488306286608) (lf 12416508041) (lf 12416508041)) (node (lf 97926681115941660810297348) (lf 1080976068271784012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 7231763265011608305676) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 9076897063737167347768) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 9076861048134287851600) (lf 1335429)) (node (lf 26941055131685) (lf 1008916274136809488) (lf 26941055131685) (lf 26941055131685)) (node (lf 127007083520135) (lf 16643981390) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040911047) (lf 6493992581253686394892) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3260777) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446957) (lf 10603839518) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898132676) (lf 1130504671069667342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344877742) (lf 7674638246268285353998) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5704687637) (lf 1116999921515298860) (lf 5704687637) (lf 5704687637)) (node (lf 101717107957911) (lf 1008901980485697582) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364932) (lf 1130533261996294212) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618382004) (lf 6789194535126662774806) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 303139) (lf 136352529055822) (lf 303139) (lf 303139)) (node (lf 1581245) (lf 9150485886046581620800) (lf 1581245) (lf 1581245)) (node (lf 1810637) (lf 8707601867903835865096) (lf 1810637) (lf 1810637)) (node (lf 1139548161054572732) (lf 1098968476817358884) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630585349) (lf 3473723) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 1117015860944044048) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 138552827412566) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 9076626823570268815372) (lf 15906726059) (lf 15906726059))) (node (node (lf 11610988677) (lf 3375485) (lf 11610988677) (lf 11610988677)) (node (lf 16174817457) (lf 8855220876281263800364) (lf 16174817457) (lf 16174817457)) (node (lf 44535523155985) (lf 1130494776001740822) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722499121) (lf 9002947934765865107470) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118208171532435) (lf 1008905283517022260) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 138550143057966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951430) (lf 138004682096744) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775308983) (lf 891795196571336726) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12148056197) (lf 15033720928) (lf 12148056197) (lf 12148056197)) (node (lf 12953575599) (lf 9298167925027583557696) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 7674674271766769500168) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 7305793455477668479024) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 61026184060967) (lf 7822203200455068467230) (lf 61026184060967) (lf 61026184060967)) (node (lf 936859236700815496) (lf 1130494775062216712) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057873069) (lf 7305577264003856629774) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96217938911367) (lf 112155286593552) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864357) (lf 11543363628) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 1130500274633703462) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986913395) (lf 738671709728833556) (lf 7986913395) (lf 7986913395))) (node (node (lf 188425) (lf 954868685058244672) (lf 188425) (lf 188425)) (node (lf 16711622839) (lf 117659824472116) (lf 16711622839) (lf 16711622839)) (node (lf 991305) (lf 9076428662987640897544) (lf 991305) (lf 991305)) (node (lf 8121147497) (lf 7231916400593078714404) (lf 8121147497) (lf 8121147497))) (node (node (lf 11745419399) (lf 774706000279355408) (lf 11745419399) (lf 11745419399)) (node (lf 581699) (lf 116561655005256) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 8707800026287440527368) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 882806689014251576) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208351879) (lf 3162451) (lf 11208351879) (lf 11208351879)) (node (lf 131404458746023) (lf 9150449838557864919070) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344237589254090412032012) (lf 828739305504964620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855504637150434525356) (lf 6789140487533087719438) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10035244958226898321416) (lf 864780749256523806) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702859460757) (lf 7896026214343152943150) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295916691) (lf 138000521297968) (lf 14295916691) (lf 14295916691)) (node (lf 139104933028083) (lf 1098959680724336660) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10551816850382935736334) (lf 13422362659) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056381) (lf 963870381587415094) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 8707529810309797806088) (lf 2056403) (lf 2056403)) (node (lf 136905708437688) (lf 7305793448880598712356) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12416589961) (lf 11543085072) (lf 12416589961) (lf 12416589961)) (node (lf 125908377215173) (lf 116561923440716) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 9002650696090946486284) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 9076689904751377694788) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3309873) (lf 1108019656671527016) (lf 1335431)) (node (lf 59926672416805) (lf 13690830864) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035937878814244998) (lf 117661971955796) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 7674584201973245181964) (lf 15503777959) (lf 15503777959))) (node (node (lf 909820592747806859) (lf 3162479) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11216124826914795126800) (lf 9150548917749667250206) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8707854107422429315212) (lf 1130533258372415502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946225) (lf 9076590795872761413646) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14295408773) (lf 878307492130979886) (lf 14295408773) (lf 14295408773)) (node (lf 101717107859607) (lf 8855392014166615818286) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986667591) (lf 1130517868967493702) (lf 7986667591) (lf 7986667591)) (node (lf 2023543) (lf 8707655918795945803798) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 1597518) (lf 1368227) (lf 1368227)) (node (lf 16980091061) (lf 8265060184905422045248) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 747672311913824264) (lf 6510338079) (lf 6510338079)) (node (lf 8389599329) (lf 792724800862027814) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 16643981328) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899512329) (lf 9298276029010826690656) (lf 4899512329) (lf 4899512329)) (node (lf 9224444023324234301610) (lf 7674737324360576057356) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 3473789) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7717969971) (lf 98967589650476) (lf 7717969971) (lf 7717969971)) (node (lf 53331750412305) (lf 1130511268676403222) (lf 53331750412305) (lf 53331750412305)) (node (lf 7583965233) (lf 6789077440436839301140) (lf 7583965233) (lf 7583965233))) (node (node (lf 118209782210711) (lf 13087703092) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558581) (lf 100067638165556) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553853078) (lf 1130537662727225452) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1117028513516142774) (lf 1062931982680129558) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 125906229502117) (lf 1117024662070427760) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 131954281152576) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 9076626821371245559816) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 9076689893756261417008) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 3375437) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 9150368773764572102686) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 1130512367248523272) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 8781316789903305113614) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95668115988618) (lf 13086867472) (lf 95668115988618) (lf 95668115988618)) (node (lf 93091568025198314593337364) (lf 9150548925446248644652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734856) (lf 1130517866820010022) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662547) (lf 7674638249566820237332) (lf 16443662547) (lf 16443662547))) (node (node (lf 466965) (lf 1080969471201927232) (lf 466965) (lf 466965)) (node (lf 16711688377) (lf 131953475846196) (lf 16711688377) (lf 16711688377)) (node (lf 778315) (lf 6493893499862860808200) (lf 778315) (lf 778315)) (node (lf 991349) (lf 8707655926492527198244) (lf 991349) (lf 991349))) (node (node (lf 127005875364007) (lf 900806791724777488) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 123158724870216) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1071931485487693832) (lf 7315726437) (lf 7315726437)) (node (lf 3522835) (lf 936849884542795832) (lf 3522835) (lf 3522835)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 13356032135) (lf 13356032135)) (node (lf 8781442908838841073806) (lf 8265042151815214858270) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323595) (lf 1130517865075179532) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 738668411193950222) (lf 1957999) (lf 1957999))) (node (node (lf 10035389090457605734408) (lf 1080971123556745246) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9002857885867424759956) (lf 864786791201767470) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 1130538758212337712) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576181) (lf 6125057705276382412822) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86441664369572064459407374) (lf 112161125417036) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466539) (lf 8265105215404137693238) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 6493929528659879837704) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 7674737337554715590692) (lf 1024123) (lf 1024123))) (node (node (lf 101166211170440) (lf 1080959575597105168) (lf 101166211170440) (lf 101166211170440)) (node (lf 8412670172896167502018) (lf 9298167931624653324364) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099008066820014244) (lf 7305577262904345001996) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3260711) (lf 9076861041537218084932) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597579) (lf 3522869) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 638992) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 4899528773) (lf 131955623329876) (lf 4899528773) (lf 4899528773)) (node (lf 13282160193960349040712) (lf 7305703363693911605260) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 24740152582149) (lf 3277173) (lf 24740152582149) (lf 24740152582149)) (node (lf 106114751783085) (lf 9298239963929923944478) (lf 106114751783085) (lf 106114751783085)) (node (lf 61028331806735) (lf 1130485979774369812) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584211025) (lf 8707691943194918322190) (lf 7584211025) (lf 7584211025))) (node (node (lf 2080563219) (lf 1008901984982138926) (lf 2080563219) (lf 2080563219)) (node (lf 135801968418967) (lf 8855446057362144362542) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 1130537660177088582) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798705064518622036022) (lf 7305739397988488773654) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 55528894341157) (lf 14227767363) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 1080969471202017344) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 7231916385199915925512) (lf 15101321431) (lf 15101321431)) (node (lf 8389402689) (lf 8781587019075087368230) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 8707655931444491223180) (lf 7084324430306089467934) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874249) (lf 136355548954736) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930637) (lf 9076734909961325903884) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43432789811215) (lf 94568939094032) (lf 43432789811215) (lf 43432789811215)) (node (lf 12282388627) (lf 8855301941074556616748) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418129) (lf 1130533258909286422) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057660081) (lf 8707538824106122330132) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963870386419851410) (lf 1008906383028650038) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8120639543) (lf 900818886755680308) (lf 8120639543) (lf 8120639543)) (node (lf 794711) (lf 1130538762373087342) (lf 794711) (lf 794711)) (node (lf 1112522164304265398) (lf 6494001601647080685604) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 30239724199943) (lf 16107724912) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362543153) (lf 918844280381472840) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 8707745983091911983112) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 9076734929752535203888) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3490125) (lf 2617434119) (lf 2617434119)) (node (lf 131403519221931) (lf 7084369466302363254814) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772246155) (lf 1130534357481406472) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091565) (lf 6789077437138304417806) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44531361898509) (lf 131952334995472) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573477) (lf 9150666019036560490540) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 1130537658029604902) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 9002839851673342902292) (lf 16309182643) (lf 16309182643))) (node (node (lf 221203) (lf 12885450816) (lf 221203) (lf 221203)) (node (lf 516139) (lf 8855301946572114755638) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 7674485120582419595272) (lf 1827037) (lf 1827037)) (node (lf 991337) (lf 7231952429390097743908) (lf 991337) (lf 991337))) (node (node (lf 12416508069) (lf 1116979577059786768) (lf 12416508069) (lf 12416508069)) (node (lf 55531042086981) (lf 9298276015816687157320) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 5460875833932270125068) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 1098979471933636664) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450033) (lf 8265060166213724373022) (lf 1450033) (lf 1450033)) (node (lf 130305886871693) (lf 1130537656284774412) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503521126143666995246) (lf 9076536752677232869390) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12013707411) (lf 10940039198) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 9298023799943902789678) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433429) (lf 101163324997688) (lf 7852433429) (lf 7852433429)) (node (lf 136905641205973) (lf 7305649325995941199894) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12819095695) (lf 1117004870861127756) (lf 12819095695) (lf 12819095695)) (node (lf 4362575925) (lf 9150593966940080570422) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 7674521149379438624776) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 9002902910864219226148) (lf 2056435) (lf 2056435))) (node (node (lf 3154485291) (lf 900819985864507408) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172895966150788) (lf 138552156323916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 6493929530858903093260) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 9076734941847163109446) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 1106053) (lf 3408175) (lf 1071971067906293840) (lf 1106053)) (node (lf 15772016811) (lf 12885426192) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 15033172046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 9002686724887965515788) (lf 7986798631) (lf 7986798631))) (node (node (lf 1006739467) (lf 3178857) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446959) (lf 1008893184392675358) (lf 62126769446959) (lf 62126769446959)) (node (lf 130306960629957) (lf 792711607997562894) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080995317913796782) (lf 6789194530728616263694) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 945853788350218387) (lf 1008900885470511148) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93694038668630720082395158) (lf 112161863598126) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 1130538758749208632) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 7231871356900223533078) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15101075615) (lf 117653516173379) (lf 15101075615) (lf 15101075615)) (node (lf 8389107757) (lf 138550679928886) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 9076473698983914684424) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527037) (lf 9002947946860493013028) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 130304007577771) (lf 1008923970718318608) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120453641) (lf 123159664394326) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 7674674273965792755724) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988683) (lf 3449251) (lf 11610988683) (lf 11610988683)) (node (lf 12953460909) (lf 7084333445201925619756) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 137998642249748) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 891790798524825614) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47832446984211) (lf 13087653934) (lf 47832446984211) (lf 47832446984211)) (node (lf 7010591510958326464662) (lf 131953073193006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 1130537660848177232) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775538359) (lf 7674728322658879438870) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12148121765) (lf 1117015863829921888) (lf 12148121765) (lf 12148121765)) (node (lf 4228309023) (lf 117660629778496) (lf 4228309023) (lf 4228309023)) (node (lf 15101321425) (lf 9002803816279254106120) (lf 15101321425) (lf 15101321425)) (node (lf 1729448235124916288) (lf 7674674293757002055728) (lf 1729448235124916288) (lf 1729448235124916288)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 11074183301) (lf 11074183301)) (node (lf 26941189349415) (lf 94568603549726) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455598217) (lf 1130481580922486792) (lf 114912455598217) (lf 114912455598217)) (node (lf 110016382146554406048989228) (lf 6124985643284297842702) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81605370723237347941498886) (lf 109962102112272) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339638579237) (lf 7822338316140471222316) (lf 31339638579237) (lf 31339638579237)) (node (lf 101553901283135817486237712) (lf 1130512369127571492) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507124760752) (lf 7231862348601457147924) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3825393685) (lf 13087719478) (lf 3825393685) (lf 3825393685)) (node (lf 136901614297269) (lf 1008905279020580916) (lf 136901614297269) (lf 136901614297269)) (node (lf 991317) (lf 6493884492663606050824) (lf 991317) (lf 991317)) (node (lf 66528440393785) (lf 747687705076613156) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10847144912192639614982) (lf 16912769148) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953526449) (lf 13422411848) (lf 12953526449) (lf 12953526449)) (node (lf 1990891) (lf 8707754990291166740488) (lf 1990891) (lf 1990891)) (node (lf 3211535) (lf 9076861030542101807152) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208302727) (lf 3178833) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 100066161770526) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 1130494775330652172) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 9076473702282449567758) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361882121) (lf 548880) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 98967723868206) (lf 134702591025317) (lf 134702591025317)) (node (lf 102158438002440724053245970) (lf 1130511270421233712) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305913909) (lf 891794097059708948) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1810573) (lf 1080973872671359048) (lf 1810573) (lf 1810573)) (node (lf 1564861) (lf 109963377180726) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 6493920521460625080328) (lf 1827019) (lf 1827019)) (node (lf 16712122612) (lf 8781478931584518651940) (lf 16712122612) (lf 16712122612))) (node (node (lf 12416589989) (lf 954857684640038928) (lf 12416589989) (lf 12416589989)) (node (lf 117111747322053) (lf 13690847308) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 7305550241306580729868) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 7674737355146901635140) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 1071986461069115496) (lf 1597573)) (node (lf 24741897609229) (lf 1080973869248479248) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023044231) (lf 16912449614) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911015) (lf 6789140486433576091660) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672337) (lf 116558836432926) (lf 62125695672337) (lf 62125695672337)) (node (lf 8117504253868195217548) (lf 1130511268139532302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 792711606722494478) (lf 1974385) (lf 1974385))) (node (node (lf 12147925139) (lf 11544059948) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669491) (lf 1080959575597367342) (lf 135802102669491) (lf 135802102669491)) (node (lf 990909030104334484) (lf 1130534361507938372) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150688575524852891828) (lf 7305703369191469744150) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 319523) (lf 138549404860494) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 109964048269376) (lf 16980123837) (lf 16980123837)) (node (lf 2072797) (lf 9076536749378697986056) (lf 2072797) (lf 2072797)) (node (lf 1139548160517701820) (lf 1107975676206317604) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 15033171984) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416069) (lf 9150666047623862812768) (lf 5436416069) (lf 5436416069)) (node (lf 16040943819) (lf 7305793435686459179020) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758472325) (lf 3391869) (lf 13758472325) (lf 13758472325)) (node (lf 1080969475564880044) (lf 95669054717996) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843434569) (lf 792716006044074006) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584161873) (lf 9076734911060837531662) (lf 7584161873) (lf 7584161873))) (node (node (lf 118209782145171) (lf 1080971125033140276) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 7084369478396991160372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 138005084799080) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135805995245751) (lf 936831192845123606) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15369412773) (lf 15033172035) (lf 15369412773) (lf 15369412773)) (node (lf 12953575583) (lf 123158187999296) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 828737105206640648) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 882802290967740464) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3260743) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 7895990176750040891422) (lf 61026184060943) (lf 61026184060943)) (node (lf 110514207752328) (lf 1130500272620437512) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127639757) (lf 7674512145478718750734) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 783713206178758790) (lf 112161125400592) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987297813) (lf 8855392013067104190508) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178579145) (lf 1130504672680280102) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986896947) (lf 9076536755975767752724) (lf 7986896947) (lf 7986896947))) (node (node (lf 466967) (lf 963875884313002048) (lf 466967) (lf 466967)) (node (lf 12953526453) (lf 9150593965840568942644) (lf 12953526453) (lf 12953526453)) (node (lf 12691900407449786155080) (lf 5460875831733246869512) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 66528440295481) (lf 7305703376888051138596) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15503581351) (lf 783713199668314128) (lf 15503581351) (lf 15503581351)) (node (lf 614467) (lf 9150548940839411433544) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 8781587002582412951560) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 9076680890955053170744) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3277145) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 105563719991326) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 1130504670935449612) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368015970476) (lf 7231862345302922264590) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10035389073414974177288) (lf 918821190502998046) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322458773) (lf 8264961095818015064110) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 1130533260654116912) (lf 16309215443) (lf 16309215443)) (node (lf 136905641320661) (lf 1107966880113295380) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10551960965571011592206) (lf 13423108168) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564851) (lf 1008906378532208694) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 8781316786604770230280) (lf 2056395) (lf 2056395)) (node (lf 16712122552) (lf 7674728330355460833316) (lf 16712122552) (lf 16712122552))) (node (node (lf 828759099600830600) (lf 819750793317302288) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117111478853765) (lf 8855401037858544992332) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 9076437672385918910476) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 936856481612562500) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 9076870070726705397868) (lf 1597575)) (node (lf 59926672416781) (lf 117653516173328) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 9150593983432754987092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720617126) (lf 738667311682322444) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678096) (lf 117658348077086) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8707854109071898083468) (lf 1130534357884059662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211049) (lf 7305739393590442262542) (lf 7584211049) (lf 7584211049))) (node (node (lf 14295670933) (lf 900815593925050414) (lf 14295670933) (lf 14295670933)) (node (lf 135802102669463) (lf 116559910174766) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839052823) (lf 138001997692998) (lf 5839052823) (lf 5839052823)) (node (lf 66528440377399) (lf 9002803823975835500566) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1400995) (lf 1080980469741125716) (lf 1400995) (lf 1400995)) (node (lf 1548461) (lf 9150503900445091135552) (lf 1548461) (lf 1548461)) (node (lf 6376054863) (lf 8707610875103090622472) (lf 6376054863) (lf 6376054863)) (node (lf 8389599297) (lf 9076626837863919976486) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884109) (lf 16912449552) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729259970569) (lf 136354475212896) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 891789699013197836) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 8264961094718503436332) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434513) (lf 1130512368188047382) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107217) (lf 7305586274501646270484) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118209782145159) (lf 864791194952532022) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655861) (lf 8265006135112823734324) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 1108015258624950299) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1117028513516011702) (lf 1071939182069088278) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 125906229436549) (lf 1135039058432458864) (lf 125906229436549) (lf 125906229436549)) (node (lf 864796144030826654) (lf 9298276011418640646208) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925349) (lf 7305793433487435923464) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 936845486496284720) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 3391821) (lf 1543626759) (lf 1543626759)) (node (lf 91276186993368266130636814) (lf 95668115193886) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5302231115) (lf 1130517864806744072) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823949) (lf 6051207674188580175886) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95668115988614) (lf 116559171977232) (lf 95668115988614) (lf 95668115988614)) (node (lf 101716973740181) (lf 117659287601196) (lf 101716973740181) (lf 101716973740181)) (node (lf 131955422757064) (lf 137999850209318) (lf 131955422757064) (lf 131955422757064)) (node (lf 16443662515) (lf 7231952420594004721684) (lf 16443662515) (lf 16443662515))) (node (node (lf 466953) (lf 1116998271643877440) (lf 466953) (lf 466953)) (node (lf 1116998273120780468) (lf 136351522422836) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1007711) (lf 6789041405042750504968) (lf 1007711) (lf 1007711)) (node (lf 8121131113) (lf 8781442902787499622436) (lf 8121131113) (lf 8121131113))) (node (node (lf 127005338427527) (lf 918821190502694928) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663171) (lf 9150666034429723279432) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1107960283043528712) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 8707800052675719594040) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3473755) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715651726) (lf 8855337962174994251806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082829) (lf 137998105378828) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856700463) (lf 8707601871202370748430) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1204243) (lf 1116982328389730334) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 8265006131814288850990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 1130511270958104632) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 6493992586751244533782) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10671546511) (lf 112155421147203) (lf 10671546511) (lf 10671546511)) (node (lf 2056371) (lf 8855401025763917086774) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 6789077433839769534472) (lf 6241820749) (lf 6241820749)) (node (lf 1007731) (lf 891802893152731172) (lf 1007731) (lf 1007731))) (node (node (lf 101166882275464) (lf 1116988373152940048) (lf 101166882275464) (lf 101166882275464)) (node (lf 7822338331541218279556) (lf 123158993305676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 7674512144379207122956) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 936857581124190278) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 90673421184014633310388236) (lf 963886874261880848) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259987013) (lf 9298276022413756923988) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004680) (lf 7674638245168773726220) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42332338626565) (lf 3162487) (lf 42332338626565) (lf 42332338626565)) (node (lf 132503030849709) (lf 131951999451166) (lf 132503030849709) (lf 132503030849709)) (node (lf 61028197556295) (lf 1130494775867523092) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584210993) (lf 8781478919489890746382) (lf 7584210993) (lf 7584210993))) (node (node (lf 2080563207) (lf 1080971124630487086) (lf 2080563207) (lf 2080563207)) (node (lf 105015642742935) (lf 9298167915131978907694) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 1130538759688732742) (lf 135804116164807) (lf 135804116164807)) (node (lf 113038991888536552793096246) (lf 7674674279463350894614) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10773348927599370608674) (lf 14228676692) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592311) (lf 12885540928) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 7305703361494888349704) (lf 15101321375) (lf 15101321375)) (node (lf 8121098337) (lf 1062940778773151782) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486540) (lf 7379472335485979164702) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047028745) (lf 138554572243056) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930605) (lf 1107962482066784268) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43433863553039) (lf 107213926793232) (lf 43433863553039) (lf 43433863553039)) (node (lf 16308953267) (lf 9150449846254446313516) (lf 16308953267) (lf 16308953267)) (node (lf 53331750363153) (lf 1130534358420930582) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507124990160) (lf 9002686729286012026900) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 963870385950048390) (lf 1116992774085738550) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543157) (lf 8265042163909842763828) (lf 4362543157) (lf 4362543157)) (node (lf 712777) (lf 1130538762775740532) (lf 712777) (lf 712777)) (node (lf 2039929) (lf 6789149506826970382372) (lf 2039929) (lf 2039929))) (node (node (lf 56628540203047) (lf 1135043456478969976) (lf 56628540203047) (lf 56628540203047)) (node (lf 11806208975238779568176) (lf 112163608428616) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 8781532959386884407304) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 1062946276331290672) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3539277) (lf 4764917767) (lf 4764917767)) (node (lf 97318524477583) (lf 819741998834958366) (lf 97318524477583) (lf 97318524477583)) (node (lf 1053954476615417994) (lf 1130537656016338952) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057627309) (lf 7305586271203111387150) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 26939175854089) (lf 131954482479120) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573461) (lf 131952938975276) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 1130538757541249062) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 7305793440084505690132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220749) (lf 13087801408) (lf 1220749) (lf 1220749)) (node (lf 417835) (lf 9150449851752004452406) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 639585920856735752) (lf 1810643) (lf 1810643)) (node (lf 8121032761) (lf 7305739405685070168100) (lf 8121032761) (lf 8121032761))) (node (node (lf 11208532105) (lf 10603446288) (lf 11208532105) (lf 11208532105)) (node (lf 46734412128261) (lf 136352864600136) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 5534662810227242549260) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 1107986671322595384) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13490004103) (lf 3195235) (lf 13490004103) (lf 13490004103)) (node (lf 35737416622125) (lf 9298077834343338311710) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323589) (lf 1130538755796418572) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090799) (lf 6494001589552452780046) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 10603749406) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 105564793733166) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 138001058168888) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205941) (lf 7674584207470803320854) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14966579343) (lf 13691543628) (lf 14966579343) (lf 14966579343)) (node (lf 4362575917) (lf 9298167919530025418806) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 675614717875765256) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 9076689887159191650340) (lf 2056427) (lf 2056427))) (node (node (lf 11745468587) (lf 12214255632) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 1080980466318344270) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 6789077436038792790028) (lf 7047274535) (lf 7047274535)) (node (lf 3457325) (lf 1062958370959196230) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p34748 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122423d85708a3f147c2b8511782ee445a8cfc24501a546760bf80d0a33711e42b8519980aa45d2190c6d706f50c6e18d832106f5465e0bb9122a32b01f40a9914d02be3b2a43fc8ab10fe16ca8c9c8a9113d464628582e90e1d463e04480d2a31b063c029910b8c0e442a8c5c6290cd946261e5802d07c9461e289918585f604fa390c6d30e691c76103837a8b631c842d8871ca30700b48ac5181831e181c18281c6a2ff063c30481c6a2fb0ef414b517b849607128bcc85122d207128bbc14d1dfd45d61e686050a2a101a8b9c75d0c3d45c6428887b111e1d7430c514fa29e1fe2117c1531d950896117822506f545be0928406a2db218c425516b85d204628b4c87b0fed459e118848b016945962ea861ea2c7182c39e91618b8e1a328afc61f220a45768728886a2b709340e251598796178c27c83e4a2af39cc29ac177027914ce29985650a69418e03a9062a2ab13a429851538da617bc2e8515189f60f92345c3d30d15450e1829142a29f20c4448861aa29b00ac0138e148a3b181428e8406a29705ec891514990f61ef2197c61100d2105a196c32d06de0cba8a3c0391f71451602b808700090b2e0c682caa287063c3895141831e0c040e390f70c4144fe0c7824b038a030c89ec7f30f9322843e4513b8016001c09c4ab3800e04ea389c5ff00ba071a386c6d30eca1ce2208c3d508210be6037841485ef0be41b482f682830e041be837f156504f60a08013027919ce38985b90e1919be33985b70cdd44e61109137916a1ffe44c87fe900720fc40151358bfa187a899c1fd04b144c62f981b8a25f0c9418b81f0a25b140c2b8512b8c521a12894c6d30e15449e36985ef0e150c3e189830f06f544961d88326a24703ec09d5121896e02fc33b8eaaa23f20c44484f9b8bfa17fc7cd41a1831a00bc10d81a0a23b03ec08c511b822e0bd288cc6290ce1445e04480ce9f73022405a473b81f6022401147378e6e170439d4fb79f723eec3488fb6a1d30d9487488aca22b06540ecc61303b143261d690c8a2270f4c2be857f07f9208e4538822a2231704388510f89d61b7a85bc08901a13f0e85b8fc2a21b065c1008022a2170c040e35109802a1742883c609220b0f342024fe58eae1d8c7f25103879a018420347eb8fd6227644b889ca2030adc1bd50ff832a183c2e850eb8d121ee2213c42721d51fa603e87e911561eea87ec8a1102543ee30e90f9838a43de344888690d721ec43550f19152203a875d0eb21e201f287ad0e510cd43ce03e884921e322a43dc50a9802642a2877c1ff04e143b62e8877d0db215c2875c3cd031e1fbc42481c70e32101a0d2c18d005e176c0d250e9916e209a873c3cb07c5100e1e68402a1cb22a442450e3831a0682870c065010543763be90dca1bf0f2c2ec843107c5437636a857085970b2c2ed80330345436e2ec84330c3d4366383878ca1af115c2b9846ca1ab12ec07850d38b0a0f9c24750d182b60e9c0908170a19f056c1d480c102e5433626786c8a1971c0c37985d0a19307fc14e8276a18f30cc3c98c36a18b2ebc619879b18711e3e2c5878ea1871dec3c6878f0da617a42e850c1854a1b0285fc04907ed1eb600287ad0f5542f6317845ea177023423b80b4a17301cc85c47d9914e1f6285cc3d50a56184420c4fc39f521d447e150b78ec61d347d550b58d3617e431050b38bb60682283c6bb01ad140628085070ae142c6309876ea15f17e434b8620a15b1c7c2d7861ea15705dc09d90a98032034283fc5830315000e001800120fd429e15f837aa13f05dc84f80cea14b012408c50a3809242862858118a13f006409d509d9152221a84dc0fb027d42661e981930096008a84bc4e90ae142562f5848707f922564548894a127325c2b85091a1122222847c44120ed42362f9804b07f1211e43d8846a11705dc09c8019019d422645587e8a10f05dc06a508581fa0dea841c0fb2103011c1778118a0cf05dc833507f8bb2187c82183e490df225c437507d8122034283dc57106da05a2209c3d5082541e682a844ea0ef0f5420a50758c1a1854139506387aa418a839c1a9004541c600c8142a0df2b843ca8ae2a0db0eb41e4506b894641a63d987e0a0cf034400c8138a0cb18a434150638c2a1052830c19503b1417e0808138a0bb03ec09c505b822a044401150598b0a143a82bc61120ab0f5420c505387aa185420c4861832a18540ec47c391421f0a40ec8b710c11ede3db881c9173228445c50518b020e54827c77b0f1d218e45588428f671ecc43147fd91621ff2826c2a10791412e423887b0fd941261c58ac2a08f0d543b750458c3e410e42188ab11114106314866a9167206c45388b2a07f07fc139503d83fe19940d5823aa07717042e38682a07316d42db8682a06f182c39a5035832e06641bd4ac383fe08fa507c7ef115221024f2c9e5141e0a2c5615027873e409a3e8c7b30f9e03c23dac7b50fa140ce0d38391047140c616a902f906a20664588818a05b0f5c1ec8570a0570adc814c1ff07220dea4f2c28d05222792813c2b306151a2e2f783fa8d1322a43f740d78d1216fc34540d581aa004406b483d8f6e20f2406c7b71019202644c8808900b22dc402502581f6008a811c4e90a2122be45888aea043018c068501f90661f6e45b87da8fc721f43f1501d872208ea80dc4590919) (ReplayFast.packedGroup 6 0x52476581ed1ea2476438987f91062224445287bd240a482a3decf8105da17fc061841b08863dbc2ec87bca3b33e04061805d05da01a40f68f510bfe063c1828f890c224764739824b038a1fe4418889120ee030c7c0844323d6436c7b751d985da030c01d80691f0217fc0c781ed1ea2020c20d84431ede17648ec861d1112221c45588a910861fbc0e28245241f034c906c0c300763e042ec83cb0032022470a803107cb0f948ac84f722d63e1a905d0771f0218443068f891f0a1d3434d871f0b5e186a902c3d5240a030a904c0690105481e77f814f1ec148162898519065e3e22901c615018647f60349076846f08dc1bd4405806a10128fac0692337183483b51878bf6362c8a142eda3d60bb28b7c6290cd145468b691048f7f05ac0c542ed818645441768ecb02aa07b47b042ed818645bc77f80651f023dd4214919b0bfa332401d80fb23ea175c2ec8f871ede142c1e9811905d20bb47b09145230e3e24454888723ee40d43df51f7864605e409c51f5a2de3bfc07d80c300ca3e047ba8429233642762fe9187213a44d28a8cf811eea10a42fe8f5123ea466c7c08f5122de3bfc7ba8429031e17f41e69150a3eb22a444391dea2df3e047ba8429233605240a78849234a3b2c7b085d70bb23e247c38f831edd0b862f582e09093063c2fe83cd226a221c45487ef109245bc0e3502b876240aa8cdcf811eea030c7a280672336106c20f91c2a3373d148fe919b03ca030a8cdc0c31d963dd47b0814f1dfe03ec8fa885110f6223c8cd91f71f014806314868c864b03ec19251ff858a04628fec0c31e8a07940aa8f60a3f705dc067512b90621fe23dfcf81085217f4895860b0f7d47e61da818aa30f063c1e687ef1092071c8c38406a3ef17f48ef51f58186019c7c084290bfa0f3420391750a263e24192c325027d47ce01d90e0a37b116c249519b83c63d4287cc18f216a093487c51958186464601f917780c6020a87dc18f049a1a6c87d5157a1ee18728a8c7ef1092071c0e2840705f6092c2899156a29b1b4c39e50ab806a436c8218404a1471d3c8858d8ba1ee187a4b2c06521551f163af91348f7b476430e43fb88a641da061cd8b1f0210fc061422f80ea41da061cd8b12ca3d140298f8112ca3d142ff83fb07aa030c2898d8b23d647d476591f31dfe1484295852700e63e243e282fb20ba428c7b787bd045d428e7c090db0f7b223c43d87bd02ee45347394f838eca46424b2d195237910161e585d922a10fee8de80c30a26362c7c08f7508a20f342fe8055080e212c42888ab10f6210c44791db02a63e1c7658405226a436c2e98f6f07a601241fd440582a63b2c7c0873f0e9a3e248c88f6f0bb200b42a383e4845f01247c08cc90c3e45942e985d71f063e1c28583fd212a466a061c0c31ea2362c7c091bd23d645dc2028f890bf608bc07d896500e6078484d8f4505f6063c02981c70ff220c444890a292cb08bc7c084051f1217ec8bb91eb237a362c7ba845100aa45d428a885112ca2f3c43d834d111e426c86d861f23b6001c7b785d307f63e1a117c22f1b1510168bb91eb237a362c18b91f51d96426c026807300e201ac7ba8f451ce610148a651f582a6362a8f9c14d1b1546e61e691b8a25b43742b8810309e91426284912ca2573e0430f91650bae3e0c7c391530c521efe8578f84880b063c7c085fd079a1efc3de883110f6214c44887f7080a459431081c51f061a3c122912aa3e30f2c1f251ef8d2e18728f6c18f038d46860c785ff234147a61ca837aa32b030c0f08f50a2f3063c8dd825522f144ae33b8f850c1644aa8a6c15f1c2a4534856c0d900f907660388195064a07623e2c5ff031e071c3fc88311122229485640c3a37a362c8f48513232a3dd41ea8f81087e09f40f9819500ea053477f852b062a3e2443085fb0e9a09140a98ecb01f641740b581771ce6013c06f80c300fa057c8a640c39f021efc3dc8831115222443e290db01863dbc0428049004547ae3ae8f80a32b3e0421f83cd0bfa015420388491152054c3dc8ecb232a03940af8e14a147436c30f8f6f0bae3e1c17490a2a3d3362c13e91bd03e608bc0a68eff00e20c5484d515b831e456a8f3c5ff22f547960468570a3c701bc82a51e18bb217e434d861ca3bf1ac431051dd81ca01f28edc5d70ea644d28c8c6d30bde46428ecc6b11f01475e3158570a3ab08ac1bd51d380ea414a88fc7bf223e18728e8d11f0f7d473e2ea86a70c39147e292851e910b1fe42d988311109472e1ea91caa39b0f54039852b082d0fee28583faa397106c20a464791521f122efc2170bbe11a432351c9a1e20a528e3c41b010547160bb813aa3873dbc8e0c03f0105209e45b882706c945ee0c7917aa2ef45dc6c551bf8da61cca8decf6102ae362a8ddc601094244128dcc517080d46de396832ca36b055476591ab8076020a8a2c06123551ec639685328f571824030818f079a021c12591450f621ebc3d5883110f622ac42987f70f8e101c0e48129018546ce1e983faa36315ac2b3852ca1e343c43f751af86d609c28d6c039010541c683880cea3430bfc0e342e187a601148d042d785c20b5c1bd51aba2ea45a4885c18f22150f8e1f184691f05191e3138646a353144c39b51a782ee03428d2c3cd060a14748bf9169a2d221428d1c177216d468624583f88913)) (q (ReplayFast.packedGroup 6 0x167c59e8bc309862f141568b8902be0cfc7648cc91e7d29ce539812502be3b2466492111e7d3b267af81471d91477e06e88451c26477c707521983da030c77e8f011dea3be424d8f5119924394443833d242f1abc31152158a323d6a909ca0b024a27f2908c1471d81483e2ff86091eed483612580c6a1f3038c87c4f85818646d47c2520b807e4822903c7630c4548162e983f8a4073be47808ef70bfa1d8c35991eba20a479e8ae86229e07145478150b39dea016477e90b31ded477e17f8cc8a3b33d747628f63211a3bfa8e6c5650b5545b68b68406a2a317f424d805b006245448674f7f8a2e14647bf4efb9e023be477d8f031dea176402c88a6a387221c311c6230b5a18827bdc49d09363dea8ddc50b0d1546d60348412a11b42347b5874d1ec522de3a788b6a34b116c04a5199998e15c28cac375066145fe3d787f69f13038c06e8e0c814b438401c803f004a002c03280c3027e0bec7c4917f014a39d47388de11cde17f4867884110c61a244448ecb221e39a435981e31cd502968bf80c300ca438401f8039001604fc17d8f89014a126c6648a09108b038c06e8e0d03c6382a3e1ce0b08ca3d02052c0251eee384c7b680dd010e119486788450f8602928bfc065082545e6821910ea2d743dc8874f8988263e228a9c7c9018945067bb8e711e863d3c7c385ff22621a24443913f8c3a443c2ea8f6d05c23de289ec5fd220944c602c91e6a25b17fc0e2486b90d6223a887c5d90c39441e3068416a1f717f4359910521ea132287cc0590496071489e80c8a1b31acc3508f8a9993332486bd1691d95433e23290dea17f1dc4369876ea17b055476450b38c12092c855d0271991428e2eb87590c45427e230846508ce3db47bc90958bd60fe2846c7510ec63e3a845cf510c12092c8135067a0761cca81ec49b093239e2063c0c7227a0712813c853225607127c4c42f08463db27c3cf4f0d663dda7c2c43908463dda7c0c615082d109e30384269eeb40b489647ab81b61eaa7b7c60b22993d8602c913e916f17fc8a048b18bfe43ea455c5ff21f122a62ff91de914f17fc85146018c0245e2451c06b21152286035909e913701ac83348998efe15c2176c3d305d90c960388324912f10a48ed45df8d2a177a441c05322f522061e9915290fb01848d2451d879a147243dc18d216521e63bd90d890ef12a486b416d82b605b20b9c15b02e51e163ba8784833f06340cf41a3831a068a1f0c3cb07c121d619a902682eb056c0ba417182b605c20b7c15b02dd07260c781c88383063c0e04407879a101a0e2c18f0389070e0c781c2907f0a6c81e44058866101207cc83f01f11f9641f87e48fa720fc3e9485d90fa21723d7c87b0f5d214643d885090b7226442d47cf91321f3a368c8a70da1206e453881a905722c441547a991621ea242bc8b110ad20b645b882c903f22dc40f4873912e228a434c8a110d11f0645587c089cf22a4273400591520012368c89b0da116ce44185b290e322042d9455b90f2156a436c8750ab520be43b855a905b21c42ad482b90e6156a273c86d09cd0d964178364905320ac1b247d5905a0d923d4c82906c903e63ea80f8800b1ea400247af8f5e00127a8c60900c2126c8824f4580b646ea765c06122fd0cbe1ea832e9ce710ac8cc42f987aa0be270ac1932261362e3be910e834317840d04cc980c2441a44fc3d721791e3e3bd878e9123166c867486187a642fa421c3d321291b7e3be86de8413065c104445f87ae117a0dcc19303710fde1e983f687fb0f4c1fe46358efe18d23c6c77b0f191e2e3bd878a8f131dec3c4441787aa105a161c199058513d61ec84f48f231dec3c843f987a60fe21fac3d307e920c630891cc902701d4430441987a642321f1c05b00c239a2176c48107f1090e1ba83710651030e1f18f7505da01847a2805b1ce6030c12180650832419c3fcc1350fdf072c06a441981860f8c7ba82ed00b639cc4b2824287cb13a429643e39b16030c121806507ca07947b0920302aa3b2c01d81e31f0242e47c485fb0c2a0f5420c851301f6065401184431ede176420d861f1112221c44588ab11522284421889f10260f8c38f82fb0676218482e83b502be419c70a8205048a3d447398277012a036c22e8297082b1a3c34143e384860f9430a83d50186019420c85270a4242e47c481e51ec2480c0aa8ecb01f6065401d80231f02110c7b785d90796106c66486cb0d9a3e1c0b1857108ba02342e88e150bd200c41f143e59f02030c20a84431ede106c7a285ff031e090c03290ab21b63b2c4448887115622a442187ef0ff23d841f28001038a09140f68f510496483c73947f99f02030c2218f6f0bb2106c2ff818f048642e47c483012146070c02c8245210e39ca20acf4507aa030c1218065082a17143068f8510623d847c085ff07aa030c12180650ff239cc8ca8f6f0866436c85588891d9622ac01d80fb1086483401148318186090c03291b48ff3030c1218f810bfe063c032805904aa07143fc88311122436c8e14eff886642aa6c5c2431f021d8c3a687571ec23e247c3852b0c220c5c38643e5848603ec061803b1f0217641e583e4838f17fc0c78d8b038d1c4e07d916a84871c4c903423d847a0dac12147138186079438947bd888641da389ceff01863e047a2818f0bfe01741768069240e) (q (ReplayFast.packedGroup 6 0x1acc24d89fc908b01fc20d8443108a39a47358e6f00ba17fc45585d921b639e48c381c7111a183473e82fb10de1c345078e7a908b21ac79e884501c60cba435c0570bfe21ac7a685d921b6461c0e3888d1eb60bec43786110e1a3d64507c4f90b4a04942a743e381860294062875d07c51f0e89886b322d50f8e0f8841b0f86283c7348e6b1ce217fc35983e30c4622ac443868921ca3b2c0e2824505f639e48ba91631cf9283e3f98f3d1e861acc24d805b13fb17f48f547f390d6283c7a747c380fe020420d84430f86395c7348e6f0bfe176477f8e4501f6426c17d8345038e046427b80028f871f0c79e8f410d66188c4448863141210143f98e0a8f8721ac3e18f4c90d744c4359868923851f0e2ff80590bb2436c77f81c7110e0bec34491311dee426c76140c5818a1f0c0f6814f1ec51f0e06281ed014a106c3e18e691cda01742ff91a105fe1fdc4288b630f93106c2ec8e6f088646e473847c3818a029406187c303da053c79f47c383da106c2ff886b0f923d744fe8bc51ebe1f0c7a84bc580fe415c84649fd83da3d742ec85ff00fe106c30f9187110e3dac8728f5120ae3d7a3e4c05708361f22435c05703da106c221886b1ebe126c43e8f510c0233247b590e51ece0bec3058887112e3da436987390e7e485a435c0570f934684344888710d503160f680a50186031472b8e691cea39b43e48e7107c607b473687c91ce201fc20d8763228a39f44fe813f01f62f0e0aa8e4493fb0bec66481c7207a17543058e770c521ae434147c98bfe110c73787631dfe436c722888910c628240af8de0818b07b4052841b018603147808ef51df21f2477e8f5121ca221c20d886b8ec6485a3e4c1ed00fe106c22190571df5031605287c9018a11223e1d0e5110e1abc88740c58f9203140f680a50836030c3e18f771e8e3d8c24d805b228a3d44300920f19923e3c4298f8b05f644ac0e2824522c51f0e0f6807f0102106c06187c31ebe3cfc24d85fd1ea2332487282fb110e04fc00c916710d63d923e1c41b01861f0c7a1849b00b617f4882876309651f0e90787c290d71754352861c8f8701fc20d80c30ec61f0c17d886b027d1f0e02c87c290d71d8c040841b01860064080810322ce21ac17d813d13fa283e7a884b3a1ca12ca4feccc702f205ec11280b502ce11ec8cc486b80b2071c8f685d50fee3de44288f508f9303140f680a500fe106c22187c91e7e01640af8f630bfe3d7476291d9080a3bfc30888410e7e1d5c3448f6923da1b4c17d87388f93030c3e4815502be3b323e4c7c902aa1fce0af8ec08f9301643b181550f9217643f98bc08f931f2476382fb2135211624e90550c1a3d223f9c8a705f604fc07d90b91d9d1f262ff87c3a3da1a24259c887242d03160f680a500fe106c06184b30f861f243f9886b018a3d0c8a88f40818b063c062884507963db2435ce131c1638447a885d921ca221c3e24845810e016490780c51eda00c443547f388361f0c03f80810ec605543f98e131c1637cc24d80fb230a33223f9c0dd010e1fcc7a18ec10936016c2fe9105224621340b591528fe701640628cc7217a03ec8a5813f05f6071c2e985d70baa3df47bc850b02c60ff423c8f748f933d7c79f80c51c1d1f0e7bb8f47018a385a2d6c88f242d031602c808701ba126c7a88cc9109a0bec3e4813d02d60312259c1ed014a01fc20d80c3088612cc4fe80fb224604fc0b582fb0b5a3cfc7b18e0f00b217fc5048a0f23d916b63e185ad01ba2f0c42245ad978a3d1c70b8059010e00c42d680c50f8f127482a860d1f1516b63e387c910c61fcc87385ad23d92f163b18f73178a382a7b9c5d91412218c444861f1d9317dc82a49fd93fa05547608df31d9a17fc50485d90ec64112259cf5d02aa3b1c07d9123027e05ac17d84b2978b01645e047c38f8611945e1c0591c2e2f062ec8b638ec6071a259cf711e82384402c85ff23da037404387f30f9212cc06249fd9e7e3d8c2ff90b923b121ae50488410d1200148f680f7230912ce24e90550c1a3dca197c6af0b4a13244358622814b030c0528f85065e12cc72b80671f0239c402f81e503c639d47368e6b0bfa1acc903888721ca46e2259c0c3014a3e1419789fd00ce3e040f281e316c6126c259814f1e952e262eb87590c3d2d8e0a78f5e941300c486749fd80ce3e0477e805b093607940f192028bc7178c8f844b381c62822197c4b3014a395c1978e6b018627f40748de102922cf60af8e4493fb02947c291b513fa39c2539d1ed22d2101a4fece570a2e282a4eac125080d0cbe2598e75014a3e140618e571cd20cbc73885ff00ba07b473691a10fee21448dc432f80ba01a419791071cfa39e434c88b703da39b2259d1b51f0a029406184b313aa126c7bb8f4322823e1c7a78e130bfe44c47c487f30d1221a4443910f0c423db401f909f0a96132a4eac9d500ae07c450480e31ea63d3c79e85fd0c0233247a8887d1eae0bec8728f5b110e182c3868f590bae1abc30e44c7898e1874230920493ab3bf424d90b2896746d47c280a5018607b490c805714e6126c7bd8f771e863d7c2ff91a105fe1a2444384b301ba12dc89f8e128967282c4fe8123065a275430583b3064e060415f859f0e66283439f84b30c4529ce0f68f85014a030c50491df178204940918b6314e60ecc1938181056e) (ReplayFast.packedGroup 6 0x49e08e8e411e76049c7c88e6d083621347d081e51fc2404c3b185db10d6400c02f85170bfa101c72bd15d226921ae0ca841b0112018c01c83d50886395c7fa8e7d0bf2405c59e826f10d5213620d81271f22213480184431fea404c72b85ff1cf9213602e808900c6145c304840710a644ac4264e6d823a390403191ac9423145c2118406824f07ac736411d9e760474758812714213b0601e80829423018c7604a0b807a08f24edc5e721c6412c8f848cda2ba101a093c11d1d62106c0318f3b17823f1c4eb8fa1029e3f840f58f91202600bc10985db0bfe21ec3f39089024e2224801861d088a1acc806411d9e762f047e3808701b604740b588cd1f42275e0f28e6c919b2f047e38f610f5717fc809411d9416106c5e08fc701b6021c79d8057119a400c2998517029e276c7f0811d13ae1eac0f28fa093af00bc0f58f90919b025c22184451fea404c8068491079600c42328a09119a275c420811d0009282e5e08fc701b63cec7638ec9141615040a7921314220d347f04ec9a36a400c21490129d8f3cec29980691d83020c01d81491de139ee1b8823e97832f0473d44978886111424b4e7183463e425e0c1ed1fc22f047388ef103d2404c7c885ff0596176c7634bc188362f0475880591ce23bc480984290bfe400c03481ed03d23f847c882cb0fce1a240e282551cf3466c80b4e7180762f047588e711e76019407d8e792006016c041841b03c607b40f490131f423f847c887630bb6427273cc0651782078c0418fa10836110c2228497202539c60f68e6d829e3f825e0d0131ce23fd42198ecd1ce23fd40f48f91202639b4720802f0bb63b240f68fe103c639e45e08ec1007640343478ef105961fb442390e708c2135a766ce711fea106c0408e789ce307a47c890130bb63b240f68fe103c63e8403191910836110c80187631ce201840e3888705fe21a479d801921393b262ff8e7a9cf3018c04181e320263e847368e790bfe390400c8e711112221c43188691412400c222900c9cf339b472081e31f4217fc73c900d1412218c4448e709cf339b472081e303da07a47c8802f0bb63e842ff8fe100c6020c222900300c239e40938763213a3cea763d08911121d7c30f4ec1805e176c7d085ff1fc2287c887900d1112221c431908923e20b2c0d184f71de20b1401d8ec11d8b006408c4ec18076018c43490031ceb11140414e6d8072022473a900d1cda078c0f48fa11f2217fc7608ff5086239f2760c063238e176c2ff80630c3a221c43490030886020a73ac063007239d40414e7d806e176c30e888910c6422487390e308c2082c8a34e758112018c73a90170bf2106c22290031cf221a473dc1e31f4139e64438e709cef3bfc7784e7584ca034a738c1ed03d23f847c887630bb6187a72bc063088a395c8064e6d80c6395e34c86b3202e385e7e38e0f84ca463a5e0c0391c821abc50f4497810240347fa8eb1092e3f1c02c85d90bfe07b47f0876317823bfc30f82ff1de2222479d8863211203ec0f48bc59f221f0e01b91f1034613dc8ff44978bfe1f0a248c4910ac2125a5e1c68910d23b2c00c9184824f1824030818f079a1a2487288691d96101c042812700092d8e3048061049a126485548698c120184344884da33e0712263c5fd084a441442690e510d2221c2634b3d84de183c8304a298a2e3c0a50fd179141121ae01180cf057a12ce1d9832a818b1cf427986db020d029625980a5018a030c0f281e310d639aa50bc05f237121ae73680e91bc2055459e44c98dda1742259c0a5018a12cc72b81e5029e39b2259c0a5178a03140f28e6d1cea39c43b184b31cfa14543b78a28896739b41928bc2814b03140f280a4845708ac197c62d16c5029670784c900b6030c24d80c5014a106c19780e31ea6287c2fe84b322090cbe1978f630992030c24d80c5029e3c0450b851502aa3e3c1928ecc865f030c264849b014a106c3ae832e8f931acc34c8f5689970adc17844c9818a079470780c500ce029420d80c30992385c30790551eee3e1c4358623111643f443480670c1e41547a780e31ebe106c265824522f9132e30790551e9e038c7af90bd02be384c2d284cb08ce48047bc44c99c1e029420d80c3178a3ddc7a78f8710d6038c311888b10d2132406180e30f9139be10385d09cd30ee43df4e45a086188a70bd0531ef5384628c871e9c1f078c0624e0b8a160ff26f9c5fd0bb2457a663c5bf0cd12f16062806720a52db63188b6381160822513cf7f1df9287e3b181e51e95283e821861893fb182c83348ab8a1a0462435cf770ec63d7a433c46321bd21262bf85aa908b2a140908b6c8f9314f450b47c780ca448a1f1c60d20a9032602e91a0818b029403f841b018603140f883e31cea3d1c7a987f31eee110c3e380c90f923b247808f470fe63ddc3e380e300b248340438e1702be052476647c98f9217dc3038f8f062e1c343aa8f8c8f93038c87c816b0276448c08185470a96150450f8a270c8f15f428740c9883639d47a38f530fe63ddc03f87c70496038c02c87c91e021ad42d284c910ce191c34480c9024207023f9c05921151f2603f8ec91cea1f1c7a38f5301c607c487c816b027a0d3450c43e38186029406281f107c61d7420d88450fe639a47358e7100ba17fc3598623110e43943e488488fe7015c3f98f3d1e86)))) (q (q (ReplayFast.packedGroup 6 0xb4781807d2292223c3dc8689045e3e843d5917b23da3f1c17d90130bb2187c39f8e71078e0d5a738d03d1dea04746ed8eb1009e3dcc7fa802d1e0601f43dd90891cae0b141728e708f5708bc3d58fa0a07b3f8477a811d1bb63ac40278f731fea00b4781807d2292223c1178fa12026409e2ff876321b5405e2e3870e9e073ac408e8ddb01b23c0a77ac11d1bb63dcc77a4f8f904e3e363fd82209ee73dcc781cf031c813e2e80c82ef0a163e1e0dc80b307f93dce72b8049045e3e84758811d1bb6404c2ff8f87237640642eb843f0eae3dcc7c4d1d10c3d1a1e35d86869f0f08bc7d0811d1bb6404c2ff8eb108363dcc3dc8689009e47b48a4888f1f123e1c7f04f89845e3e842ff8e5700920bfc3b18f3b0c3e03ec2ed85d71f22406417790a09f0f08bc7d0811d1bb63ac480985ff1ee61ee434488831f8e452444791730bb6079c7c84f698be63da2117c22f20253c061bd87c58dae0b0a117c11d1bb608bc7e38eb101be097c307804f1e02400c03a91cb0f8a3fd401685d900fa1eec8a48863111e47c435885470c451f167809003023a376c758822f1f8e037c02787c49f0b01141fb47c584be183c03a91cb023a376c3e2807d2292223c0938f7f8eba188a093c1270d66110480647c584be183c03a91cb023a376c01580271f2239040ee85f31fc23d0c80686b30f893d86358910e9e0304746ed842d0bfa3ac4027822f1f8e037c7b087b921ca285c79d8071080e144c7bf8fe1062a426c7804f7f823a376c1178fc71d62013c06f842d1ec2452444787630d62188a3e2c7c51ec13df629390549ec304746ed807d0056055c7b08f909783176c5e04f7b8be6012c1fe4ec7811a227a3e2c7632292223c311426184120dea117d01304be183c758811d1bb609843e2841b085a08bc80147c5823a376c7b98e4103c23b1c7f0426184c2076c7c8426184be183c2ed81e11fc21f148018075239607847f09149111e09847bcc68f240d098612f82611ec93dde07f84f49ecb035c12f47c5a292223c08e8ddb085a1f12310c5c70b6e1c3a12fcf791e8e3cec7b28f031c8204746ed888f22923dcc758806b04be014c7bb8fa084bf04746ed8f031c823d9444791491ee63ac44439017202618847c882cb04be3f1a165c5db0bf21a6c1658bc09ef3405c7b290130c423e442ed85f923dd3dce013804f215918867a38f3b023a376c80b86211f42014c7b28f031c8239b47588f730f721a24809912d048a421a310d013202e188434d81db1f8d18867b99149111e3d9480b90130bf218843b18f609ee73d1c79d811d1bb63dcc0268053009e3e847588f7782ee04746ed815302ae3bc47f0831520b93dce7b2811d1bb63c0c72080272026405c03e80d901ca3ac47e3825f110e1d74857425f9e8e3cec80b90130bf21a2444d908705f6097c8f68fa09ed3012c8d94f67a23e01f27b2d013023a10fc6ed4f63829a3cea73cc11d1bb6051473c4f6183ba3f827afc25522593d7607d8f499e763d1e08e814d1bb53d0e22082ec9e83142c44b90189e0704747818dda978b17e434c849917893cfe03591a69e07057c780c1531de13bf602491ba85db0114176482f88de216c4174efb8c06456a77cc51320a93bd621a8ff49d9f04740ab8dda9cdb180c01380d91cd93b3622c86349d9301ac8fd4ec782a239f60af8ef09cf305dc79d4e7782ee01ac85b4e579cae3bc2736c25500fa43ac0e24e57823a054c6ed4bc5a2e244125e0c02f0426438a4edc05d05fe47b2435c6b10c351f0e15b83b106551c4e2ae853089f716d483b4497a2f643dc86d42cba112222430e419f893643ea08ec11d092e400c72b90131f2201945e08fc70bfa10a42ed84fb0e263f843b1861f03e22224443819510c6422487282cb1de203ec04187c31fea0f4c2238023201a067c16282cd0232142c80c419f833e068c10980011c824414044849b1d6113ee5e08fc7004a00fc01d80391fea3bc472084fb042621aa389c5db085217f40328bc11f8e020c0f28fa100c22f143ab90190e263fd4223900d0d661fcc4ed861c8e2739b427b84fb0e263bc2736c0370bb621ac8f8884110c61a2444481c5050618725e2c061085217f40328bc5213a3fd407d8e769caf125c801811d2026395c0f58fe09caf395c0ef8fa09caf00f43b1842900ca018472b8ef101f6020c84e8bc50bb23fd272bc03d0bfa1d8c21480651dfe3fd40418bc580c217f40328bc11f8e111c80686b30fe6188c4edceb113af221c8728bc30a26101a24bcbc11f8e125c012803f007a00ec01c8ff51f223bc472084fb0426404c435c43313b5125e08e84971d620f540328bc11f8e21ac7d090e10836110c2228ff5202640342ec85ff0d66187450f88891c82218c0448e7d080a3e447788193204921ae032808303ca3f840ca83d500ca2f047e3841b088611147fa9013201a1d8c35986231112218c2028a091de21cec7204497823a2f047e380b721c2106c22184451fea404c80685d9092e1acc7d081e51fc21d8c311888910c642242028ef101f6077c5e241278d3639e208ed01310d6400c0348127023a390401c89d71f42020c24bc41b092d275e4eb8f3a90d73cec0938eb100ae145c4358fa1202607940ef85fd08523f847c884070ec6176c72b486b8a2e015c5e08fc70496404c3048429204e101a426c7631fc1) (ReplayFast.packedGroup 6 0x171c33851d980c222c28e5c055080d471e2f591b8a37717ec3a6861ea37311fc1fc51a78df21e328d1c5bf0ce13d9e02a86a70baa10b42fe8f66912711a421b90e6908f224c42390e6a1d743ac03e51a1888607ca8cfc12302dd21e62c3839510f1466632586570ba1465e2f585e90a1946462d0872d026a14c28c5c39b0b1e435482786ed22b5461e39484090d02073c30b4837904620da8c2c77f0c5e15c28bec197032a09c28bcc12d0266008a8b9c4cf0cb6162c27483e722a2143480d90caa2e313a4287516b85de09e28b4c20504ed457e2b98fe0a2b7195432485d0a2a717042da870ea2a3102422451418bde3bf48d9913f815e05a2111c56b0ace14c210fc22306b2087a87bc2a321ed447e2ca8a6ea20f3fbc6e584211fed43ee35b918aa1f3162437c90d4a1ef072c13a50df8c56117a86ac39b0f19433e76385709a6f15ec69b90029f8f163c7e350bd86fe09fc85e42798be206e213ac27906e209d285ec1fd044142ce0e5832c9bb707ec6ed50ad90b61f82855c581209d42864028256a13f13c4083509d871e413a846c55f0a61422e2b7837a901b096440684a4a02f17a480b866ca0e30c54833c07120b9414e36d8264a097409412c50458eea2f8281ec7a910420c1a812c7e3101540660e58272a02717c42f68790a01b07f41418220a00719147fac57b0f093f1e1cd904e86bf1ff440c8fc6841b0d7c10682d286b70d6c16a4fe188ae11ba7e3c22106be0b527d0c6fb0f193e463d785b29f17196432685d09e770e6479d4f87856e0bd27b9c56709253d962f591b29ec715ac2494f5d87323d262c0878c9e8f115c2354175874e1664094871902ea0c2c7a0c8230fbd3cee2c08e7c9e1317bc1fc4f0389da041a77ac59b018205d2778c1a705e53b3e274852e9d63115c2524e7d8cba413a73cc07320b939c683484a49caf182c3994e418c221042459c8b305a915562aa846e9c2f04941854e0f90360b526edc1bb04e5203640688649b2718448fe4d3988be15c269bc8b510b611ba59ec419047a012484a487b8bd21c2c2e38668909b072c138481580e6104a2d6c0a101760a040b990d505331f3c3f0405180a20a64030805f1ae50a660288d9300ba35ea028c05100a60154784425f80d64092117c0fb2131086630481c4824f1c3c38482b723d1047612282fb0057144c3f44025845e097c08e8ddb004a0134028805300aa3cec7d090030c1e09bc40987f920a9009672b80252006097c306822f00de472c0158f91023a376c40a8e41004e049c8a482991f8e3b3c0f38fe0824f404c2d68ff50bb20094801812704be1834117806f2396223c10c45ad823a376c0129003024e205472080272026097c306822f00de472c2f18441201a385c03e91490b5920560158f91008e064c1ea822f00de02247ae8022824f404c39f884d00563e44012900304be1834117806f239604746ed81e71f8e049c44791490532009c0af8e408533047443d8dda824f404c0158f9103ba3e842ff81e71f8e0094801825f0c1a08bc03791cb023a376c14c9149102a049c7fa802d10f701f443d80e51c812056809825f0c1a08bc03791cb00563e4408e8ddb221e18747fa85d72032142c84080fb1ec50a66809802b1f2207747d085ff03ce3f1c1728047004a400c12f860d045e01bc8e585e30fee20548f682fb06ae0ee4358910f1fea110470a900d0416385c14c426581fa0b0a10cc61f0c4617fc3478fa104de3d92012c11d1bb60994012802d0052009c7fa8ef11c822cf480985fd023a376c2168265004a00b47fa80291de2009c7208d37080e221c3448218967b00ac7c885f3023a376c809842d0bfa2cf269bc02b1f2217cc08e8ddb202610b42fe8851111e2cf659e82e51e823e1a59ec02b1f2217cc8098fe117123e2a132c11d1bb6404c21685fd00563e4413287b90d12439410c840694e71cfc31147ed80da2cf23f4c17700d641c210cc51300563e44117811d1bb61fa43f68f3b043207747f08151232e3bc210cc22f1f423b2c17d813d213608623f6c11d1bb6052c0928fe11d9607747d047e9845e01b40358fa11e7604947654265845e04746ed807d04ca3f1c0728e410fda01ac79d81451cf90996117811d1bb6079c0ed8fe11f42052c0a88f3b1de201ac539402b805608bc0358f48843339e4778402b823a376c8098265200610b42fe8055045e34dc720802b0fd23e8410c87e70d12439476584070a2604945e18f3a8fd304746ed8055085a00ac7e3822f04be2cf413781e11fc2052c79d87f9114100ae01580e50fd22f0269bc11d033608bc69b825e84cb066c117825f023a01bc1328e411a6f022470781f304de034a43dc22f00de1fb67a38f3b234608ba132d01304be1834117806f239604746ed802b0336099413e80e5178207e40f987ed167a452418a807d00a23cea132c25f045e04746ed8fc704ca03540bb8f628433404c08e8ddb005621ec10782190416176c0d1825f045e3f1c132819b016e19d469b8d39037617fc0fa8e710d12221c30e868f078e0aba738c5ff00a644b48f682b3074a1f5612c88090fa9385e117806f04be04746ed80e701d6385c72045e380de466a0a1c177028513fe27f85e294e703ec304811d1bb6014c1178177238a417428982fb14e51eae40b82d4845f40f477a811d1bb63ac40278f731fea)) (q (ReplayFast.packedGroup 6 0x305a946c58925194c4660380bf261f12c40795307856e06d4815877d260d4c360d38345039607c261ac0bd0b36490a617cc2f18691fae3f586eaa6170eec03d8bd4a6130e5496f5307856e40ac1d8877f24d54c1633a86bea60749240e78272a603182c39e52ff834e4bf6154823ca5f71bec86a52f9812e02840b4858d17e94bde32f823ca5eb12dc979d28f25e302f43e84555897a15dc2aa52efa49a4bb68f790bca5d719747e352e98fb602ec958855702e54b9e0d682f0a5cb066c17952e38f4230ca970c23903f6095a61acc350f4230c296fc65b0f1d4b761d1928ea5b706649594f738aba3dca96cc36f05e14b5e3bf820306f506d61c881b50dfe0bca958c15b0fb620149588826a5ab18fc0fe821ca55702cc95547d18fa21f82400c0f10f6b1ed440052d38552069c0f852d183f608ea967c3a902e540a615c9028a573033495c4ba997521e4c5d552cd822644fa93fc0bb075249fa867c1670166433a965c539182d4b26087811300454b1e2cd90d0a2370e4c88d52c58af6191494452c38c5208ea960c1a705ed4afe1f49290a57b0dd41b58e6ea57712dc07952b98196008a95bc45108fe113a5bacb750246298236fc2bb0dbd4ad694892a907f94ace15c8022a55f22441d4904a90bb0a040fe83870af6191405092851002217495752b184ae0c0c0b652afa50e2e6a956c8570f994aae2c68168a5534a44003803f20aa114241dc7b510754a9e02284529cdf40d4737837aa54b0a141458aaaa53f0e8494f52a380de113a950c1a703e54a7e1cf8aeea53b0aec1bd529b87a60f542245299a5322c3405e8a50a53302ec05f8a86a52f407c1df5295808a0ff2949c019027d1b6636c85d0a523114c224806920a94a3e05e859b02e549be2c2926e985f1e5c3cd8c2ea51b045c0b4528b817e12b4079528981424a1e2568fe089d713ac28652858c8a498a941c0a101e13b361018ecca5030a8c361527f8b3205ca93ec397016608fa93dc0bb24f304840b6527790660efa1ddc3bb16a549d63f2923e877730e45d783bb24e71e5c61b5271825216640b8526f8722045c0598168a4db06bc0fc526b8ba21c9c0ea8328a4d306bc2e8526785b609021ddcc3907764312932c77f0c5a0dea393c7270e561742931c0a10441498603b80f4a4bf0a8c364525990ba200291ec19b05620bca89cd24924b512ce15b84b28c971b8438087850af230621ddcbaf070226c44d6923d06ba0e841dd839f16422e041a387710ede1b8438086ff0de21cac60c92490ba215e492c864d0c9618dc56d8bf70f0a028489c525d834e07e292cc6c10d7e0a7c25384cf15b62fdc60380a10c8a115c69b523da47a0d4c3b8524587220a7c0da81ff047548f65d78381136226b437087010dfe1bc460c85390af2309c9228833106a201445787850c6e0e4c1a9876f0e52174492c925d164248f436086bf099e2fdc80182a915b548f633a8631180e02fc12c81fd15b60aa491e525d8cfe496e15186c0a4b326c44d6827d050a1b0459092498cfe1a042e85245936226b41a9876f0e521cb42e88b8106760efc926827d050a2b6c590864d0cfe1b022d6c3a90b59125e2ff8496a2db107c8b65225884a4892063c059018d067e071819ea3ff17fc8ff50f3885643ca106c38304192f162128bc49cdb01647364df3883e37ca8f5c70123d545062f79140a46716249245227853e49128e2c5d7244d27ae14289eaa2bf12a48af519f8b32467a778c3911de1284602f8a10a2f701ac8e24f5f80a63d7a8b3c04522cd057602c917a81f3057407c44e787a2139a368c7770da10866030821889ff10d48c14035806a13fa7bec60d1ef9400e1c390028a3b017c28e4fe58e9a3f9216fc5ed246503f616f80fc9c1717bc70550ab871e42aa86ac58f21a93e0603a8f809c2b012c70a525788320b8411c5255822a05a28f5c2b7022e47aa929c1cb22494946393872b2331493e2bf84d10b5549361bf828b077d45061fa858d2281492e0a68f10a493045c3808510a48f49142e8877d057640a2922c1cf0d0240fa921c173053203ca920c599024605c2426c3b1109948fe22b85770ab548f60d3823a8aab03c43e587cd0fb6215c2aa8172a47701b488a52398cce1e3a91bc5a3031548d617e8256a467010c11a81b8a46311e42438570a2db17f401685d9246244d42a3854122da47c2918c02d1112221c43190e523e214e48e5467d8c4e19f2917c59b20d605ba07ec0fd0f8944b6029912c9c170124705522d80ca426a532c123024a2992915c1531c8548a631491e8a44f17ec3a1861ea44b01845e25223800e41da910c3e708a5455e8ab81c4a43f1d5c30f521d85fe071a90dc47f0cd14866305868c8c03018430045e7806e179c871521780da42da884c0172211275634490e513aa3b2a909c5d921cd4846122868ca38f11048e3520f8882483623f8418a40b1f040515203883601f2900c3ff089d43ae8758882943f014c03e449d8862287a063c2550c06127406351ff8baa18728fdc3bf23df1ffc41c419f884a067a8e4c24d23923bea8dcc41908fe08fa542ca4f017e2a12502c5eb007e111c8dc49f58886178a4f8c6ed0dbd278e376878c93c327844f589e3050628124f5c27f050e27aa4f0c9e113ea0a344f851eb868e0bd28b5c04722d543ce02a90f31ce547a63068682a3bf) (q (ReplayFast.packedGroup 6 0x1f7a16ec3e720b10aee10780f0836f06dc93990c4836f49cc15d8771065d044e08981b705ed0aee939832f0322120c15d86ff22d2120c16e837524e6062c15c8199261626c40c8827725724a0c36381f901021352241d273065e1dc40c886ff0de2120c8b4c9ad13624922241d273031606441c9930b0e3a3c5424141d7a5de044c0eb448393624bbc37886ff0726174436086c70ce21214241928302d2075e08792b922d209d40eb8022a61749cc8fc8190a5df065c0ca8272a42f09dc90b8272a2fb03448be52e780c642da972d097180d4b362f6866aa54b073c13a5125856e1bfc378926a8e3b1dfc38e426784ce449294ec4e90b0a0f9c28641318b7e19aa095c1310256008a939c191071241b284bc3a7251d378e3be929c985f0e547d04ba9985e2ea45d649a58b0a425a197c9a518710646952818b24e63c541ca877b03224b3415b83b3065e0dea6a3cd471bc603640708e1e9823151c608432f8b1e0e547e390d5065e4cea966cb2126964d3c95292730b1e0e540c883331f8e435431b82e902d2025c9778baea54b0d3c0c852838b1a0e4c9665273987249cc0c189a506a60642939c191069e062a70bc7191c2d49a62788570a4cb0e4c08992e6a47b4d3460345558c8202842aa51ef87664c6288dc701223542f638082b58b120ad2850c6e125c92fd6856928687770bc42f882f483233c540c8839307763f1c86a86370df62ebc5908adb186e0e841a1924d106a1ff485e80a117ee4b7c97148b5a3de08821ddcf150322192c1628b21116a30e45d783bb26162f541d0838117ea0efc41c87cf26212fd61a18771186d22d60c88c39116a26969398bae916b064416283bb17aa1c042a28c188c974a949b28af68c8707f49a6463b895a4a0a0c8c19126ae43520f7c11722360bdc15d9268832330e40c18a990726060c0f7819116424cf478a8adb03fa0a041c3877502b622d41e48c330c761f743fe87a9247a4b5231dc0bb26d605b415b811b05e6076c99642b5822e408a0c8c18315323c540c181ef15b62c845fa8c39267a3c5456d86e10726064415a87dd115e30cc1c3863f0c96431a15ac387017607f4140817302da30cc2a8811b0c7e4cb43c281bb214222b20c8cadb070e1dd405d933d03fa0a040ad936b17021f743f08121246a1ea440482b103220ad431d85e924ca19aa31dc28103fa4cf412c82570c0618ec4518e9d0c7e30ca31dcf230c7e190c31d90c7134a21fc39f8f2125f3222430d4bf5987222d60c1933d07564dac05d81fd0502056c3ba83871702048491a83c326610d963f1836483df060c54c88b50c6e4d2c0f7839326ce0ab41e4836f073a0eac179819b164207f49b587dd0ffa08741c38c38916b060c54c839303064d2c45a8b2103fa4cf405d82ad07920eac9b587e1101209645f4c6750d81087e0508645043d22d61408b2083df060c54c839303062c8478a81ef0c6e4d2c0fe8281267a1b8405d88b5012e028494682ad07920eac9b587dd0fc222bc404825703762fa42c6816922d607c25f4cbe917ea15e41c38784916b02ec0fe8281267a30e41c382210ff61ffc3ed88b502e64a662a88784a26f07c40fc806720c13a46363860b0edd07be1c99369012e060c78a9367269602840f78a7d0b1a05a48b580d525320ab4362ce91043639aa0f7c2ad164202ec9b4934b03fa4d9c1c98183267a025c78a83c907564dac3f0880904ae09640dd86750d8a129c0f787cf25f203cc8b5931483df02ec99e81fd26d61f84404825703761b841c3913725d216343e5816922d607bc03b80f2a6d749ec5c05367a6ce2c829b4c2ad16420e4c0c183c9075630e478a8adb070e2a6478a933d15b607f414080bb25d21f2c07884a70d9144de89b8bf6a6cf3c541408adaa6cb0a141408abaa6c702ec2aa536183760ca2820c5ed20813e4619d83be837f06fc0de8f90a6bf01ac09c535d8b4206029adc77518714d669718baea6af1c1c37d8c3726ab151c60c5353898203d289bc387200644dc94253518c221cd29a7c3a517014d3633b92aea5d34ba45c0534b9e2a2b6a9a4c6130e692b66144828115b148d63ee87e10f52202491a533d87522a6278acf1521aa3c5499e86fb26924b8e9718c36a67b4cf45d75349a5d63c529a3c4ad017e03c29a2c1ff053608ea9a1c3a724854d06031806704e14cfe06c8d9aa67b0e441539321869e0f240d3834f054e0e441b78371264147563bd83910b1e43547e382e905b247540b4533b85d205a299cc3ad053a0f220d9c39103664c6a99bc5c30b921a0a989c65d0d813c569898baf1e2a0f0478a933706e20dbc1c893388dbf13bc39286f10dbd4ce60d39320a66f0f0c78a52bb817a4aea99ac41f1b854cb615b83269e2b4c4c5d7834f2659369e78b87831e2936966d387831b494cb69898baf265a0e441e44de39aaa378c0738e8c9a8f35546a380dd1b414cce0328138a6633a1c4518f0ca65f0dec2b7809485b70b6c1bd532d854e0aa4862532b8c1a14ca994c065027d4c9e01c8238a64b002c09f532383aa09ca990c2f102be40ca98fc41b0c3d4c760fc81f100ce4452989c3b926264312922c65924894c6e0568238a6331cb409a832aa6274c4c61c531782420c2a98ac07703e54c4e15481a707220b141dd927306a64b4c0fc8067010602b401d903306ea0bc260bc54d0a8a) (ReplayFast.packedGroup 6 0xf241b8938b030606fc3b58adb03222c845a9936f047e025c0af934f0d821b242538a9901764dac3f087cf01de01dc0fb87ed0c1e41847258071028a39723bcc65f24f91dae0c88b2116a64dbc9a781fd05020e0c6708ce317020acc3d487dd26d62a620dfc38d055a4e2c0c8939306aa1dac2c790d51f8e19740df82df0aa91dae1568355071a060c9c59393269e06445a98c3916422a645c08775070a02ec93d815b0ed51dde1598337262d155e1c287848aab4c743b7430b85660d920dfc1690ede45ac98e419d8b82458204cc2c7101602640c5409d869a494a04ccfc721aa0e6c2c7877b0f02064404c82a70ca24e2c04e819d054e17a41d681ff206a26a41bd86d701fa17440b481cf05be4eec138419d83224d3c5c08b5305664dbc61b8b21153204849b587df10461d2c185409d87360264153938b03224e4c1aa8c3316a62c8454c87e31701026686a8fc70736163c0c885550f6a02641d682a107920ccc04e8adb186630dc9aa89b10c9e1dec1cd90350dc2163c0c890cb039e06740fd837b04e203f43e28169002642da0cec19116a62e041598a99074e056c1c1819d02d2042416a88170fb6209c2ab90d0833b2e0454c83a7051e025c97a8c06813b17a43368629040e1c7413b80fd0f8a05a40058fb881331ed42aa8fc70c6e43543708b81269e064456d8b53135626bc6198b2115324dbc147838303fa0acc0ad80bb24f64ba43ee87e10ff6205c3d48809201a087416a87770ef2095c04e8099033a042c0df47b587364e2c13e82a115b630cc5908a9903fa02ec91e47ab8f6a08822aad0d507364e4c8d38555269e1b840c88adb16a630cc5908a9917023064147838303fa0acc19b810d25d21eaa5bfc7dd10320b525a8c0091d8915561cd91a706aa4e4c7e390d50bd20eac9d1827d15b626c46198b211532306499e80bb0aaa2fdc327877b206a2c7e393876e95b302b40b4480b83062eba403c34d07364e643b747d5869a07440fb81f1007a06e2163d3db218a0e340c88a99218e4e4c1aa82c7054e0f249c5839d0faa2c7c5a88c3116fe1f8e05d828902420cdc99847d582b606443ba8b2116a62e0405d936b070a1dae1598121066e1f743ef87a910460c1c1239330858f30e41c690c727262c8499e8adb03fa0e1c0c88b530eea2b6454c815b18660b1c5c082b30f521f749b542c7871a431c9c98b2103222d4c05d87d50d3a18fc0fe838706aa056c1d5876b058e1f343ee80f3029605b2163c1fd070e1dd43fe87a9058e4b523eac63f03fa0e1c3ba815b0faa0964403880b0ffa22bc3f192d502e60b2494c476b81761a5c87486e127ba1cb43b550e9a1d21cb49eed3dd1d3543a63ba815b26c205b40b9811b0aa20cac3c282b121d14d863ee87e10f522024158936104ad4f7661388a102463c829edc183218945be81c916ea7b3437438853d783ba08e2058c1a90161278e1cc89e2a7670cd494b517d803600548be49a993524ecc9eac39906f54f4e1a68328a7a3040c2b853cf835608f241bc335106d4f362f7870ea79706ac0f852d183364b429e4c2390c5217b433453c78122117a9e2c0190026034a9e1c5b70e154f0636b870a816302c411c5367a6ce4d129dfc6dd09e20b0a9dec2b305a54eee11c92e703e54ee614d81cb076240fa8a6c76f229a1dc29dbc77d05820dea9dac5c50b961a0a9d9c5cd00420b0a9d8c38b27254ebe3708784a05f0acc19a902ea4730e6491c53ad903a4e829d5c193032a07c29d4c5b70d194e9e0d58710a74b1cb43b753a386960f228d3c587234d4e8622b84ad09494e7e153838b271545fe1e6917ea73b0e7c5c053818fb64e029c6c58b27194dce0f8937303ed4e6e19f8baea7331cac2645397903e209c18381fb037609c29cac38f27270eb4150939186aa0f229c7c38f0f194e3633086f70f1113262c5878f0f1a193c33084c8a7170eac58ec34907912b661478ad916394e2637c8788a70f001c069538587422eba414c5870e1d206e40d8828a69f4d3c590538383a207d28bfc06122fe08629c0c83324994de69bc884ca6ff19d431b86c0a6fb0e9c40f87db060e05b40dd80b704e14dee05e919ea6f30dd49295377866a2e029bac39f24994dce01e8278a6e3072c12190b302ee21329b7c33706822df29b6c31904e14da63778d8aa6cf066c169487585ba15ac869483790ea20dc1df5271874e49c27a0c5b50e1504a6094859906163d040b8506d854a41b2817c3bf205e0b4a9b2c6fd0ba14cfe5c09325986e1c64613504d839e09ea78ace271b5a036474c47059c364cfc74341d7a6964c9405a41b78c1e1a0a0c8cf15032206dc826818b03ae435437d935883af435438286f5072a3f1c96f89b105460e543bd83b5206a163c8ad9249039e075c13a8169228e3ee40d681f2a6af0dfc110504d869e41329a6d0b700de018c226504d83220eb40db839520990bd617a804705e54d2e00880070169470e1d6904c982f1a2420d91c297a7305c5e4854717a54cee89d90e0a4e71f6c08d816e836f06dc93981910546431298cc40908a14c5610280a923494c461cf83bea61702d40b45273836e0a840c850c7a18e30e28b4c5e90ce106de8b4832f06a606da8b4c34f036d40862cd80bd096e4d0a5bac27304ea08148104a9196ea04940908a90a0b304240b447398b8e16fc39c44838fb2))))) (q (q (q (ReplayFast.packedGroup 6 0x176420f9134a7d3183c0f946058a2a181438f53e78bfe187a8abc5ff22ad4db61ba936c8c8703043214fa1872a16047d045258a4a3902878c061049a3bec8788292a3bb1cb409c5103804e4772423c6092205177e2348031108e177a9f2c56b0ac214325f5cacf0c8a2faa9f1c59d1d9d4f862c2850ca7bf0e3c3c553dd8b0605a29edc57d2045475e8cb86690efe475a9ddc65b26054ea61c792de9ce30304738531385564c4a986c29f26194b4e1a992d2a2db01548b6419f80b6067a825c399209547ae1c991ea9efb01cc7be4bc380d62f0a1afc38306bd109e0308426a7471cb4296539b86e615c29ccc3a1073e2bca9cbc08b06f54e262f783fca70f16544ef538587464902967c0bb259d352e6a380df01b6038c6a55383876e0dea6a0c0eb01d235029bec6150ba14dce07480e301d635029b7c54915894a562459294a6d70a045605367850a0a2c5575365814234da9afc019001602d29adc19326b54a361c9928ca6b7065c11d53558a862e928efc3ab075a204a481cd491b3603a46d648c18b72477a45ec903118209fc45e490385160a1448151a38b6a468a5e7c54b0a7a15245e7534f8012001c067533d8bd60fd294ac5eb25294ace0bb8106939f176491247098bde1c224e6c9cd139d29fe2a585430a922f2a51ec5750ae629fa51cc39313a740d4959837a939f28f4524828113a527364e78a39050a27324e7c27f0516273a998c53d1827152c2a18c12a64b366c0a98ed0a52700449494d378c8a0e1c69b42518752056c128531b8dde4d9298bc5cd0b761c3a981c587271149ee93d8180a5d3161c865878c84a31f6c40f882702da094418352e585661ed258ec38d16391f8e1d387e2a5c717c438552d586920d3c16152d18ba2003c0dc4243869a072c121884ca55717c438852998bda06e2745c5171d154a2670a81b90bda123293dcff506f5431e863935ea4c70cdc72e526185fe398292ac1a9263548f62c4850e9feb0c747fa4df79a96054c6fb4837873e20da876c009270d43a6004800701a1431e00c8013019d1b6681686d90ae1412e33186f70f1540363ae8f529feb04047c6c6db058504a615983a702513b162f4871098670e5c9554c3182424df2241c159090605b258fc589072e02b492a480780e2417a3fdc0bb24851f563e580f28ed716848aa42c787564e8a0dfc38f234d02660df92e30131089e1be82d4837f06fc1dc819116a64e6c0df8c33052206445a9837d135a26c4163839b21aa3f1c37086f70dda089c3b58b210faa48e40ff865117ee174425e81cf100e4e745c083bf205e20e40cd87cf047207cc04b92608fab0e6c8d38c1921aa1b84148819116a60df461887fa8ed7089c1cd91a718323f1c86a86f70dc230cc148819116a60df44d689b107724e141df88350ffa20643ea8651100e2e04159876a900f0d3458f47d59f8e18dc86a86f70dc20e6c2c789ad13622d4c56d900d012e02840b48bf70212132416a87d505662e02113c39b234e306486a86e118660a440c88b5306fa089c3fdd39d0ff62e02113c19118660a44113829b15b63f1c31b8b5306fa26b44d88f8d06ba3b14403885f17ee200c9314f8d832230cc148822716a60df41df883510ae3b1614d8adb0736469c60c8fc70c6e26b44d88c07100e2fdc2bb9288844f43543708fc70736163c5a9837d07722c84157938504620efc0b488350212206416a82b3044e2e02671c04704712ac61be837f1561338615e809c9863072c1a69372910b063c44281c297d308c415747fb85660efc3fd883495cb2b9419a8aee844f435437686f70736469c7e3858f0ef60d34157822d044e08c4328818b02d20ecc81a837b057a0464007803b270617424d5c5e521c506fe04c81bf175d22ce45985568ab31c942ac49a98e4a13bc296480b8e4a1ca47c547fb90321dae08682d48daf4d2c8d645598e524662123c247060d154e30890ec88e300f487042bb8b6a4ea20dfc19116a60e34156938b037e060c15d92df21aa3f1c2f486370cba1dac83683330ef60eb4324858f15320b4c5c090350dc22b6c4d88bf70706028436b82b302b64b943ee87df1032215c3d4882305aa15642a9877702120434238932518320f6c8b847e38fbe208c3bb46d783f60dec36b93030ba11dae0c88b5315324d3c56d8b2117ee07f4140838301424ba47c642bb83221dac5a9838d055a4e2c0df8183075a41b41998a9905a60aec0ff877917020acc090937d102e22b461c8c370fc60e14372863726cd0b4e1d38b8085770e34156938b037e060c1d6906d06662a649ad82bb0c6e2e0456d8c39186e0e0c37282d30fbe208c3a5877685a70484159815b21a205b42a880b70aae4e5c45642bb86664d6c5c082b315b630e461b86e50706056c36484a7180e02f494787dd0fc220643d487cf05a6083415d476ba6b60ab40c181bf071a4e2c0c8934f16422d4c3b586371532056c9b587dd115e2e0415987b515b6197c3f147b583fa0e0c3d4476b871a0ab49c581bf03061dac5908333269e1ed456d819116a62a640ad936b0fba206461c8c3717021dd41c286e505661ea496882d28f6b2c849a78be9050207f454c80bb20964daa3b5c38d055a4e2c9a781bf0322060c1e4837116422d4c3b58adb0ef21ed431b8a9926d61f7445787e3987230dc5fb83850dca3fd23dac2ad071a) (ReplayFast.packedGroup 6 0x326a127c1bd03be07a40f587470d3243941278cd3080e144c45588a10efe0de41b9860b16c61a32455d3f712ca3212450c1df19a61d1c872917519bd093e0ef81eb199e07a43a38699082a2224431803d06e60ddc1278329110a22840aa8c9e914301949168409010522160ef83d5007a1dfc3be85630ada064c2ee85d119a217c40d78cdd006a22ac64f424f87aa1dfc2b785690ac6064c30888310aa6177422285ed0be2334466a8cd908c633720dec1df03d207ac3a38699082a222443186890efe15bc3be85690ac6064c00081bd049e0f54308852b0aa6177439e85f105f62214668915919b9221689881c3048a228464791591931093e0de800103be07a40f587470d32105444488630d121dfc1278061110a27bc4fa824d2432346a4fac1c305f6228a4f7c37906e609cc30585dd1a1217648f884f7080a456465290831a39093e0ef81eb037a00040f487470d321054444886306f20dcc12782730c16177466892130c1617746688cd300b63214032877f0efa064c0bb90b701a21a0c633801d249211a42f68cd8849f334c02d9087190906f60ef81e903d61d1c34c8689037a093c4428cd300b63212442d13100c23242127c37706e6093a0dec1bd052f0ddc1b981df03d6093e194889a837b22140ef81e903d61d1c34c8415111643f4344803d06f20dcc13881bd049e44c464d83011919093e6678c85049e335422290e0849f1acc071833b052d06f60de824e910b0ddc1b981df03d60ca400081e90e8e1a64344877f06f2221413889ef049e44c41268b01192d093e3bf8c85049e2c0466d49ef83862bac642844519aa038c4f7488587aa0ddc1b981df03d60ca40f487470d32105444488630d121dfc1bc877d032622140e188a304e618342f189f50ba2111466885ed19aa219c66c4b018c1a1a32442c24506ee0dcc0ef81eb0652228a34cc68906e60ddc6668ce50bfe032465886991112218c442832919ea0c048858ecb19d2339467a874f1602339c2218b669603000401e8eff0006456465084f719e60bbc88e48858d12339434c888910c6032465890e50efe15bc2b485630326221467483d50c2220c42a985dd088a17b42f88ce719d633bc2318cf2910b33940648cb104323b2c423824505f6144c8b18cf10c022594644469983261a623a3c1eb03d2077c0c988870e8e33b46668ce50d33221467a85ff171233cc3bf90270ec6339c3119165110233bc3058a0519e21a6467548858bfe1d3c311861f22ca17646778ce70bba2814675914510831a64674860d19e11d1e443884103d6077c20a8cff19ae1d1c68b9145110924563bf877d032617742e88d0b0be200d4697488583be07a40f58887082a335c42087471a2e182403081931a6222140e287f710a2211c2898ef90c16177458089149df3335c3048061038a1fdc428884706f20dcc1398d2d0c02324c06a81770a2e32ea48ac77f0efa0dcc1bb873d0ba20c9c67f837906da0dcc1e483bd122a2d8e4b282709603077c0f58887082a342c66b88410e8e345c3048061110a07143fb8851108e144c698803d0efa0dcc2b183770ada16d42f881af0e7a34bc1938035194e22ae07d88aa910b34c40ef8cd70efe091412692191a5917763bf877d03260f4c2f985d088c7177427c846307c11d1e0ef8cd703d607a43bf83790ade15a41b985630ada064c1ea8b631a161d1c69885530ba617b42f881ab0a1a34ac69784f922b20f84018846108c631dc6909147088a09c4649824b16011d1e0ef81e903d62d8c68583cb07aa335c67f877f0efa0dcc1bb81930e2a181c1808329214617442e985ed0be234ac69787470d9a2214696921119ae0c04303806903861fd44398ef90e3d221612686271109428e66b830106f20dcc30682731a5a0934575840915da14640aa8cbb245a329a5b1c3d519ae33fc3bf83790ade1df42b483730ac60ddc0c985f30886154c2e88d310652183418082731a5a09345754415807a1dfc2b7877d0ad2158c0c9841507aa2d8c2f985530ba217dc3069207239e1d8c31190b50d6634cc8e38d2496c71dfc5b18ccf19ee17fc8f0910f1a061a3c8f44b6387aa1dfc2b7877d0ad2158c0c98b630aa617442fb860d2146343c689874f2169428e2ec91e10c3e1d3c69e4f799a6647846864b638bda17c45b185ff19b2337435390a296c7473c5c48d34882b1dfc5b193f927fe3de41229401280633449fd910f0c161052a01d4031ec23422a01c77d00c208643fb8851108e144c7b086b10c4622dc39f8e571a2550069ff8f6119ed3de69ff8f7919ee4ff488753ff8bfa17fc6694f798efe4ffc3058f790d094ffe9ff8f611a254ffe3a7862327fb1a3c06b53fb99a6334466f874f27d54fe63bf877d03260f4c2f985d10bee182c9fc8ccf19be473c3a78cd90c4628143598cd4a7f3481c8e787630c461acc9fc91451a32281468a53f9804a281469452079a0e46ec3a685d50c461acc9fd4b6396c633e468d876321692d8e2fe8b631a06473c699875f1a1e281469286b3240d1d7e3af93ea96c717f485a869b23c218742ea8b630ebe33da5b1d3f916c61d8c9fdcd01140a33ea9fcc763199d47669fb8c91190a476464b53f7a1ca1a248988cdb1e8a334a9facd171a16108462c53f38bb2175c68853f19ed213347bd4215842a438a9f7c14d1bf94fb62f793daa7d7)) (q (ReplayFast.packedGroup 6 0x54465241c780a2051c1b98377032631446678053049e33dc2ee822d19f2071c306832903ee33fc68186270bba18346818cff0bee014c2388cff087e3dfa116c22d19fd141e4288e72845b093c67b85dd0bee051c6288ccf00a6014421681f70a7608b467d8f7f110e223c34490e5229207147a88245191a01ac8c78c6f004e039c03e422d885a1dfc3bd850723fe340411686bd2599141e2168053110e1a2487281c5080e091428985071a0618045e18c8c849f333c0a38c5100a2093c67c8609084207dc67f871b1a061804646868700d61084304805313ad1c6e2ec814718a21084304802d00a614ec30e91571112221c447824510c643948a49213227a01f4256850719f514ee34788850d463402127ccff199e064c028814718a2014c0e38d070c0e0ddc1b9832907aa10dc0fb824f0c1a340c29d8687a21e189e3478691110a340229dc05308e3221c34481c51ebe0914455424f8bb2181c0a38c51005a0f2c029818f0efe1df40c985d10bda17c40d78d011a0a11c43668889110e21fc43186890c4e219c0e28d0319f6091434341c787aa1dfc2b7877d0ad2158c418852b0c22154c20d873d0e66174c17d873f038e33fa028c14700a2093a28ec5ff00a6275444344718efa1dec2ec84370c3e471439f92e31a090a5e01385d51125014614b805108e2228414b805108e21474435871b110a1d3c2fd8471231a1a24443853b13e91c6e3a785fb08e21a3c45b86230c3610f421b842d0b5e17544f78301231a1fd4439871a93df33546688cd3241e336245bc8870d124634435451d80a20a5c238886b13de147402988b7087a052c65f86bb197127be28e888513de17544fac14b197927be3a785fb0c36221c34489ef231a2ba466d49ef90d6014c453451d8e9e17ec347888513ea33646568cdb0baa2ba430f888721ca14744f74ae9885a27be4f78cd293eb1a3c442874f0bf6014c8858689110e052c65f8cbd22ca10b44f78cb6910b1dfc3bd888493df1dfc8f44471828e31646268c4b0e9e11c44f789db18ba183462a842910f927be8a18689110e1fd443983010e9e17fc30d85af1c21276e3bf877b0d1e1a4462d8885845a4b32238d1430d12221c2ff81470efe1df40c985dd18a617649f5861b18aa1a3c1ea85d10bda316c348868318b901461bb8373064e051c3be805108e231646268c4b18c217fc06486110d12177439a888718a614de39f90da88e321ac23886110a6d11c602983d50efe1df40c985dd0ba2174c2f884711142276c442873c93b7330c69f8759243922162ff80530efa15a42b685310e6a1cfc90e861f196a330444288889143052c65d488590c613fa238c43f05ff10d4685405186ee0dcc193814708e217740de80510efa22144508c59189a318462982ff0e6a176439f81c69143052c442c77d1976330c65b8cb527fe1cf439a85130e7e101c8ae93ea88e3051c2388c4d10d7052c6564471828e11c43058c610a6f052c6614471828e01441bb8373064e185c23882ff02ae312a238c5690ada14bc23885368a771754348861a8a6f051c65b814b18a911c639b873f0bee47b43448887028e14ec29b868f08e2052c3a3c42918b111c60a3862308e114ee39f8c4b197632fc21690ae8a6f14dc0a58c5c8a6f2e0c34b84718296316214bc14703ed093e628814d196506f60de8c53085634220dec41d086a31520a3c1df03d207ac0de841b049e0a5c0a38d9308e1125e02c849688e30ddc1b98327083600f41bc877d0ad215b429784710e7a17cc1fc860b04e614dc2148ce919a632dc68d82ff0d36093421c8af115da3454268853b15dd14de2148cf888c71cfc4354147852e093c0de81eb03be118c2b4856d0a6e0ddc1b98327083611c42148f6919f2334c65b8d1f0e8e0bfc28c814716f23294285876c818f021c06347478e9a1d8c683469995ba2c8c13f8bb088e310a42198d08849f06f412781e919da07ac67f83bd03be335c0f58cff19760bfc1b9837903d200f40de841b06ee0c9c8bb827119da324c125836d07922ba2231c1bd00d2106c76044158efe2c0214bc1bd049f106c23841bd837a093c14b8d16849f06f43a3868903d633fc0ef8cd703d233b41278cbb21ca018430482191d96211c77d815d048a0bec450851322c634b214bc1bd0e8e1a240f58cff03be335c0f48ced049e32ec3be82971926092c02c815d0382442c2fb82fb13ea34c214bc1df03d207ac0de8ced0e8e1a2467f8cd7049e32ec85c8296849f1dfc02e89db05fe3bec2fb81c1242234b20dec7470d1207ac0f481df0efe0dcc1bb8699082a222443181bd064e093c2ff9131110a1df42b4856d1966320c03189ef1986118c65b852f00c21cf477d860b197d118e3bf856f0ad2158c0c983d50c22154c2ee85ed0be232d465e8cc108c632e422282f893df15a42b687150602451429881c3196e09341f18cbe910b01744ed9143038a3bec6818d07048a4862127c1bd03be32b40f5814f199d06f60ef81e903d61d1c34c84151112218c0de85f70bfe22149ff41bd83be07a40f587470d321a243be81bd049e44c40e291ed048a0bec45089ef15d718444fac52b0e7927be87286891df647b417d81c5048a44c42b7877d0ad2158c2b689ef0e7a182c451909293df144c20388a31921228617d81eb114222ae4518c8c91431d1c344910b1146) (q (ReplayFast.packedGroup 6 0x4742ff80511df607040a18d250d6603ac11782e705ca34ec65485d7005218748e88a1e845f014c77d9131192e17cc1e985ff23da0bec3bf856f0ad2158c0c984271a7a154c68d84e5220631ec16f8d3323fe221c8728847024a32fc035822e89cb1ee48a490e5111e211c31185130e7e1cda213c0531df644c464b85dd0efa1dec38a91430c2e32fc037822f18f6440c8a4888f238a188c69d83018e7e4b8a117c05305be0224699909923fe03ec4478ca9229200a403e41438382047489885dd225a09142ff805323da01443be877b0c1608bc18091030286109c12791c508e2141c16f8c7509ca31f2283c77d0ef6348c69a84e58d6629cc97144718be61dfc3bd82e7034e34d463e848b0ce1109e08e80510bfe014c8f6913103821774305822f225a091418081432286440c17d888721ca211c289871901ae109c1a981a7069e2b8413f8bb8884f01440f384710fd2109c631447198ca109e16f86c88287014c88182fb193634a463f86b301d601f40148cab05ca0b7c01291ff110e43944238513024a050c66143018bfe1df43bd87b922924394447884701ae1a3c311861d0e7e1c642eb82fd1a7d08be2ee860b0c1a44c43be877b1922347c68a91430d6603ac65b822f2292223c8e286231a3a1cfc17ec2e725c508be0358053220601f46398029011208bc65241c180a63bec08e91310bba44b412285ff0382221c447914922060bf4306860b0602324468f8c73228602247648cb68603177408e85ff2262014c77d81c1110e223c8a4910305fa182c87291ed05f6211c28985ff142e054c7398cc31956050c64d42fda1ca17cc64b8c7b1e86022468d8869142e01ac65f41c180a63bec2ee85f307a6047402881e7028e1dfc2b7877d0ad2158c3bd8193049e070430585531a66346c23f8671112e4a8469d876525c5070612780531df617742f9877f0ef60bf430681c1004a1adc90d42fd8bba185c9078d32849f1a9c8ff41c18bba44b4122861701ae1a3c3a48622823b01440f3814719da316466b824f05fa047418085dd0bee18343058d171a6221f465d85070fee220c0e08c928603047417e8051028e316466b805303ce33b43bf837906e6342c016830104e2324c34680df0bee43aa180c051028e316408e82fd049e335c02981e719da0c040e087f72292440c73b8c768383014c0e08d310c0e47b417d889a83831dfc3be860b206e1a3417d82450381047608e82fd00a2051c62c8cd700a6079c676837906e609cc6968efb0fee45242138d0b005a287c06f8c93210e053465d442799ae014c6768d2d1df61fdc8a4910318ee214430185f31e86345c50b84711975047617e8051028e316466b805303ce33b469080eb023a34b477d86a10fee47248a4820b00fa00b40148d0b194e0bfe1728e14823b01440f38d2105fa093c66b877f0efa064c17f811d07aa18342e886830bda1b2208ec1e719da051c68b811d0bba03e42138d30823b345c30481e719da051c62c8d2101d6014c0c985c30c1634c443e8cbb084e012c2728a1f023a1ee2272c06b004e00a463b873b194d109e68b8c591a4203ac685844d005a109c5ef42ff99ae33b43bf837906e609c4649868d0fe6183468b42fd828e316417e82fe893f1dfc1bc83730c1a178c138868c85fb106c0a38c59093e3da40288cd7028e31640f385630ada0bf470a82e705ca1442127c24f06030c0465d449f8856345a180c147029a3162127c051069a0d4c66b814718b2079c67683011a1600b424f8435049e287c06f889b1925093e1ea814718b2014c3bf877d03261eec3dc88630d123bec696860d0ba224542e981b1194e093c8c4449f98b2342c0168cd719da345c9fa86091136324c0ae80df0fee452450f447199ae014c676837906e609cc6968efb0c021fdc649914900d6440c8c78c768603335c1bc83730bba385417e8d170602182c1398d2d085618044518c928603335c69882fd1a2e17742fb805319da39cc429912b11060714649824511450bf610585dd0be6014c676860d1a5a0bf463b82351e8634ac690869501d6472217ec5dd0c1a34b4105805319da0de41b6809701ca08fc8e4920f0d4234820a1c06b01f6050a127c4f7223903e63be87330e6a144c17d80f8838f42a48bd4051849e014207cd0d7108d0146028814718b101460e38051028e0dcc1bb81f708e2093c6268c530bfe176407c8c5505fa000402c8c4721720ca4630874f0602127c9f3861b0836276c2f18c5c893f051c63085d90bfe1df43bd8889110e218c3449193038609143f485130e3e1b342198eff18be47c462485f10c4d0bf60a380f918aa17fc3be9027110e1a2488591ed18c20bec57540f9828e1d7c2ec841f00c2229c63083cb0bfe063c621811b0ee62224443888f10c61a2487281c523da101c89e824505f60bf4289859722c63174300849f0cf2311c43f806b231e21a42728c45010a00c43d791f121ce15dc91f886d01f200d4368462789ee0bbc3884471838e055c238453b82a6327a238c471028e07dc0e38051189a01840a385dd0bee10a43b1914518c2182c62e89db0c02188c6238887023b1a248728ecb038a047420344718be60f4c0a381c70efe15bc2b483730ac60ddc0c9824f189a31542a9832918c21d3c18085690be6064c1e985630efe15bc2a9876f1709093e0ab81c6845b) (ReplayFast.packedGroup 6 0x183466f827319b61a6c0428cd5241e3d0c11f8e1505ce0d4c1a78cdd0d821d0c34c408581d610f42ee860d19b615a41e981930be6158c3bf856f0aa6337c3a690b511121f040a68153195a327c07d807305ca426470a815f010a082c6338027014500ae2ee804b028e000c626805103ce333408e83ff00aa10b4015845119aa1acc07584c70932336c3058cdf01f31d348f38e728057000c028811d03ce33340a38c4d085a0ffc2ee85f706f20dcc01580270052319c64f84811c1633742eb8897110e43948e58e73142e144c66f8cad0c160c5c13987e923b100ae001805103ce33340a38c4d00560394633815f0a7500ae0018051023a079c6668147189a10b402a85dd0efa1dec879807d1ece337c8a48cd90c16223c23f8cdb112e468c85a8cdd25420c02001c11d028e03e40018c55085203e40a3811d0286221c344805103ce313c0018c5500c23bec62e8219048a07043058c612286312c2ff9131188e070c17d90e50056211a0e0c77f0d19000e17e80f9028e04740a188870d1217fc3bf877d03260f5417681c10c1a10542ee85d1048a314c2f881c5000613e462f41c1828e04742ff80f900a2079c6278143110e1a240e182fb0efa317477d805d189607045758c60838303e40a38c5d00a2079c6278143110e1a2477d8001049a047434d837906e609cc1768287112a17fc38a87670cfa2c9c0e08c5b0d8e483c62942ed81f2051c02881e7023a0a1c1a9841b06f20db4219843918a6315c2f98f4323723852143c147023a17fc07c805103ce313c0a188870d12070c17d82fd21ca22241438c5f0bae109c62a82ff083610cc21c8c5318ae483417642ff98be0bec2318c610d9a0f54431818f0efe1df42b1877b0ada064c17f85dd0ba2314c28685ed079613e462d887f183e18e41f042ff8c1a0bfa231c77d26a1109e030842922ea211c8d48c6085ff313c1bc837304e631741268b2a8387070c7658245049a315420a8c5c85fb051c02880f905fa04720a1c14700a203e408e814305fb1cfc143875318bd0a1e3be877b05f9093e3bf877b0d1e1acc3538c572436316a0a1c0f9028e050c62985f300a2079c627811d0bfe1dfc3bd824f22ca188c62d868f0d6619a423f8c56849f03e40a3814318a601440f38c4f023a17fc20d824f0c36175462d920d0872315a127c6b30d4e315c9068c5a8287051c02881e701f2313c08e85ff0bb2050c62f875327d6187c30d8c5508361a6c24f8c5c845f1d5c86d4143823a17fc028877d0ef60b9c29b92e281f3047402881e702861fc43448863110e08bc28e811d02861a244438287085a01440f3822f05fe093c3fb914900a6440c2ff877f0ef64fcc30e868f01f2471463e84271a6903e608e81430d12221c143842d0bfe187434791350e7e014c02881e7045e0bfc458824f0fee45248818851108e144c07c84630e6e182c1a28f7905be31ea231c77f0ef6009463f8427846a4b3207cc77f0d0603e469e42ff885a339c2728426845f0474143842d02861a24443805103ce08bc17f8427a3b633ca17fc05103ce04740a187f722921a244438287085a08bc0299103049e225c63e847105be34d2117c77d0ef60b9c971822f0e7e22a2143c1430d12221c3f88863023a17fc02881e70efa1dec17f8601050e0b9c971822f0e7e118a143c5dd0be60f4c3bf856f0ad2158c0c984270bae0a1c6798d1d087a1acc2a986230e9a34fa17fc2ff0c0314749f986010c4e00b421b854723e1189e3ab8d108c0310fc9f3451d8efa1dec17385f10e224b8c27b873f0a0e118c67345078bb210dc8c44463887e22a217fc4a70efa1dec17f828705ce4b8c117873f0d6210fc31142ff8bfe1df43bd82ff05ce4b8c231822e85ff17fc28382ed05fe11046744507a41e483468e841b243d0bfe176841b0882093c68c42ed8be60de41b685630ada3da41768511047e0bfa213c427087a18743598840884f1dfc2b785690ac633ac68a8d270aa618346948d250e861a6c30d4143823a10fc0a142878baa175c69a8d27241e34720a1c11d00a2079c3be877b0286109c14382e725c61cfc27285071151139601681c0850f014c02881e7023a050c2138efb226217fc8f682fb225a0914143850709ca34ec64c84151a3a228c28e8cc08a0f014c02881e7023a050c213888f2292440c4438efb226244b41228d0f191e31c40448507228632d4035841510d23422283cd0f0efe486468944e580a2079c08e8143084e0a1c444886323050a1e9f980531df617fc8f682fb225a091430e861f0d1e1cfc28391c50c0200b48968289050e287c3dd886309ca4622300c77d1a2640dc687450781ae34ea272c77b0dce1b8c5dd834f16b1109e2ff8053031e339c01685d9038233cc90f85d9005a0f2c444888f10c645249099189006a01f427b8ca1008e0b9408c80f70f5a026c0af8c68838317643be877b05ce17c438892e309ee1cfc8f8904327cd050e08e805103ce1dfc2b7877d0ad2158c3bd819307a617cc2ee81430382109c306855319e233d48e28cf305ce4b8c39f90ae884f070467491db19e608be2f9877d0ef60b9c388850b02a632820e0c5dd110e43940e08cf10c1a182c6748e7319e907067af8c89110e43942f983d30bfe014c8f682fb225a09143bf856f0ad2158c0c988a31962450c0928cf52396154c674414380a6)))) (q (q (ReplayFast.packedGroup 6 0xf4c0af85df09b211222efc43d1f8e17242dd866d054e005c00e8183019e003c26d808305fa232c48c89690512351a21ec2ad21aa3f1c32e839b0b1e177c0b4916b1362170c21e906d07920eac89b443da1aa3f1c32e839b0b1e177c0b493a9093e1dec010800f07820ba408c91a7271616ec17e85c907aa0f4c00e80fd06f608243688449089e43ec21e81e504e91b462a5896a8d33196c7e3435f86be20d2348c3990cba1e2a343c3991cf919f60fe864781824aba31cc4ab1fc1189e2c3861f8cba427230ec81b05a118062cd815b09be49d49c245df801e00749d492eb016914761e983d9247913fe1cd816889f3162c61744a18b0e143a24fc77b0b1e40b2165c35325810a1e14e9048838b0f4c1ea85530892071426682fd0b92170c2dd800f003a0a1c3bd836d06f2000c3418669093e08ec05a82cb09f2272a165c003199634ac6998c79059633ba24fc3d307aa154c22781ed030a154c0e285c90b760f4c1ea8449099a0a1c3bd86690b861a0c001837906da0ddc00b85cd003a034425089cb09f209040af849f05e21c443b8851d09fd17762ce852c8aa70bf44b9453b8e221dc229bc9010176249a28ec793137913fe4da863d12f913e627c897b0c8a242227cc63d0c7e2412250c3d507a6325468c8d0d1a5634cc680805b09421d8c6f944e58b3a14ba263c3ad21dd127e1e983d90c8d11c62c084638b3a16aa21ec017003a467217ec2fd08360852218c9bd0f4a257a17ec2fd07a60f54213c42b087e10d47f442fd87aa0f4c17e8415883a10a46dd43fb938a0f863ca89ca860326c417fc9bd0f32272a17ecdb705db10cc6e2428787ae0f641434297855a4e42143c5a9049f169c2b8422f886e4cd2116c22d1b6e108c6dc422d885e10746e14215802e003c04141c587aa0f4c26984488387164c4ca41c1899e4a6a0dbc039254d06c65048431141d06b6314862d04ed051e2da85bf0cd9050e2ed861c823b178410a40f98b024e3a051c6111101021622191b48057418c0154051a2b2410c117404f8c1e1a32026cbc70cee2f6a01ac18f22fd00ae3bf860d093e1aec3414003800600ac20d9063023900ae015800303ba028c0e1805119f2345c0db804d0bda17c40d881af1a323474116824f0c4622244318507006a13dc88e8ca4809b07140e180030056014468b85d903b633a40ee8cf9014600b40a1814701f207040d68287052e346c8f08889111e218c8a4921300fa052c230804d009e32dc042911719210a5e3bf877d21fe33a467c836d06e60f241de88c4850f34643bf856f0efa158c63984950bbe085c2348d1b120a43fa0e0c14701f201440158d190386000c68b85d903b633a43bf877d032606e496880430c1e31cc2ef8d1a81f3000c0ed802b00a2077467c80a306f20db407c823e828f000c01580511a2e077467c80a3038600b40ed81470efe1dec0e0888910c6141c909814b09ee11840a88cb70ce2329492e81a9223907060db81c10056014468a800303b633a468b81dd19f2070c3bd862323c208b468d81a70d6e41020dbc02b00a2000c0ed8ce91a2e1dfc347869b036e346a116c77d0ef61cfc3ac92e31a390716028802b0146000c0ed8ce901ca31cc0ee8cf901f3057c11640518326000c07c85f10bda18540e180a303ba076c0288ced19de07143bf868f0d221a0c678405180060774051819301f217b42f881c30c2a0142127c7590c4622244318035052e052c64e815f18c901463bf8051038a1a3c353869b0d0634ca0e2c02d02ae34143ab8e4522b1070e0a180a3000607740ab8cf68287028c015800303ba064c0a141c18006051c08e86150bba129c30a807507f50476051802b0006077408e41438be603e408ec15719f103e63bf877d07aa4df2051c02b000607740ed81470efe1df40c98c5918aa0f5430a85dd0ba217c46288c5f0eb2314c2b1856d0a1a13e46278c5106da0dcc1e48771077a2e8a042c37906e63ee413b402b800607740ed81470efe1df42b4856d07fe00ac62c8c51189e17f4042876301f2221c8728a171896047462983d30be6177487f81cf03a2184c62e852d0145047600181470056021462c81dd18a21d8c1ff85630ada0f6c227811d0be2317c28684f90ee22f2a08ec1470056000c0ee83ff07b6113c04281db0326314462c8763189e1dfc3be836d06e60f241de8949171a42c42e840f9a26a4fac31185d3049e314a051cf450fd2311a042c1470e8e00ae015800303ba01460ab8cfe8057055c001802b0bba184c3bf877d0be60f4c87f842d03ba076c6728d031a0e1a6c07c402b885a17f402a800303ba076c015815719ca33dc6828051035a069c7b0802d1112223c4319149242601f423080e501be31bc7dc8c8c80a317c43be877b25c61c4439f84f727d6410c283402b885a17f402a800303ba076c8b68cf71712221c87291cb220a144c67b877f02a2052c6518cb5064a01c407d9123027e45ec9b881d1191e1a342508d0e8007051c02881e7023a000c6668c4d00563344042916d19a502161ea84370efe15bc2b485630326021466f85530bda17c466c8cdd0d4e13fc3ab8e44810b10dc2ec802d0efa1dec2fd874d23763bfc4448c9f10c60b94283915909ee4aac66e402b828e000c626805103ce333408e877f06f215bc1b6856906e6158c0c983d30be617740158cd30aa6) (ReplayFast.packedGroup 6 0x229e278812d0a612286994800b21c122562ca92ce91270e543c644c59ce22242119c22904660dea212c09911b5010621284c521ea44f2007c0890082003a393c5bf068e0adc2e085b50e4d22161cc89e32096413c3288494893f182c8278629093d220e037841290ff18a43068494891f0fac057848e90fb164c546486d817a115c256922e87cb16741f2486b808a4a541fe85ef0f21097e315808d08bd003e007825e90d3003c96d4867801e274a423c00f1471210600792e89063003c964481b801e4c6a095c00f0255156600785589017003c40544c9801e13223fdc00f224907be00781ee8fef003c95c47f3801e39ba3f8c00f25791ef600793068f77003c9234773801e49423afc00f1f151c9e007926a8e17003c92446d1801e44e2335c00f0e4d177e00791788ba3003c8c545cd801e456a2e4c00f22e5170e00791988b77003c82d4553801e443229bc00f21fd147600790ca893f003c8614495801e1742011c00f004511ee1c486d0887b41dc2df845e886301a43de43fb807e0fda1ecc083007605a21ebc0692359095612a805922ad0f4e3da883485c3000c1bc836d04720b843a7404d809a2c0a1b2c5b50e650c6e274850c860305a42878511008a17bc23d83f885ff003c11f823b011241ca17ed295279a1e4210ac00b156507165cc87a317f500762a18ad2801f07144d8800f0ee61d7c218839b25be00720e1c6371f8d06c639685de804317640d8400f801e07144d882ff0042154a00bc3ad053a40fa007c00f05560e2c10a85c30b76005c2e681c3058e0bf4830835527224b4c98981f7073a0ebc47480770ee21c4428e8109120214dc4a3893502420cdc24142fda762003a0e1c1c513620fec0e2843c83830ab49c54021837e1eea007c1c30b1e071421e81c1071a0bf42e485bb0042003c82790d50cda12140b4811906360ba48e141c385fa07144d883010386133c2a4897283870c040e289b1042a17242dd867111d2060c0e190c106c907062e481c10b760f4c33881c505fa136410a87e887a7070417e81c5087a13621b2c983120224442d6892683830f4c0df836503810f4e1b285890b9216ec1eb83d30cd612540af851c86cb0bf400b800f099e020c0e2843d0b1216ec2e683d307b21434287916b06ca045c3854365855a0d540fc41c1893e0e3c0e081c513620c6c15083648aa727143cf89bc86cb4e2c1b242fda536154a0e0c77b06020bf44b982150ef617242dd81c10ce21fa615686c086030714180474f86f21d3a10ac215038a26c200ec021001e00741cd858f25f64bac8d3811926151f0686a839b25f60f862c786f907ab04640b4422fa52e4e1210ad337042a260c11788e909761f0435c87f10772168c1ea8021002e0f4c3f4843d071a060c1f089c5058e251c09c81211e563c9c797841f089225ca3f8c98311d212ec007801d0ee6257c32e8911016a0a2c0508e1e8f831f0411793370d920ab499b47e992be060c480422fa66e1adc11787c18ee61d7c98187bb8a86267a3afc95f0f462712117c5c90b861a3411793370d6e42742c3838f27be41b41aa834f262d08be2e185c90d1a0f843dc89c4842b4cdc2e485c3045e133c35b86bb0d1a3f1c3b983e1138a16ec007835527260e2c1c48215037207e2117c75f253625cc10a822e8f730e349c947ad81760a0472d477393961e744af475f91d212d44ca47598cd24d123a7c00304751cee001837906da0a7411d471b8fa205ca263c29d098d177e1a690b2885b0e242ef422f87aa0f4c1179107083e10b46dc422f87aa0f4c7f3822f1fed1b9e42b915e8dc70e6482746858cea12922efc35107910d960c183ad0042173415083c9069e4b541bd81fb137a005c01081390b221e7c48688f9128224c44718121051e056c1d390d105660e0c6578364863710f44d885df063626f434286e30f3e2482371c01d0b9248e4104839b0ef616ec010800f0b9a1b8a342c5df24720c6c00e85c904120e6c3bd85bb0042003c2e686850dc74bec0dc82c306f60d541e1871a8d0b10f42ef9239136226f4342879f12191a1621e89b1030626f4373843d136226f414186430dc50c6e00b801d087a3f1c4d885df0306033c2e49239041218dc24f858f07361dec010800f27160eac1a4827d06f60ac415b831b037e04640b480970d0a23d446f891f121224bc4cc815b075202ec0fe8383021a32047c74685887a3f1c4d885df03060e6c9c5834907561dec2c7849f24720c6c0078021003a1724104837b056e06fc08c8169090a09f44938685117e22ec32188d48d0b170c2e48685002e0074067912113290c6e00e85c904120dec15b827d05f6164400b800f063601dc04181e308361cec3a780770b22130c3cf892111f21d1e1d487fa8e77005c00e80cf07aa23d446f891f125e26d41d480bb0682490c7408e97096a332218dc00f0b7600742e4820906f60adc0dc8017019e16440fa831b0e761d1c47a88df121224bc4da815b075202ec0fe8383068205cc64593608e9f1e7c47147478f3e243447c864313191cee490879f123d1b9e3cf88f88dc71e7c4c645df887a3f1c86a858f07361dec2e485bb0042173433682a70bbe05a411582350dc61b9c16382c306f60f0438dc5c3226d1b9e1e983d90a1e4c5a371cfc70736163c0b482350da20f048ea46d1a5b20f222efc43d07aa)) (q (ReplayFast.packedGroup 6 0xe9495847bba48a1eea46fc39f205d075e94981d68ff70ec43fd483786fa20da469c33d1c2d231e1c392848f7b0d1c3de47f187562c723bbc3a70eed1f461bc87f08d9f13b428745c583fe1de22d6c2810fa1007e1cc801e884b1dec9ea43d391a6256a1e1c3a3276649c2181c7a50f42236c48988e0844f0cd41598226803f19749ad401b8ef6006c1cc90350786006c00f92eb07a5006e006801b0606238c1e180b502ca007c96f83d387a602621e1c3c311d90c0e181801f0b5a1a6421245ad8b5a0c0c34c83d28b5b23b41e188e287c31e7c4dc43038ef61b3c181838f078640d2181c303003e062a181c303032a064c471839b09fe0ecc0fa90d505d20f841ab43d3918e256a181c6cf003e065403b81ed12fe16b40c88907125a0284471839d078625440c5833f076605e41da8dff1c3231b4635924d127a247418183d28b5b09f425d85ad01ea1f3c41c801f0b1e238c1ce83c303160ecc487895b249a23ec61788e88b5b028448740cf8b2a16b200fc58112260e6c4888f3b121a4b7c0b490d51f8e007c0678e0b0d7a17140f685ab002a16748a588de8b8b171400a85ab08a6167420b822d12dd007e1cd891125be3cec0c2890d1236238c00f801502720ee41db894311fa243c4bf8121051602841518dfc9223244448dc18912b524662c085aa922f13d469c49119226244248ac6b70d7a09d2489cfa1013924464dc87a113811f4644a80bb0fa1242e0cc819307220bc247dc343067624fa47bd08d0b5523c64e38797138123ae2ca90d0919709fc1df472391ca1b3e476895b2756033c1a9809d001a006c39186cf0736163c0b480b525be0264463c7a513711c8e9d580cf06a602740b0815f0e460f843674723a756033c1a9809d21aa1b3e4d6811f8f3a271a067c723019e045c4e085471335033e4e080cf0e460e5408f800d0036163c0b480b5072a1e8496f89b8819f271c9d58333019e047c463890b127e4dd441987db0f3a269c0c286ce918f1e5c08f48bd917a26fc3d089b6917b1e5c3cd89b28f5b0e4c9ee4723819e4eac47683568d9f23dc84b898a819f033c08fc8ed12b5033e9d583451196033c3d181851359033e06788c71179033e19980cf11c6050408f83a3077e20cc3ed928f0f2e263a08fc8e30f2e23ea067c333002a006c1ce831106260ec4487924d019e20cc41a87db023e3a5447e80bb1245047e1d8839d023e23ac947891a823f005400d83b1019e0e7417d8195126623f40ad938501761eb46438e7f023e1ed430391ed0d9e1fd4439872291974eac19988ed1216232c47b83a3249a20cc47b83a30fb64a3c4c548cb8766061447188cb134d13fe2c784fe91d323a4494833f126d0f86006801f07c123b647683c127551eb649180150036033c3d688e491db062447888ed11eb23d44d648ed91da1dec4e348f58f2a2702478c35511da0db41e448eda756065c0cc83c506f5235e1aa877091a7234c4e348cf8cd24d6a463c3b122f902760c4809c90b30d549d5446f89a61b1a120ceb502a635da04ec18510b2266c04e859d20fe11bc4ad88cf0b5613a42ce85cb0b8a16f40ca8197002a064c00d88c711ae143c0af816101a241dc20d84cd088a19a422f82410ae20dcc9da827b117a0abc6278c69191233347368cf091af171400a84d320ed233e2ce8015003e3b3c8ee83e4918f171400a908e8b9f0b740af90d2813b24cc4ad88e5030a11bc4e385cf067e0e1447e89a1270a1f6c3cd8833077e493413e82850139173e1d188fc813b0e1400f8015027617140cb85cf033223f44d0890f124626e49208397013a1de43ee935b0e7a25fc45786370ece15ec9d7485990b2003400f84f7023216f42e7846f0e2200540c28933119e256447686e9118e235c75f813b0e5a0d343b648d7832a046c091894f069a46da463c8ed002a007c09c88c7126d233e4e388fd067e1ba44678edc91a71e6c4dc48cf802a007c1a681391286231e0908ebe90b3043449948178afa16aa237c8e3073a43e47e390d5073624cc2c0800d002a007c08c8185031205a404b9295121a235c23788ed1186254c08688170512244c1d88139126e04843588eba902f230c04b92f5129511be47e80970c6e1b842c0877b08de16ac2ce8991002a171482a86e1073a0034948808311e208b491c88c712ce279497a446f867e04341be80970c6e0e742e5801b094e169c242845f0ae213742378817044e21644bc897505224bd240bc81710321f6c41a928f077e0a444c448598aee0e741b082b3105e24ec4c483b105224d8c48d482f82b6166c47a446f82b6233c469857708ae166c237882f10b20d8470748f191e2151446348f1867e0df41ce88f1077e0a442a2896691e30cfc086839d106a206411382b30a8a24e44b3896107620a449b1891691af23c446b894d132e0a4497a8984921b003400d8f3b25be02d2484c4cd0b55241626985aa92034e0494748f99452289a47ac457105d23a619b833b1255238e3bd839b2069237e2e281950b9e1ccc19648d58b2a166c60348cb919625643ca895691971e743d189be918b12ac75848bf9a8e352c6a08d5d01ca37a245dc191141908b6213822c916f10546db48b184ee4bbc3fb42438e5a090a333c66724f922ae75985171da522a694784b525e1216e22b84ad0f9e216c3d980ef08da128c03b83db2401) (q (ReplayFast.packedGroup 6 0x2dec470876f169a1c543bb48e9871a2c6c51580bb11d22b5414080cf01aa300c5f884b51d1a133c5e748e994562254163813d0176056c3ba835515ae2dec1c3828103fa04844748f0c88f70dc40d3903302be11ea35ec6bd1f8d252e2e688e29293163c30f42478fba1f7c3d48823048d251e2cd894691c323843b749478cee0304448906911891f8e3f190d0827f0c640808071027d25163b786c9217e1b1c30585cc8ccf07fc14d86669287044416e494185560b1a49fc3eb08a524ee2f783f492370e3c3b94901a606246c32a864911ff1ca4392819691930814095417182e22322477c33f07462402473c5a10b7a0602468c203040234e22acc76f0ab243320b8c17111a1236e1cd893b228223fc27f40af815202bc011417182e2236c87c89c891b7152c4e148d18a8626720b8c8d10b2a1dd42ba815b11b61f743cc879511ce16540b58171112a062c1c688ef138524f62c490229277012477e8f650f1524e62b8893784be3f1a493c3ab124b0e3414b48ffa52a1e2a479c58f09d21c1c08b851091df43444dd8925128a0d2c836486b8736163c43584ff0092382c1fe85eb0f15234647f879d11a1236637090d491a3060c4ae48c9935e05c60c4817112b90f1e0fa83c703e512e635192f8879716748aa4171924e05c425c859f249e26020b8c927097205c41e588c911a2493c2ce853f11b10f2e0b88971097224dc25883cb11de493c2ce853f11e524de25c8977249e167429f8986924f239c4dd818502e2249c26084b712c524d620884130b6a001c1fc493387f20c6a496c07320ed24ae4308f8527b912e6473818502e225c425c892791fe264c1e5c3a30795242e30882f889f70fdc1fa800709f50f2e05e83ca8f6f2d4427f43d1887a00241fc4171830a05c21e7c1ed08a50d6e41e87b706b60efa1e6c2b723dd05c647f8171031225721e5c3cd079e166c835817282e3264c1d188e70b3605c41e683cf017a4a3c3f087b30796128c4c084b70d3226ea1e5c3cd079e12b42514171939205c425384cd09a6249c4c089bb0f360f2a0b8c9c9105a05c42be85ab0aca159c1e8857b0b9e26021e8c82d139205c42be85ab1346264c2c8877502b60f441e7855b0fca242c8cf41718eea160c0c485ab0b2226744d1895d0af2048c1d18170905b167400f417182b60f441e7855b0fca05c21e5c77502b60f2c1e883cf0af620b442a846b0c7a06244aa49098afe2422493c59b1325242e05e88e691eb168476748f191e202fc05d8a8891e32c3c05e8a5291cb057c6718118865f0cbc47288ed8f3a1e8c62048e5865e2eec3ca8bb891c707fc1b482bd0476243c021802291c30aa40d3931c91bb0e2c14b48db879e0f4441548cf8c9e065a461c4cf08a5108622b81730fba1f8442b87cf0f6611b40778421094522f619b833b16711e462c0879091770a6c426488587021dd41d1833b11c649da400c0a103fa0a0440088c691030a040fe92c524b2231a43fc5190a2a3c7242cc8bb167d21065ea879917c120c678e85151e49068e16781a28fd71b343a28e1083471fac0d1481b8bd218ac0cb480b8bb6186a006c00d12591fee006892a8fef0034493400f801a003a3dec00d10fd127e006849e8f7700344424727801a1c9a17fc00d05fd028e00680a28db3003436c4773801a21023afc00d10611c8e006881a825700340954559801a1562385c00d1015132600684c88df300343fd41ef801a07ba368c00d0fed19ae00687bc8bbf00343dd45d1801a1dca2e6c00d0ebd172e006870a8b93003436845c3801a19aa2dec00d0bbd16ee00685d08a3b00342e64495801a17221f0c00d0b850c8600685ba860700344404199801a14720cbc00d0929008e006802280bb01748c0419586421e3208fd0f90231007e2c185aa803705240aa8f0c802b05240a98d74801b237400680150036216408f401b87c200560068723002a006c00f8189060502762ce9054802b06240ca809d002906560cc800d0e4606549698197069e00520cbc197001a1c8c819815f121506660068723033200342e585bd072e02cc4674199801a1c8c0cb86f920660662181c30311850f86006872307c223d44e343e1801a006c00f88db07c223820ccc09d03311be600688ec87a71be494e43c386fa0f0a0c9c59d249d003600682a311ba0f4c150800d801a0a9c0c988dd07a5066645e895312b21e4c4ab41938552003208fc11f1359003646e88e5001a06241568099138e1e644dc400d855e237408f8015001a26b200ac8f112b500360ca8193013a0d4c0fa809d001a00540cc85832236020c4cd84d30b5614e42ce89a0920b15f4482493185661ea246ec01b11c90c0e46e801b0605047e08f895a925f06ac9a2492d8b1216ec811492b871e1322494c6c70c521b22493c0cd0196008c0958ce092470a8c490c1f7007a07c218fc31f06320dea48fc2e705bd089611280b4923b142c840491b8df21d9a489c57b08ae156a488c08d08ee227a342c0b70d09243e14f8ac28f170e6c3c5490d8016001c09f48df86fa237a3fdc3470ff508ce0018232891f163424743d7888a0f5a20ac42b0829190e1b7936c85070a0c32144638afa118a453c5a1114d1f461c59338863715f418d447d86e21f4212fc47d04bd1d3e1b6874e920f194c76648fd888a47d247dc003198923a61d2923491c7) (ReplayFast.packedGroup 6 0x29cc5af4a85867a2a1254ac137025e008a544c1a705524072542c343067e2cca539c341165d293e2c787290f750f361a383cc9473150c5124a2989e2433a45ec39706f64b5c0ff868c8e27157c389433d867a22f2513c37524cd19963328653032d27264e4802293a716842c684e913aa274c4e54a1f85720352398c68d0d811cbe398872f2211116e22d8320942f07fc14d8238941f176c91244bb898612d425d8be485b7000c16d4a0d88ba23fa4e2c0a7138912fe25f84b5178d0f562af84f107a927d6852803b089d27be25a84bb17cd2796277853093c70cec19f8b3493b70e5c154823e93af0e5c096813302f205dc2de8ff50aa6029c99749d589d2464458f85a1072e4554453813302f205dc2de85530ece029c04a87c521151dae3b588f50c221dca4e9d185120d272e274872311fe0fcc9f049c98aa646924e3c4bf096a12ec5de49c5815a16f24e1c1ff053626ca4e0d0630bc640fa4dbc5a1019626dc36849bf815a26f601d84fe9377046401180a709fd26e600c89b789e234e24dac0ad035208f24d9c39724a9264e05389928e1f198c38749b18a96150c61049af857a10924d6c0691ce9269e49785ca934707fc14f823893432684550879f153926863cc87951535267e54f87991549267651a8795146d266e55187951549265e2a9837a932b28dc3cc8a3092ef281c3ce8a368c3f01bc01145558b9609ca045c08b10e206244cd408b82e2022c13e887125f6163c84e861f09fe0b7c2aa461f932a05c4045827d10e243542c7861f22d615561c793930aa925862dd891f8d021b1a045c17110e2265486a858f213a265c1c7896120da247c15293a90c3e4d7c0c4877b2716268404580b500720e3c9c982a50c9207cc0e7891b115125864bb887102e226549d4858f0c3e265c9af909d21aa0624515822b133a25841c7877b055a4e2c4d0899e92c3258461249a187820d3c780499f871e0ab49c587371f852676438899702e226542c7909d25f60b7c1568554932f21c40c489971337309c2a58c2a932f05c44388995071e265c1d682969333004c0038118932f05c4438838f132a13fc4cb938b031243542c7861f22d615544bb813d10e205c49d48a2b12be035472d8a9112c21d747474555871e4e2c1aa8554932f21c4156899590e206240b88a2b0132265c0df8994932f30ac3cf8c2892ef060c43848a9a6623044612487182e221c434c8171115221c479d8a2b174e06144bb828b15ad25de4bb8bf3180a2a5c56b80a1095a4bca438cc2910e22e9c3d08c2a90e330a45d38171115206145158fa1052225dc4388b4d0fb60df419f927693130e648d348a9984e26240b888a9174e1e8c61593bb132b150c60a48a9931205c4515858f1f8e1a1c31b8ba70f46265456b828b17e625dc54b8c05014222a24cac17114562fcc56b8c2b09760a2c1bf80a10b7630148af885f0fa6200c9a380f104422c6c05b81fb076a1a048264993815a008a4c8c7cf268d263e9af84fe931b0e6c97d91a70231250e27689429317028432082209313309c5d387a51851261e33b88c4930b0ec480c49838c261cf24c0d3a7263925fe42b92c48f5f173436045b38f5e16ca185c38703fa0c2a4bcc2a92795257e4af8a8492c32c6456a8a95019e2fc244ec7990131221619e8f2488db215c2364421854624a20b8cc2d12c20e040d98a2b02e210844428797113a25cc4bb8ad7152e30ac1458c0510e223bc3ed8b4d10660efc199833b0ee22dec927876f0df2159c2e8867f040e18d244ec59f249e25ca442c42112c228ac0d98bf315ae06144bb8c0512fe21c2210c17112c206cc210897309a2197c14f86c890e32a5c9478c048dd71bac44e887088d71df4853442182e225840d988850f362fcc614857b053e2a5c5f9897714560e5c60280bd0b36115c256928f0fba1f8442b87b30946129433a846f08422f4404b8ac30c6e10742354421980a2f4405e859b095a10824bbc3a3152d22160c281b282e325840d98171130225dc58d84d114560a144bc8c05017e1e5c54b8ad7185623bc33e81fd169a19d44428b7b068e1afc2e8876e930305c44b081b312ee2c6c4bc865f14560a1460280bf152e22443f087cf12ea2f444bec2a9219925e62cf924e92eb01ec9874171836625844ba8976800b05c400245b382e216ca438c17110e11ebe0b887ae92eb25e40c28bf312ea28ac4be8a4f16162aa4947897fa15a4b124beca2b180a220456b497b840204aa4bccbf3030a2c6c06a897514560a1454b8c0512be12b42cd924300f62f4415484d31d1925de4b9896092eb0e8c1d08a4e92e71e6c614494d855625324b8c38b05564e2a4a0c38b128125be0fe8281044125ae26986c892d319fc3914967850207f4463496380f64d4a4b0c1b303122e9a4afc0bb017a2c2a4aec29901dd253e32f80b31ee523a622488c38c224a422e2c3e7118506ce0d98c2685730a7c2e241b3985a23a44a7410f853e07fc1cb83b5248a378c0d985cb04ee22c40879029057215b4959495b81664bda4acc0972519255e0f585f492ab17349a248e9830623a24a9c3af11b92546155842c91d323a40c5494f8f3a2e9a474cc2711d230b43cc8c2891d323a461683ad071a0a5c3ca8c2a91d330b454b82ad11d1253632f90cc91d32c6c3ca8c2b145622543ca88e9071a0b1c3ef882306aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ce60c1809e962301345bd4a558f3231024becb390a6520a64be8b11017a29521d7ca9f0f3e2a8a153c829013e0354153838b075e4e2c44d83c9278a01345c4819d25aa4b5c995868c97130e2c153938b17852cd659a879f0f2a01ec5ec4b3580f62f5c3cc8bdc9053275404f838b27162cd2348c8290d212cd64ea8675009a027c0c18b3501ae25245e1899b171223f45d9c60d120d2cd604f89d5030619d4026838b0b46035c4a487311766029c7638bb713362ef426a86b70e9e2f0c4d88b8909d2162459a8570978740dc3059160966b1624205852706422cd25dec6c9120e08d49f44bb7869e49725d9c675117e1adc4cd874f047e0dd41b888bd0c1a182c5c4c5950a66046c2a58c0d017a05bc3f087b327422b5a5bdc5490a962f7a2bac203258515ce2ba857317f92de644a80bb12b92c963ca879f1649252e7478da301b238821eac5330a5a44ec27483d483a7074c4a5837a96d70eb414e81ff07160b0c81d8017242e4f5a5b1cbfb170a0484436453783fe07344978993276e14da5afc4c7039a02aa5a6c06b20bd252e15f81d51295128627484a096873a647d380df1b592cfe0d49326967313bc39a4b2f89d22ccc5978082966b05a449e89932782427a599c03f0076143a597c06500d23b3a58ed1290a652bf60cc8409089d2ace2af855d0e26364c2974a8b904a07ca542c1ab03e526ae54280bb13552a1654680bf14ad21062d1884117b512d625a84c318152a0e3be86650e9d293e2248451147b00fc9c449d780da260603181f692a34c940ab81551acd25362da8cc6928b053c6ba469b9f6e1a54802869b20151a5634a86a7200d25062b888e18c5619a2412c813222a14ca23dd0630a59013604f804d149e411a026c09f07164e4c04f804d128211ec1a888e088f7027c026818301aa11ec4a682ab12820e2c4eb83c9128a1dbc85f837106e60e7425387150e1608fc360809702ce057c4c08ec722e213a42b884470b2214a40fb81bb104a15d42b98a3d16861f8c5b54825904a295c42dcaf30fc62b9a412c825112a02ec3f087cf01de054c0a68e42904b2a3452d8a67150202fc19b82b310b6209418449078d8e24a43464769817e2a0a23dc09f009a0aac3b4835108f625423b4c09f009a0aac0c1838b0b46275c83683c901aa0dc43bc84d50ed22c7c483808300d20194576870b0a651da62d1809f009a0aac1c589d707920dc43bc84d520da2bb439886c712521c2c34691110ed1275e1aa809e920f162427484d5117e057c2878f09204517c62a18549179914ee85f853a809b027c026835113aa11ec216404d809a275404f93b101ae241c1c582c706aa411c3b8931d0be223fa026c09f07164e4c04f89d50976168c26c8183009a035c06a89d701ae0e2c1638355208e1dc4040807f0e521c9498e89810b121c8c4d9811102d20b7c5428a8b11e23a640aa8e4e95171e641448b2c93af22fc4eb815f13b7054c76a80df1c9d2756153809e9367080c011845d012901360c1838b054e4e4c06b80d50b46013403d89d707160b1c1aa83c906e226cc870808300ce276c7d38e9913aa3f624edc9db0f322e1c19b8b5893b723c45c192611d09275e6d08d5d13aa373a026c0d7108201344788eaa93ab1a7c478498187160b1c82389810ee1274e47f876e8bdb08fc2f68238826f074c09b91b6936f15b49df837a812b008c4c98094935702f4589498991fe3e3496b40ad815a4d3c45f409f9312027c9758976813f2624975809e92fb02fc05d8a8a813f027c4bac5a3065d226615486c0821f2bf43ca8afa813f043c44c926f013d226608785a3013e062c4ea872913a5043e91b8989021e0e5c2d08989013e13a42c48b1f12ea275438589d711fe23d410191851132276c0af83010a1e110435f409f813e4d52398c6590b6e16d4154892f0e6125d62c484e90cb21bf4288850d02be0fb420c92fc909710fc2198db8813f2624975879d1312027c32f80b310964bfc5ac484b8f3a027c4c482b9165a303c1be80bf07420a1432f833f077e20e43e7897512fa2f8204fc09f246d089e1d18ab2813f262404f810f879a043c1a988e0813f1e745ac837d181e2ff410589b7073a0ecc1da8b87165a2cbc19a82b3050a02fc1df8833106a20e440e88190f9e164c9a3928b1ce6027c0a9884b05a2089c84489aa936f0e5c3ce8b59181e16845fe8989163a1c54396870b0e4a2cbc0ff829f15861d3c0b380ad24f626dc2db85c8965f2e1c19a839f06fa2cb414283bf106e20e43e7814d25152c764ea879d1633150c6114ab3850a2aca584cb090f461e943ce8c3a96032c04587c7a50f3a30fa4c4cb1915ea2c64587898916012c663d187a5187a1e743d28b0f131230fa587d3550f4a2c2e2a18c1c96132c243cf8799176d2c265d8879517652c065da879917752bd65da879f17712ace94b889494d3152c5dc4a4994922acc5344a49817a02fc5244af1889200fc2284aed85521b22254ca1509522872575c61108a12ba6274852d00e6455256bc54b17f52b561cf8a6695a70a1458945938b26115c25484a2956702ec57a49cb8e52272a554c3990abe13bc3c6870f209d27263888766815727240558022954301ac82e4a9d817602f45844a9b9c7a374406c8eae952f204c0fa4a859f6e23c474646218ca218843c54a738c5e4f1a19eca85067a) (ReplayFast.packedGroup 6 0x60c5234253809a27ac04f8595124e27bc86887dd0fc21f7c3d988230a86094c85e8a25019e0072129c121075216540ad804d13ee27b405d825293ef0ea40ad80cf146e27ec3ba92e484a727b45718ab5159a1dd41c283370566094c9d049ef93fe033c55c49eb933a033c83749d597061e7c5c249c196aa1e7c5ab49bf97f21e645fe40ad815a295461e49bd970e1e545c249b796ae1e545ac49898e5a26224c5c18313bd26261a5876e92eb152c551480f8a962caa273c4e7101d18ce22f863306f51f464d587d0812b154c04a495389d22aa2489c28f13151a563ba8912860315ac18046178c2e254a175c6ad0d290b6e17582da92030e4451348bb96122ea2403cb0121890c6618c880691630e8c56a489d8d1e227242dc04d01151ec6221920a8f5707fc45d472787621c9a180c5610601177e15185de8b270ed4458405188660142254c3a10746295a113c3a10746294a04fc09f044327bc254409f813e216c3ce82211659027e04f85930f3a1eac55285a3065e1e742a18c23217a2d6419f837d044e25da3d5c7a50f461ec43d28975131224042a18bed18023f1c97586370f55262687c8b0a92eb0e843d287a3187a26c42c388790d0e2d5c570833f06fa09fc1df88330fb6224460647b195462a7c48085b38a862a3a2c9c09f0b6625d488f8a6f173e2e642a18549160222440608ba508ae1f743f087df17762e3c45787b3104612942c9867507fe26245b0872d0f621d9c3b791b1062a1b8437786fd0782400c0cb8ac10406193431a498997761dd41d4815b024242f459d8385066e0acc129c30704a61ea24bac9750b6716cc5cc8a69173e251c4de8bb48b67027c53743df8e5a26221eec3df07ba16ca41dc7a30f4a2c8a1e6c9b715f5027e42d82210f3a2cb442d879d04420e845fe8c0f013e2b8c1bf827f079a2d6419f83bf10721f3c4df8976879b1e741d085a3065e0b141e68977067626fc41d924c879b2d641e68b868443216c3d187a504422cac59389011343150c58b422190b61e9411081c517f22404373c54317d9088642d83a10f46163c1cd809f1f8e18dc3738c2f234e1eac5668a1d16920dfc0fe827f01420cfc8fd82208f5700741bf81fd04fe28e405087ab137d1b9e60689a1146a26fc05086e70f99216e5cf8b99013e216c4bb8bbb15fe220456049bf81420a049a3485b90b629a44dec90126a9216e04f85a301ae13645cf8aff055e26f47dd885b13c126f633b8bb4936f1e7c57c49a18f462b821afc10d06bd265e56f863d15c5254e42d8af9051e2a9a42dc28905022af2398d36b15fd189e36f86ff032d185e14889eb05162ab2155c2332411010e0dc8047008613fa119c0391379013611982ab013e0134398423384664ec404f42ab813e08cc9d8804d054d074e0ff81d28467027c11986170c4e01341558841a17a2672155c09f0466185c313804d055626723e8c9f913be030450e42ab813e013411987d1270e0e2c15582c7208e1c544ef89fb0fc627fa3e8c04d013e08cc30b89530c4e267239dc54b14691cc64a4899c8c2f013451c44bb897627e22bac9f7018228622b9c03f07f912ee50e889113bd0f0620480b085c33e344cb4233813e01340c1823324722652153ca310f3e28d2119c23313f10a764c9815f213d08ce5188a1d13be251c50a40b18e52185a055c41924ae08ea026c0b101560ae404f838b01561f441a7829d271607fc1d680b1009a2ce44a481bd098e005c854889b16f61cc42e5877d06f63e3415382330d6e0bfc0378532846708cc22842a783fe4d040f590b7134508ce1ff899b0a962d8c4e341bda44e07fc0ee81cd13464d144c993b70b9902c60de809f01561f441d6829d03fe01341c5938b01620d3c15382e1186602cc93e8a17000608cc8428b6a85c30e2c0ff83ad136e16840bb86d1276e14c481b9349002d0a9e1c5829d03fe02c441f83ad2192131c5af860f03ba4edc2ba8196837b168c26c809f01560a9c0de8183075a07fc1c590a905c21c741bd842500061cec3348a170bd64d32170c7d1069e0e2c14e938b16d506f604f838b01560eb414e81ff037a4d0459f8082837b02ac04f82a7053a0eb44e0838b27161f441a781ff167242a45b5837b084a0b840de8840854f0e2c14e87d12192131c30781dd0aea1a0a114c677187902b63cf8795187d02ae0568c3316222ce406a804d13622c7c1f381110156102c03f844e815b275404f838b2642027c1c589d527162ce4153804d015a12ec4a488990d8e1cc432680d5136213a42c4822900fe11144df4229894e266c2b989c70b2a18dc11483c1089e14cc1ed871510b6225485689a0938f152c60649a19e8e2b5a1e0c44f07b6266c2b9811b0b2a18dc2a58c0d017a05bc3ee88571e8e2fea114c38b1026102420581f303ee065c0d48229046a0f049db89a1046602547c68222937f111c8b8850d20ba2c7225dcb3901aa27542d18b39054e013426c84bb13563aac746869f0a9630f226dc4d50d8d02b62d180ad09aa136a4d0d05d02d216244d844db854e275436340ad9672268406a85a309b6027c15389d5138e2ce41dc820b015a26fc041806900ce26ac7558e8d1d4a3a1434f90f09343152442040ad8b46136c02682a713aa271c59c80ad117e025c0af89a11f8e42542508a7e9343268459a8b791b9e3684592869f1645)) (q (ReplayFast.packedGroup 6 0x35451c89b106a2169404f89b10b2a17c405d83a9099e156474c827d02ae490a3d1c04d0f4602b44ca90bd0e761f0c1418b0a8f47027c27c88f3136119de5468677153d0ebe12383af217a16ca1d7c3cd048e1e8c1d7483b87c2406a3d1c247013e4ea44cd4347868e4e92087cae7021e1e8c29e8b1a8f4742f44d043cd848e48da087c10f0f2a0b6c9d48252821f043c41d83cc821f0b6c984810f0f462b5257cc5c11e811b7636e82c292434ea416d439583e2248494c4247848e0e540c18b3a95af2c042c58ad6955f42e43b745f58e3227fa1cac18305b62abc1ca858b25be2b5c2fa4aaf848e06cc2d1832f217a4d52380c677173d17d655782da835f06bc2fa41b58e0206d257ac7a516a92b5e6178b0095ab1e745944abd872a2aba114c229181923b63d18b56848f23b412383b90492033a557d2df019d23b612388ec955b1e745ac42478f4a091a165c701022e0b2a123c79d048e2d54587824b985e162c16d4247848e2d64124c69905b5091e16d853d09f20ee443890bd163105b60ad8121048e05b41258249207908be1d1822e92470ea477a461d85660e9430e484b955a212c4914aad885e10e421d8dba9553372c2148dc2954f01241fc4a69a5524e2252cc073027522a6454815502ae35ba454cedb02a636c200ac0151d6605346b3478b8c16065a381ca591151198e33187030f1529662a092ca94a7232483b4a27a2d6143a50cd025226527c624f827493c70cfc818885a93c30ec450c40438736163c8098042912308ac7804807900e2242389c5330e261ef482749d18b36261e06089868d0b1a1413849c7a6ee2d4a058d25b0b9a073c05849af8afa14424bdc6590d9125de0f98969a1d245da37ac6f50a39220e4418410901b115c05f84ad0b2e2032498d2a106ad24969db859292473fbc21a8dca87330e64331892e9107220c464490fa15226ea471c1ff076226ba45bc427116d232e0f290b091931834831827489670e144984391872212ca2f2cbf10f3e2fba0d1c5e5034522769af934b027521de31b896e90b70cfc1be83be900f407c3fbc37f0742232a3e1cc0b0f32303a1ddc1250246297217ac38d03810b6e04f853d0115029e14f83b3072e07fc05341b587220ecc1a382b71f0e0bd417992d7036a0b6c2e183ba8e5b14f442d41b38b4614f40d946178c2e2782393c34526591bee1478abe8df3049409189d08dcf081452946df86fe0df455a44db8736213448d82070ee512ce0d38a16877725ec259423d869a0a8c0e589230fee2134464937883a7270c3fb87aa814f029c23586590b9a172c99140a7853e07fc1d98397121e1d3c05381d306f609c406688e284433ee427f412b847e08f41ba8201035204ac19541c58d723f1a0d6c125026f048c533409f813e06b40e281370f3a2ff41cd91a70dcd04de0d6809f173104be1d18a8082271cb41d88393068e1c9c15b86df0f8604dc38e8197025e1be41dd811300460bcc10282da813f227404f81ad17f61e7c5fc409f813e0eb44928ad7035b08842d181ad09b627c4403877b009a168404f83b510ee43547e3858f07361bdc37d86ed028e1fcc40d9269138e0b0a43bc4db13e2033a3b5c52b0ecd136e04f81ad0b4621dc3b585bb0d020a8c8c384da8ed73f1c324839b13621dcc3b5891b026a226a43bc09f0546027c0d689f112ee013451385430a9202842d1832f12d22eec6078be1184613a42c492332322278c5c39375230e20d442b887692d3168c19783b50f3a2e7c5c78ba508ae13a42c492331a6e4644370850d0a221d9c1f6816102223e3438e88fe90ef21dc8af83db0c6e25a42864a2795821e74571496992d21b024f8c1830359271e09a81b092eb29cc513845e871313bc4f841ad8b46062c0d6809f07120ebc9ca899e8713027c1d681ad124a25d21a7c389069e470a0d6c5a3035a062a48dc2a30d024a920d6c1ad113b1ee404f473b8b4622720d6c73b013e0eb402680ad071e0a848e1834f1f8e43540a3901703321bcc38e81ad21524b5239dc09f14b2027c026873b071e41b47e390d50caa19241a7804313620a941d6819912361a040f9827504e6018c8a38205064213fa39dc09f054a1cec2ca804d20de1fc44de90d10fba215c2a58c41258a271a39dc5a303161cec153809f272a265239dc09f0e7629661d68924858f0e341634a55839607d2529c3b12201246e0e7891a944f081c1394a19839627de8ca884c9313000c0e947c3868e1f0a407c33b14b1033e57a87a30f4a30f204fc0cf160e027c4078989037e033c4d049ef965a1e645934989819e027c4f7809f019e2cb44fc804d155e203c2ca898915e643443ee8857258a2c4a4f7c18314ad203e067880e8f2b2cac3cf8b2684a72cac3ca8b2c819f033c129809f13de06fc37349ef819e2b5a4f5c183075d249e56f879f15c1033e129809f124e27ac06789ef037e060c2d949ef813e094c49389eb019e060c4ba49eb813e094c39d89bf837e28e2493c04d0a962b840df801c84a7027c1298bfd137e1e545fd8221124e060c5404927942a0134564828102d616542d68747012e055c03b80d5055a0d543824253809a027c1298995124e060c4cf498b8c8a30fa44ecae3113a2b7a493c0cf15c61e6456f4253813e094c493898b13d6060c55249eb813e22040c18a8c9317262c04f4927809a) (q (ReplayFast.packedGroup 6 0x28ba264c58f0133007404c44c3853607da25fcc4117721e6c61e4175817a05d225ac7970f262ed2216cbbb0f4230fa1e9c29105162b7210fd2c524b2087a1d5c57b0fba1f8445787b30aae4dfc9d042d58b1e43547e3915304be0b5204cc68701310d8e25b80a10c8215dc31c882f10be0d8c4018912871f00745a94191803a06421adc01d1406064459b432b97d618fc31e8ac685b71e5c61042d5a1ba147215ec79b153d0a9e15487ae854b007499f4269850a0e8494b927e84b7007404c424984ca4e0a123c01d180d08a683a82f883ab1b4413841d182720f320dfc0cb262906ce0ff83b108d6172c14f81ff076211ac4c381d51312173411d410fa25647b2067c76913b1027e1458291148901360268a2105162b3a026c291051a279a00ec5a3003a027c0268b01019e4bec57a8b3a809b013416d801d013e06fc08793bb036506fe4768b3a821f027c00e804d12f9027e026810f013e06fc00e81b38a862d2a04fc09f003a2702087c09f003a132204fc921009a007404f82470365027e00e809f0e5a2ad204fc01d136e027c3dc810e813f082c00e809f136e0a040fe8895075202ec51c87e10cea202412b81bb055a0d541ca87e88367007452d409f93f600760d9801d0f4a027c16d85a3019e2c0429e83d310e106ce04f801d1602168c067839b234e150c12440ad867e0d6a00ec0ad036606fc0e882db247200720e8c1b3015a06fc0c185b3015a06cc162820b00860b6c0e8838f27260d5411481bf04b6150c147815b162e2dcc44a83a914720acc19b87dd0d2e33f43da425b8a86096a0e8c7fb06aa060c1d5872b03a20cac9e983c700ca0af443e813a84b702b40d981bf0493027c60e4229815a26fc0d9c09f132a06cc396873a8367027c4ca84b5013e02b41aa8183133e0e349c989ef0752265414088950fc2202405d81fd04ae06ec105859505b616343a385ad00ee025c0b481f522d6235a056c09f13d6027c0d980ad071e0b6c2c5878d0dc248e449383830f1e193c0b582a123864e2c19989d5056623ac2a18121074e1f743f087df10321f3c41182d5021213fc04b848b090a027c4ea82b3015a0b6c91c8927054e08a4261879f051e258c07a8c211e222f7c03b8afd027908a661e8c1d11a61534423808b22a22f6a0d9c09f0f2a27ac04f80ad054e0b6c91c8927050228e42a58229013f092404f4137a12e4b745b0409f84d2096c09b82a5085a0d5425f81b30ab2027a25fc2690be1116e05e895d212d10b64d8826984d204dc1c69393026e14f40b882a50306027c274842d13361fc44de87e30e2a2dec26783e71286173c229933304450cd619a8798826f092409b826904b7150c12d426985b6094c2a4826884a7133c2e283e71286112403480af21a6116c43a413785b64ea41c6872d026e094c15681c106aa060c41d8a5702e204f409180d50fa2498c5794137871a4ea42c282ad0382060c4ce8355026e2ae419b84bf02e215649b744bf86aa144c092813d01aa397405f80bb148104de1c6858527520ab40e0899d06aa060c140813702e2156421680d5097e1f44743833714ce2d9c03d8746826f1614140838d27520ab40e0899d06aa060c289813d01aa1f447438e5b066e04da4cec18320de266c4de828102b60ea444a80bb05661f743da8c87218e0484657483b8ab2152458145858b0a0b6a2fac5f51469161634c82db0a8620ec2c28a24907726742a485430a7a284c5128171099e4a741f391510dde20ec39147698ed2293251cc89501760ea450c4299817a05be078829902dd27d675785151d49274e032813a930f0a7c81f479986fa4c421e9c5490a862e3c1e98ba489932d543cc8b5886570cac196836903a21322491c98720d2248a4d0c3ed2521265e5dc871916c125f65568b3a87c30f847b9495995fe0e945b044c58b361312398d3670e611c0e9988702908329fc5e940cf819e4d6236ec3a310810e263928388820b041436e48f3872e30cc0b485891ef608e229bc26d0a6d22ee4fa8118837b0e5c0de41958efa06520d1c033034522de19c82b316fe425a33bc67714ad21f61c7938d0f1e21a632789d290cf18fc5fe484787363f1c327877290830ea457f417585660ce40ba479d8a323c423afc61123c51bfe78885171f611bc679985171ff918d62da92be88fb11f431a45e5932e2b2227cc0af02d110b62ca887c882b468c35f434f90d2041a12dcba50f3a308a026c25b058a01342d1834f031509a65c7879d17c1096e16d82c5009a105406680cb0bca0ed41c9858d2506060c3af86d110d205dc0b481070ada211c134825b15ae1b1c242925a882b0b6c20a85e5058a01340c182a315ad105616d85e506a6179427c82c5009a0ed420a87710dfe1bc4213c5cb04ee246c23e4415876a10b458042ed916e109c20a82ec8bbf07fc544864d0bbd1f0e2af8f6284d30ed406580cd04d2219a2f2c2db058a01342f285a326120d3c19747a3899e247c1f090cc840f081c13b4657a506211a2f2c2c5009a0d3c2d188bb157a0b6a2d2c34526f10f364be852e875f08148d2424b8b7216d439e404d8a7a092c02683cd124205c2125c24b08c20b6a125c04d02e20ebc12585e4875f21e427c8c12809b01341d743518cae1b22026c3cd021e1e8c0878247013e4ea41a88841013e4ea402690bd0b4a41bc4ac85ac86a3) (ReplayFast.packedGroup 6 0x744cd858505660652049c86b0ede18445218a4f0a95023654881c50d7a0644021835b06ae023415287371ed63f7c7ed85db01c236d40f18f9700b23f8c12a8bc508360aac7e9408d952206441ab835b012613fc2d08a910d7a43541cd858f02f206dc04684a105a902363bd808d27120bf42778488811b1dec24a808c82f30e6c3bd817911b60c0428041799486152a049c5a103220d5c1ad86bd21aa0e6c2c780b70ef6057c07e817910823bf459786f301263c5481b87212692184406e89ce82f303f42d0839b0b1e1dec0bc8233144205ec8a8872101264474298417b9442142c3d8911d0a5d05e698c84530e42142c45390a4812716842748ae90ae214c4190817901260dea0a1c82f017e1ed2099c18b152204cc43880b70ef6163c0c881430b16038c06f80db123616ec1ad82a50e6e0d5c7168fdb1b6a08cc85d81d7024a3c940bd93d12651075e4ca828b10f9050e0c88981073621c40928143054a18e41c7879f234e43541bf82b313b2258c3708195821a278a0a1c14306b61cdc1ab8faa8287010c1cd91a70b761a6486a891b02863c643b2931c828724340eb911d09fd04ce54880b7032a16840c88043026606041b78143000e08cc54541438322010c2a18a91028600442c7877b1f8e1a64324934b08be13fc130ca210ae1050e1cd858f0a261dec5488143234e16ec34c83890b6a16fc39489b902321c4c4128533002a0f04155414386b60d5c0f88f4b03f23c3440990610106015c7d285f70836050c7d441338086150c2898a9102f204cc09682610b7a0b0c1ad835703e23d2c0fc881320c2020c7d285f708363ea402d814285870e6c3bd91a721aa04643e2939709fd0986021839b0ef6002411981f906ae16ec86a85bf04c106561da891b26ba04b40c885bb00860d5c0ca88e7046607e20cac39b0b1e1dec102837b032a0b0a558c1910a392ab60c18874919b02840c189268f7f1efc0c1863c8f7f1efc31f89810a3a0644466838e955712b49214aa9817602f43dd4a998fba1f7c41183071bb61ea2413c3a702b6209c0fd8c30843b22bc3fe83870f0a428410e4a9184b628c2133c37504cd232646491fc837306e40f84a5f8246049452f43658b720d92544c7c91ea51fce3a287f293ef0ec44fb4925876a0e5c4e189250b992a1e543815302923512543cdf1029a350a53cc62923461a32499ca79126529fe5188a7d940e1e6c51b4a5794ae28d200dc01b1d66053c7684a79863601249ed49ef93de27cc5c64a758f1e2e3a531c79717bd29861488285164d295e51887a1140d282e8d68a0a939f389470c8e231c4e38ac4e78e288e1f1e3482781950e1d29461f28ff51d9d29363cf83a10f2529161cb8ad884c31f1413048a3914622fa467c7750c7d198633088ce9487290c7e584391f99290e219842f1fa9290678f814d1b5928e651c843b0872108c6e24a39955210fc2158ff68e031c045da487f90fe3f4a517c5150a2e3ce2516c123174d1a862f586a08f2317bc3c847018e022bfa510c4e909e20462449c581112528661a9876e9407265c5d349f38f422f7a4f7c7a1171d262e5fa92dc823f3e8408f4867899a2462195c32b15a104c62da81308c830ea405d8a1924fd0906120815702aa35922f2c5e513161904433498b93162fe24f5c123024a298a4dec4d10d9123ae12d851c919b235428e82b302420e9c19b90d10fbe208c18381bb0b1e096c04c93a90c721e6405088cd00ee091c256845a919b163c12d8099055a010c0f948b3866e0acc37488b28ff720ec19b87a485130a243a3435b8ff60d0c1a0835a8ff723ac19f889503221fec1a189bc90b317ac36446a180920ff2175c2eb0d361a84359900e828723340a1401d803a2162020c01d008127a600e8a9085a7007416949d9803a4e724eac01d15c9271e00e929e833f00740cf49c1803a2aaa4dfc01d14a126f600e8a02936f00745f147a7803a1e9a2a7c01d0a9d26c600e8aee933f0074598499d803a2da24cdc01d16c9265600e8b5a931300745be4981803a2e024bec01d1791258e00e8c1892bb007453a4927803a29f2491c01d14c1248600e8bac922700745ca48ed803a2e2a475c01d1755234e00e8b36912b00745a7487d803a2ada43ac01d1485217600e8aca908f007455d483b803a2dba417c01d17351fee00e8a2c8fd3007458247bb803a2c323dac01d15ed1ebe00e8a868f4b00745a3479f803a2eba3ccc01d17ed1e5600e8c368f2700745904769869a1dba25fc063254506ce14d81b3057e4ee41cb875a857f0a6c0d993b90762489c0e985cb0e8a0afc45e41d38cb24f3a0d9c7ab01120e5c0e98769125e06ca0e9c4bf03a60d3414d87ab0396260485b44bfa73e12d625f842d896a10b23c7cbdf0f2e2f823b4c65903651d6e0ff93c915851d462cd89228e8b1df43bf81968e7716043dd472d86ce39ea19cc01d186e2e0419c8b528df739043b7464b8f2e29e231fc01d187118f600e8a988c73007456d45f1803a271a2d9c5b31fca3f743a890148b671b843a28fe50eb63f7a1e9c3d30df62ec22d6c01d15762eb45ca885d15ed0236280808d0169168e6cd8fa701ce386a2cac0e11d0d150e2a1858b803a192a2c2c01d1561156697687f68a9700745ea45499686038c0758d568a87007450189e904fe27ca29ec3970aa6264c11c451d803a)))) (q (q (ReplayFast.packedGroup 6 0x35a2275c6f309d5184e0ab894489c3055c270454b8a9605240a98d7c8aab3f5c0aa8ee88a973ae40a68d6a88a7212c229807889c71e845168a6e89c3053c6be44c5a12a1e441fc4437800610647b48473134901f601685d9086e3e2403e444da3a6478c1384401880201e21eec2490c7d070634781c0875f150429c8ba287430a8c48f437593120cdc44a42fd86ea0b042aa42ed946e28d43cb8a06830303ac0728e2682ff1a3c17e413588a228e403c411590b246ca065c2a30f021a3c0468115026a072c065411589fe09243c0868f011a1c0c08a81110da2136a065c181019603343c0868f011a0ecc558877b0b1e1a6402184ff12ea05fc2b880ff004608cc0f941818f021a3c04683b3030215741cd81cb13e227da165c50b21a908b6226822d00f10afe17680788123024430f40b18b1a09e48b5913e80f31a6c03c8b8e81374374762407980f21a3c2a583b9057e16744f7879b17c224647d08b4109ae48e41658ac480f3026c5ed80790d321e3a04dc09b0a961aa403c8bdf0a96026c5098343030a29c432580b114960a142a58f3b1f8e28fc31b837f03fa028445a87f68137284c03c8bdf068602c45818bbf14c62f843248ac506fe02843fb88390ffe21dc7e340798162152c15f8b0317b6284c2ce83a1050a0924927904517c22efc2bd83af094e2f1c44080bf08ae2b141cb818501aa29ec0ad92dd0b3613143ed87e50ab61d1c38d867b0cf220cc03c80970136216c1548b41251a2efc4b6854b179a24ac27184e107ba3a221d7c54b105a0afa058c683177e0ebc1d180b10c26129c5098bc70516028497946138c262f8415f854b0d062efc2318bcd0aee0ebc0588a1301423f1c31b898b178d1a0e3098be10d061a645ed46838162184c5f0854b13e63e841658b408c27184c3cd8bda8c270afc2a5859d075e02c49278bc7177e15ec3228a130142262a1d7c6830a9502c63098a7b14262b140588bdb0f360ebc91c8be081632f1c2a582bf0b3a0ee45628f3b14ea493c5df8a13017a4b742cd8457095a1f843d993a1094619d41ff89a9016119262a592391e761922389c65f13791af6268865f15d91aa60c28a768b171d543ae874b202916162c287410ea63bba2c2ceed0e923bca28dc24913910b2e0c28a7b142623bc5e342bf8a962f442c2858b057e2d048f5818514262d9c0c48a7b074e49c45c787db067620cc165851a857f152c34185850b1643e45f0838517a21a6c5c7833f270a0e8c3ed879b10662f6c50982690a362c0c15f82b9177d162e2c58bd08d3706242a54683830a29ea2c2c58517bd19261d78bda8a37493456242bf8f360e8c0ad83810f021dd40b885990f2e048c92087e514262f7c324826917b62c0c15f8bc716ce180434a886d179a146c1658129168119263cb8bdf06760cfc5b38b4123d6162a2ddc55f2399164e2ce88f6876f10442e085bf076d158e57592a8876f104c0088013122d09263c0868f0ac6023479d8fa10d323f1c86a80430b76061487c81890c921bb4124891b039e0edc1518960876f134c35e897684930e6c3bd83b70b2613fc5a882090491164e9af88908ac70d347e386550c9214a62e1876e8993379c28b8dde892b170c3b4448994d24a421f8c34d0ee10f161a6813c875f0ebc3cd8be0875f1254148868f077227cc7d08b4106fa0cfc117887109ae11c20cfce5d1e3a3c840cf8f1e82cf1e6c5aa411b88ae131200ec1e509920c54038811b20c2078400e845108a6149c29081670ac615bc1bc877f0e8a17ac1f483f10e9e0ebc82e813926be41ea1d7c12d0b261b24341420789fa068a0b3c3af03ca007422884c90a4e21240f2801d08a213241e2831500e204e4854905d075e149c08d81dd03c241840b380190b064f749348367040d059e0b3935f02ca49a412f9344878b06141d7c31503ca007422884c90a42149c2298071023641841e283eb091214a409685bd0da20eba294c31503c201c409c90a90c5d0f160f2801d08a2132418a80710236078483083c508a2148429381770a5218be45f851c840f117c31782068a5306dc0b391e50b790f1618a807120be04e4854818b078a477c1bd851d03fe4d7c45f401d83ca1c4c00e401f87f24fb41fb401da0c60c5403884c90376184c00e8529003e152a309c1850a95046e0f284c9062a01c40dd93190c2a184c51c801d0b4214b42af85a10b56152a00ec11b066604e4081852d0b2216744ae899b05a643443ef8823060e0acc00e42eb8d360bac35786a91f7d1c4e8318a388993474c0f284510992152c0f2845109920c5409e87130b3e24640b84713827a167c40b858b8a722f322c2c54117a113260f28a3888b31a2c2f783030a0211641fc40c9a29e0322250d369032d1256347825a83830704046438980de0f8a180c2db183d0bf60468781065d0b5655489bf017e1eba161c875050226fa12ac72d04e105e64bd85cb0d8d023628e863f0f7e02340bc858f01321e7c0ca81910b0a27644c082b30586025c27f810904a90b0e42d88390f9e03b40a9825591b2278a0ebce77048106560c8838e82f318fc3df84c902671e7c1458638811b18fc54892eb0119024e12380bf0f25023631f87bf02662a4486a86e10316064435e808d0b761a6487c886b02f2024c151817b8ff6050c05f89d482f309f41e782a303da2934425897d11da) (ReplayFast.packedGroup 6 0x9bc428888f201a24aa047c05b00423d4c04787570e9a3d647c18f5a811f016c010803f12b2110c47d808f05e60194916905d223a16842de81830b120fb4284864b141a0d5a179c05b12b200842218f4f1ea617f4007805f01863bdc5088851111e022c29988971f063d62047c05b12b200842218f4f1ea617f402f80c305d23d642eb808f1dee2844428888f0d5e106a047c05b05d23d644ac802108863d3c7a985fd001e017c00e8f3d00c2101c428888f112d016e4ac802108863d3c7a985fd007e003c7a5814f0ec6055477b8ec304de0194427886f0a9e13dc88e805b20ba0614558405b9e96016c0aa8ec3029e3bdc07d802112b23d4c3b1800f08863d3c2fe826f109e21bc2a784f702c60584032803f223a057c428888f10e6008c02f80c305f60adc1798e0b08c246f4020862906063d6c30285af263d016e0aa8ec3029e3bdc07d802112b2110c7a78161007e019401188fb00c2016c79e8e6b02ee023c18f905c80434034010426f801e017c06189590806101c24d849900c239ac7ab8f3d04de421a010c95900be3d340108e0d08923d4c20285ff0bf63cf47ad81e5217225847a544059ea63bfc0af8ec280433d3402f80c312b23d4c5048863111224aa007c53500be00847a584051dee007479e8513014a17e40078f4f0c060e247ab4535880a3bdc4ac80211e96017c28980a508863d3c3e48534801f150402f8513014a030c7a6800f1c1a17e47a78389128a3d4a2fcc05f12b20ffc224400f8a82101477b805f0a2602940078ec31dfe3d4a202c9590a2e3d3c221921500be144c461402180be144c05280c312b210147a7844307123d4c7a68f570eaa1d8c0aa85f900423b0c706800f1dee23a490a440580be144c48b80a480bf25642228f4f080a3d2c0aa8ec300be145428b89651eb644bc77b405f92b23d4c2028f4b0ec6111c7a684451e9e17f486d89591ea611147a785fd110e4394203805f00c2016c77b8f3d1cd6421c0e5889a880b10147618959088a3d3c4b68965201a25642228f4f03ca3cf40308f530bfa101c428888f088e436c7a649658a26145c4b2440592b23d4c2228f4f0bfa111c7a6840510c6222480690da92db25642228f4f0f920bec7a985fd03ca3cf4030896ba1ae101a4b2d22d1ded1f2628a85170f923d6a4acc9591e9e10a47a94961829e3bda4aec59d134925660348f53086647047a649458eaa0082495c6af0869245e28b89651ded240e2dd84e48f930c5c77b47439d963cf2020c7c91eae1264020471f8bfe0c143a186cd0e3e2294895805c91ef12b42558a3091db001c8d948d98f422e62468c07b096203ca38cc719187922d679b869d1e5d21fe5ae812114d520c6418851710fd229e2588a30912b30b44b98ba69127079409a48918482382c229487781ba039c6a9487597f631043228ae090971dc43b7878b0d8d2126385876e908311bc3b8896b0c521e2c3b7482986fe08ba412c4cd21a51ffe33f86810e461d9a3c5c6d30f150c0e30583028ff33ae428b8ee48fef38d428b8e028f8b146470047bf9bfa145c70e44598b3a116476747919f5e10747d9461988523eb220dc41b0c311e3e20d91f08ebb106c873454f8836153a203c41b080d188e20d91048807106c20144358836188a03cc43500f110ce2198078896312c403c44af895e01e22a6c54d00f113062608078887710ec03c453f8a7e01e2215c42b00f110a621480788847108c03c441f883e01e220ec41d00f110fe21f8078887310e403c42998b360a62056c37d015916565178594889b41d42264755a1b22a22213c2a3084d03262ff80c882f30a7c0bc475386f22342320c2810c8118d626786348e971674528458786a649b2275c58709d5074e15481d28e934e644ac43a591262ac20b6c3a502d904ae1d9812a8e8f0df44f14537872e14da26dc2a309b51b663a286d88e832fec3cb8bfc8d531c0c3548b2b0f2e2cb2381cc0d0f2e303a354c6a9100e2a8c3cb8aa48d532b843cb8ae28d3746d422944598afa16741e584e927b618442879077000e1162341ce8b1cb519ee26b8452885f10bc03c44e189c229022a2c54500f119e6438909d02e118ce39289e48c3f145c28a8f188c2b3c3c28c8fb48b4707fc1c583ad06f51656796851920011526319857083af0d349d2409d889e04d42668e0a80f701ec03c404b8be6012c83181d70882027428e45279e4205346d7409da2260272218c5210a4e48c204ec5ab00eb185403a809c83b715245a185951b35075e831844103ba185421881db0b46075c30f8e770a92057c4a8461f83ae168c04b90630882077430a843103b6290433c861f1b3519e6075814d1e19075e2d190630882185421881db03ae05540ab815f0cf1184e0718d5083af075c2d1d0630882077430a843103b601d445f818120aa168c270861301d203ac30a843120c611040ee81db03021a0c084867b117d168e3fc889a830306042d1468392a21a0c0c0c18112051a0e34180eb01ca37da341c1551ad603a46a1467b829e19ea0ebc1dd0c2a10c40af814f03ad187e831844103ba185421881db0a9235240af8e770c3d19ee30a843100ea19ec6a18d4502ee41743fc91228cf7057c73b8d648cf3359c6b580e31a9d192e27491b10ae115d6414857513b9192672581491cb9090630f814f0481187e1208149029a)) (q (ReplayFast.packedGroup 6 0x147400289950286234c19b8e86800b17c40498e868003134c347801b011a1e04197868f09a6147402d82a9003602345588447088a000403f8081072e1e0439f90bf0ede1dc400281ab03be14ec27b85890042062c01b86c105be21240b48871245a1efc02c84351112218c0188e8902f63e8a018c5d900621e3a02ccfa902f63a3a01bc78b22c626cc09688f4804324542e4400585524c7448d8954800301fc040820b03ca07ac1ab80210a7a1cfc0c680f700023e547478fb31f5e01642f380370fce001434480b9043100062ed84351112221c844868921ca179c8718e891f5a3e4c00085fd0c4602fc10c401b872e133c2698173019a075415d819d00362ac412486910d0d006e0b981d5099e033415d84d300360d34197401b82e6075435b82a900b6134c1d9832f02561dbc2e192d7063a057c00d41d58552134c360864d0cb2197410140cd85524ee40ff81b30f561adc47180cd05fd05ce269818a80b7134c13e817303aa1b0402d864d0cb219744b88203892a0cba02dc1d502e6133c269805b058e062a02dc27d0d82060c2a181cb21ee08f41978ab10196451c02d412b847e080c1a685c302550756269851d03aa118426981d50a3a0a2c0b9827d0d8218e40ff8e690c7a0ed49138924850313b428841d589a61a3c04681730a3a133c25382fd0502075441d899d08ae0b0c4d8801726ca21f2161c4d303aa20ec17e81831246166c28e80bd1562267c267899d05021a3c046827d07564b3a0eac4d315620e3c14082fd0306134c347808d0eea05cc267851d04fa129c1c282b3066e07541ce82c3075a0f244938aad08ae233469b43c982b6048484b83a715310b0e3ba82c3212e05b43ee87e912fe27021cec2fd09a60cdc159868f011a0e14269818302e6005c347808d0eea1e4c0b6863c802f0e341d68017037a470a0eac4cf09a60cdc159868f011a0e1414082fd03062ac43ba817304fa26dc3d781d50f7615ec1d68827115a155c801863711322172140c28109a62ac41c7428189a61a3c04686e50dc20bf446b879483ab1dd441d87a50ff60acc1c2816c82e7075426784d3090e05cc31e82c705021e52163c27d0fe10a0655884990a3905ce25384d3099e1474243849b05aa075435b827d058e0d541c683c90c7a0e7433a851d11aa05cc3f087b30a6a18e414087e927421eea29ac3550cea147413e872d012e057c29a807703ee183c83080710481126e24381d509a6133c3dc83ad04fa0e3424d83c88a6b235407782470f324eb43e5449b8f2a0d24558851d0c7a12661c7827d0f321a3c04686e511aa0b4c12380bd07564a3a243c18303a90bf6269879e83ab134c0ea851d08c21e7a0eac4d30316134c28e86b704fa07544da813283ab14741da867f04fa04cc3a781ff072e0dec561892f0a6e0bf40ea4461850a1e4a218c4d31561101e0819332880b0ec40ff9340880716749d143a58606038c192c6f10a32145479543038606146428a8e5e863f2bac8f1813486073aa428b8e6685e7184c6be426f9d4a145c73042559bae10cc6e041c99b7e10cc6ea4163922a07fc12a409181223a842198ea6812310742148ea2811f37942198dea80fb01f471b841d1c6101f621484331c5d017e3ca838f0dca18fa02dc2df03e5015637a83a480a71b6c3994051885210747f940418afa13a476780910ae100b638c8b8280434034007c00f1b1200840a68ef680530ba44cc40219ea600b40148041110e223c344802100a101060168029001e362421f804107ce23ec98f84350bae17547ac8f55256e11fc2188479090e030c7ba8f7d0ea900a60078d89087e17f42ff8f4f1e7a110400e81f88043003c6c48029004e00847614051a29200b4020800f1b1210fc0288f3d07ce003c6c4815302ae3b0c7a580fb214a00742668ab080a3003c6c4843f07ce014c0a9912d23da480c761824505f603ec852815f03221334451402d808211840078d89087e3d3402d802d0bb2436c821875c8083003c6c4843f00823d34227802d00e6016c86d80511dfe22244438f591d86218c344850709ee015479e805323da01f417d905d02be05dc70680d91cd501560078d8900aa01cc47d831520e20ba484d881301fa16841da8b510a4205840b1854880b7003c6c4843f089e17ec85c8f5a8083003c6c480411c16054c7614041801e36247ac85d7008201560ab8f4a808301047a78073001e362421f8441003a3cf402985ff263e221c34491ed02a60bec761905d02ee057c45f81850a3901060078d89087e01542fe815302ae3b0c7a5931f110e223c34490e5229239cc31184071eb6144c3e4889b064a39ac79e912d017e480c013802182be3832007c95900be003c01084431ea63d3c2fe805b011e0bec020900d03923bdc00e83171e7a3d6c0308407109e21bc439854f0c0a13dc3668a3d1eb10726806804112b200842218f4f1ea617f4007805f018628440a4884f10a23b0c437888f1c16153c7ac84f70bae15cc20d85eb0d4a3d52020c08f00b63d4c23081c9062e01043a68f5a83932564010808f05f6016c2218f4f1ea617f402f80c31dee2844429912b03ca1d0a020c08f05f6016c4ac802108863d3c7a985fd001e017c061801d1e7a0184203804110a62144895888f039210d412293fc811f256401084431e9e3d4c2fe805f0186023c76181491dee) (q (ReplayFast.packedGroup 6 0x1b0c1c485130a9e13dc27e8f7b1aca2d4415c80d2849b082c0258d73000235f4347865f046a3dec6a284f701d20932051c2a91aea069c0258d731afe00046be868f05c2197c11a864d0cba3dec6a280a315f203a46c3851d0e9a0f2c0a891e31aa10b861548140849b0a542a7824d0a260e246c142d59e221abc78942b185364a9213fc07b248509660618439085e3dc2128c741173108f629c8a2482ef0a8c268816d9252212a0a1c7a1146104ae1d392788127062415687f11562005c9d488cf11aa1474156815b0d1e0234169812b0fba024c3bc81fb071e12cc4c040938a3a2354169812b0fba024c31c412ba51e434441d40938d1e02341c382d31562005c9d488cf02b6024c3d4838f05662602049c38d10322ac400b93a903fa04ac04993930f25024e1c7809300be0832095c0010a3a01ec16988d5094e490c05e8246817702ec09082b3025609443ea412b85660cdc0b640c18b32030422b814281970fec4ab40a78306147405382b104b60d6c3cf823d0c7204cc09582590c6e196c3cc80a10ab21e4c26d80cb0546451c0bb815f002909667e3812a847b029c28e825b25d60cba095c32f014f060c053879f047a04ac31c827f0f2504ae47582490c7e14740c8838f0f3e04ac11e8a4d014e216c41a87fd0c721e4c4b38798847b08f4475412b91d608f409541b5a35a0f62095c8eb014e18e428e8a4d0f3e2ac416a924d10721f3c41988050a860ac43c981fd04a61da403d85d1025603cc12c84a7260904ae05f8246814f147447580a70cbe0e5c05982a903a604aa053c79f056206d44758017014e0d34154846100363e9c16ac33f071d0ac6475818301332ac41c780990f3d032e05380ca8133258c15883dd021a147419786990b1e0e6c04c878d1f8e1b8431b82d5015a217c28e86390f3215dc0509287048d0b56099851c8563258c3c0818b065e0b8428e823d069a293416a82b123de14e443842e193021a3c046879f05c227644b182b3070a14742bc86e90546043445987470c6e04cc36482b9002d0b864c089d90a3a0acc16ac46112c61ba4086874685a30acc3a342cf8a0a3dda166c61f0c29054660b9130819b03340a884291fd50b2617b89011de10b1e3c18a328587085487042bd9746307c3cd8c1a821f0c1408742bb8a3e3902153c76f0a560902143caa70a1209962da823f8296004483b421f9dca0b3c7fd410f8b62181c08788a484330d0c414420386fa08ba0b3c381045e0cfc0b341d5857a2a920d5c5b5134106a643c8c20831b2a8c3d08a6e82fb0afc84a817b82f610a421f8dc682f7374c2158ffe82e705cc6de84331ba505ce03c843f1fe105460668ff0805b00b4614414b8b6e0fcc22f41438802128a0a0c0010d9104b600086c6819b10cc20e8ffe8173171c13292d6816f0ab412d409386820dd2044c79108661862036c367235d016e48984ad105d006e3cc84ad048d005e26a800189a6133c000801700b60cbc28e8ab10f3e0d6c7e3863700361e4c31c855901421e6200dc68f0f0202340e582a31f8e006c48a405b89a62ac412484d3099e1474000801700b6129c0368847122620bc2d688d31242087c05092c508ae0a8c0cd8d3710aa217c37082cd0592207c3e988030c7603d446380b700ee07ec1ae876703e6213438a81bb06122652036c4cf09a61474000805b00b339a41ee8249028218e431e8799048e0e3c44092c5067e1e4c42f823d107a27641df401b8086062c0f991470195005e15687f1055a016c269851d099e006c0c180d505aa01641aa801680b33a1c0368d5500fe05540a78e4920ba396a00dc4d3055a133c1d68183071a0a5c00bc63d0a3a2ac446a82d30d1e02343c0838f048e02f400d928e8003016c26984cf0d1e0aa4000838b00b20eb44a485df11ba06cc046801703061adc33f82870e9e24bc9a285c920da14dc0af85a303d61e542638b4d27821b6c6d28da7028a161202cc0010306000415487f10002134c02d84cf0a3a10c44a482a905aa035474783b90d1e016439f8435111622e43d3406d9d0e01dc0a5815103ee396c8338e4880b31a3c04682d50c7a1e4c46a92cf071e091c00dc79900be0eaa000c3970002006c0b989c3006f07fc1da86d1244e4edc15385cd134d006e000839709a61a3c00d808d0f020aa40c593c521da00dc0318ab10046154c0448239000607ac197876f02fa0b8201bc4d30f3e134c347801b011a0e044e3800121da4f141cb87810552016c28e84cf065e260401b92a103e617c41c7819b0566016419a88df012e20d4374881912c60b442c49058806f0aa4036923b0046154c0448239000b07743b74001872e134c347801b011a0aa402d851d099e2ac40008031000a00dc04981f303761d243cf8381077e01643c982471066025c05f880525c1024e00d83970002134c02d84cf0a3a0014347808d15620d5c39f80370552062c3a481a9033600c42538093129610d44448863017218dc3cf8381077e0e3c4c087990f26091c41a88df0af602fc42b86e91aaa141c7a340b98a3a1b0433a872d047e07ec10088e710e21e643c9880d048d024e3a480310a3a025c3cf805987020efc3cc8793048e264441c403789a60aa40ff803723f209c201bc4d323f206f2002c51d156200c415481f703f2001438282df0d8219fc29b40318be2265419b88d2800b) (ReplayFast.packedGroup 6 0x7fc13a82711d8e0dbc1b9829d0ae213bc006806900fe00840f58903268a245426b4021801a240c26b8979004102ee006839703fe061409e840726660a6c2ce80fb21524f7413a827106e6433a05cc00d00820e5c0c285830ef6199c05c80e5023e167414d80bb080e4ccc032857101f64f7485b8ec704e902ee0068667023e02ec155813281770034119807f01da4f8c2218409017503b6006859d0ef6160c076413392a6139208fc00d002e0d5c19e8f3b030a21c409e873701fa0a6c016c737027a00b47928fab07760a444f5402d827a280c01681ad05223c32085c871027a1cdc41840fd8bea1be479240bb801a1dec2c1859d081602ec076c621137226ea072c041002e02e41ab84c2817700342ce877b0b06198c27484eb22e215c40cb845d064102e605c80e5055602ea072c00d0e76183487c8185081a270c48782b08177003433390f910d63cec33d40b98cce43e44358099001a061405d873b01720ac205dc23321f2018c48740b9801a160c0c28397002e010433390f910d608cc05c873b053616fc2fb873f1e761dec105849f0ede135c0f5807f142e26ec85b80bb0b3a26e205dc871027a0b342ca88f90606176c98f8889110e422434485e702ba3e6428c8f06817300347ae8471149e02de29f8870808300340ff81850762010433380b721f21cec43580b9046643a413d860d013102e600680b700821cec33390f910d63f1c47183b1072e07fc08f89bb27ba08c483a8405013102de006804111c60ec40ff8425072e11ac2c193b913861eac14d8399016e1c3c00688e313861eac9dc866714e60a6c79d877b03fe0ec400d844d13fa0cb405d8397001a018c3bd80b90b4e3d2428080988177003479d8397132614f427f81eb0172135c04e8f48817300341168451098902de006839700d645ec17f89bb0f7a1d2a053c1d514dd026622782be811b14640a48d7080b709cc1c482708083010402d839703660a6c41f80b31586194c294405fa0f2105c15f405b869a010202cc00d0b0611d41274041802e06cc15c84b4803700342ce8040802f0624006c51d0036016431e82d3048e02f40ad88eb0d1e02343c0877500b6005c0c8800d0672260402f8639071e425c1c187dd0fc202dc40c84b30f9e4ef4106820f01d9016e00687b9001a060c31e801b0f260ea4475868f011a1dd40ad80170322260446a8639071e0c2c9674017802e006e47582f50019005e475801b001a0ab41c5829706e21de49c98355002e3a44483401b801a016405b88eb055a016c00b801b0a2627a409e82a50e6e3ccc78c8d8701c603a473392e71c11016e475868f011a00340c88059071e0e1419c8775055a30cc4ad82b90ef204240cd879303f6260430e815b0c79006e4c088eb0d1e0234006819100b20e3c1c280b706721dd410583b90f2a1b9431e824700361e640ad88d5017a425c45b80bb268615ec22b87e30fca043408582930ab61c5c2734059830600360c588eb001a029c0bf4037887e3eca018c8e90edd00360c58195032223ac34780a7011a260412388eb05f6060c0188099049202e43e5883310aa03f400b813300b6039402c8461163e0e5c0bc80370d8e0ed400681ff0b821df413888bd02e211340de813f024a067a072c1830f3d016e4758249030604cc00b8099066a016c4898fa7258a211c58f839701ca1ed41da81ff037a00dc13840e585f60394945413391d609f415182a9066a16b207ec0b910660e140c182fb006223ac3cf89d9077e04cc15c846081730acc475818301320bec40e881f0f3e02e43c98285017e0cd441c87cf01fa094c46840fd91d6006c02c80f30552039205cc2fb03061e7c4ec803111d609241da82a3001a05c42cb8125060e06ec05c801b0f32115c02c81ff0d0a261a02cc79f00b223aa05cc8eb049205c404c8253057201ec200888302663c3c4508d9e801b23ac1518183013216242d084e90172094c15c81bf165e003205cc1830f3e23ac04c801701720166099805881730ed41cb922702a2057c08880b901fa074c1ef84a082a3162427485a10ea60a8c287815111e6000c11a90cf250103f607e90530ecd00360d3818103e6073400641a789d2000c70a89a5144e4f920c0c1f903e61d9423d41518b1213a42d0839705521d4c0b4823b138a1c2c8aa40eb83b606044eb90b681a701bc83e40b7831202dc06980eb00ee060c1a487ef03ed034e0c4807b11d60ab400080d281d7062405b815101cb005c069889b031e057c075924b01ca053470140eb81ce03ac9f7418f80ee152c075801482a30624475818302a242a40c4819100ee0e340c7807b0b1a04d4229806f07ce429427c4151831202dc0698151031f133c03d41518312096a069c0770c5e057c4ed80e101d6054c7244017802e1362063c38d0f0206240e088ea8147028c70a804b1ae635fc0008d7d01a64a547bd8d45018e35d40fb80e905ca0b9c1a98d651b0a13f43ab8a22818f00046be82a30d722ac46c189090b3e03546a880dd018d034e0518e151afe012c6b985ff031e17cc1f388790ce2034c08b824081a7189427b82c5068a0b941738353156236149ed87570bae1bac39c86cd1b0d028e2f980010552034c6c282e10146197c7bd86c70dde1ef2069c2a91aea069c6bf804b1ae600043478757086a0544445888d1aa243f4437806f049a))))) (q (q (q (ReplayFast.packedGroup 6 0x340e7829b0b9a1d3c867906309a64a02020c00d072e4f744c9859d0b06171c3be89b8805b00342ce905d0175006e0068005002a073c14d81cb002e0e5c0c2801b005a268c0ee81df027a21c48a6833d01fa03b407580011f0100b60068015000a06140e5813d0572073c0e6829b072e07fc4c9802d008206f4136846f0156017a016c1cb027a073c0ef93450b9a13cc160815f020d008649785c88037003415c81cf039a0a6c0e589c3072e07fc39e877d0db6474c1bd826d24b611bc31b808302f900160068015039e072c1cb8583000a0084016873d0496171c00d86d9142e01d42d381df0269006e0068015039e072c01080050e7a171c125801b0e760e5c059805b03be1d6202dc00d039a264c0c281cb027a073c1cb8583008207743b2934500be4a540888280805b00340c280150396008409e8005039e0734016899302be0312020c15f048100b6006856f0ad600540e7801b0e760a6c1cb81ff142e2b0c2f681df0c5619a423c805908a500860068005002a073c00d873b039a0a6c4e1839703fe1c940108041005a016c56185ed0cca238202dc00d138600540e680050036073c39d8021008200b422a87150536072c00b839703fe061404b80b3004e129c488825f268a077490b836f053a41742958951115202641ed80a70d3e2fe45c18b550eee1f8c410855108d901060e781cd05360e5c0018745142e1d3c2f58377053a14ac04c402d801a16741cb85830ae249a4510899327b90086006859d039e073414d89c3072e07fc0c2858303be285c9a2853d09e2419412f939b242d00160068015039e006c39d81cd0536072c4e18397030a160c010859d005a00140f281df0eda4d1429e85e909e21d144a0402d801a16742c18c331506417451082230ae1001600d8021004e135c0068015039a160c0168005132601040889170800b0e5c0028a168083003404c859d002a073c39d81cd03960e5c0c28583132613c4298905d0ece0a9c0ee934504be026a016c00d0b3a00540e58397030a11041f2806307a9009e416800c8043008400a81cb0036073c8a64021801a008400a801b039e1cec1cb858303ca077450b93450166009c449845300ea475c0314027804e4a548e98098804f003405985830b4e475a010c00d002a072c00d81cf0e7607344e1839703fe15ac2b6810506f609ac04a84ed09e61dbc0ee93451d8a1d9a00dc00d002a073c0e6829b0396270c00b839703fe061419e8357004e00842b5856d06f609ac04a84f1020613cc39e801a804300340c28017053600540e581cf039a0e5c2c180210e421e3425a4021801a0d5c19e83970b06008409e905d0b3a4f7425a877b12710086010800c804f003400a81cb002e0d5c19e81cf039a0a6c1cb81ff030a0dbc1bb81050632009c842905311ca0f2c8e9810a804f003414d8397030a4f744c982c10e6a008600d859d0a61006e438802d01f900560208017002a0d5c00d4015802a006e01084c2802b003439f80210172010400b8397030a0ccc14d801b27ba30cc0138a8503e608d402d84d3014621c409e801514fe029c09180e51e8604cc06f8d791afe35cc24b8d5081bf037c91540e58246005407280df233e1f7c411812302a63aec75b8ebd0d4614545c1877716a9039608f8d7b17062d5428a81288147003400183970b06169c9ee80a327e21104811876507c9028e0068185013204cc20582751452264a02dc00d053607cc11a8003150a169c1cb81ff0156026426b88830b92496c27790ce804f114c0068c33072e4f7414d81ff030a160c055806308a207cc11a86c90b76118c2888871027a016c3b2854b002a0dbc0138f03031e264c037808d05e5009e37c8a310d5a1acc79a401b81ca00340108453026a0a6c0ff8397002e06140af82390006270c0208027154242a408c891d00361d7c3b34027801a114c09a829b072e2b0c0ff82390b061cfc0c2820b048a22fc13a92290d1e1af40558f7b0b56118c7be88710df2028c07d8f131cc6381414a8087004e481440840fb886a221c445868921fa44b414a8f0481cb003407284d3099a03ea099c4bf216d047e6c08d750d4e35fa07dc00d00420a6c0f98003150a270c05c8397030a160c0af85a715861d6c4a6866904ea18ac85485710232288428191e301310396020829b138600841cb81ff02be08e45618003241a026407284d700b2288444140e5801a169c0af81631106226c48580bb944214c2031d2951ef64d12010c29b001a005c0108041072e061403180bb268a07ac072806907c502ee00680630042010405d80b9002e0e5c0ff818501f6285c059815f25ce09c41b7916f122a16ec083899300fe02da07dc00d00c6005c0108041030a07ac07d91b501c903ee00681eb00c6005c0108041030a01fc1f180e581da1dbc85f930080c700344e18017004221c402080bb01720e5c0ff818504ea09cc031917725ce034483e837327ba08e42f68ac316a220940f580e50b4e1b1c334894d0b8e478c39e914d067a20c2072c00d25ce018c0688b5122ee41f441285830a1215c428280e50892134c4a6914d01db0cf408540e580c621c44d690550ebe17dc4a6876d0b661a3c19e8a651e423c6c6ff849d1e3d008600680410176160c2ce80210076288429789ad0b55008614d800d072e4f740c2858325ce30cc2ce80410176) (ReplayFast.packedGroup 6 0x176c0d290910835079e00080c9079e241a0eec1dd0002009a0eec001049623a40ee80fb023e06142b9856307f907768b1812d00021afc474824b049203243b2873f027a03543e881ed026a2bac39e90550b8e1b2c008801322ce077413685c506a6079c852854b050e081c43b8de0850f353c0738ddc84db0aa433840c984921cfc000868f0ede42fc051811d018a05c48a6824b22c6260c07d8aeb0c2205b409e80d503d202943e8826f04da0a1c28b8ea71d06176c06442878a2e3a5a136ce5f1cca398c5078e5884d70524790426587462a8a0ccc5c70332362c1b4877284b312b4176420d841a095654d80dd01ce358a106cd4d02a637e20eac7370c161ccc36d832680ab01540ea41a183f6302c0d081fb91ee083450a41a1943a12f45f34189831223dc605818911ee12f450d879b002e07ea0c4cbf9142a12dc5f3417b9fee145c797417793d62ddc0908a9282e7225409180a6828b35e42198d7e82630abc30b805a819f2a74067405d92be28aa012c17b004a0f6c0b94025831204c469581770342418c7cf80630876401423981a3004a017440a86790a323cd202ec607020615c42908f35060a01743fa8873028a1fac7758efd202106860988ff0831304c46958ff1021724d4081810b003e00240039077087a16d41fa8501031105de6e98131887e36f462d84391b9a04c46ec8efd1ada05dc0318473034600940d081030ae214840a48d8082ef17bc49d83f90012001c49a843d02ed04c621c8dcd18b604c4012821b8a4a068c3088e41021641dc003801e8347018c23982ba826310e46e68c5b0d9a04c4031847320c6365c0d08513020615c4290871f1b01068633c88150a323602098c75718b610646c684fb09ee068c6b689350206042e1438860817f104c20885b511d901e63818b9e80a314fc03c80bf02624004211805102164022098c429086610e47f68ffd021700fc502808300ca14cc0b8809b0cf102fe05f8dc90852375a05fc42b087e400203cc54d0a7e02fc03b807b087e054c03c814d053628ac79c8eef1fe602ec0248efd238e1e243b59015058e009205fc54d0216040c05f829b1bae0954132843708fe12046c79063004a35342f081a11b3242242ff84b8817f042c2a280690f6209348d680832356002401e829d054a05240aa829703da079413681311416009405f826b04b2060c10d86c9065509ae47e86c104d628c45fc80a1159d02fe24880e523363cfc13a826b14622ffc5678b15017e085c362413182161ec403491ab054a052413685210106002408181310ef6026c2b880c508ea10f2136cf3908663ca2098c7b100d246ac1528155052e07b4041803d0146291413691a3032604c214bc29708663f7a152ceef08663b8a14ece3f086638ca085d1b50a7e05c4438810b1f020a6c12a920d078d09960818c6104aa0a7407e84e915d215c413283d0853b13ec12a429b8536402421f8dd0853710e421d8dd6852f3f3c0a781551e5247cc771404fa6f248649bc804f06590a4e16d8c2285031dec2b8426b852609ac1404293852609ac7df429384d61a7c80742818d621a5c7e2426da0c647f40f9426b8d261aac3518fc082af055c2158153029a10fc7e88ee720e23cb201bc26b085600da135cd9f0852368a12fc09b209d08ee3cd8c0e847308e411d405b80b63ebc03c8da283a7020c03281d284b7093c0258934849f0fd41fd83f70b6a488c09a424d820603f45974239847210747e6423987fe107c11c423b84763f42123c8f11461065e0cb85cb08f908ee2198fc8846b08d45fc42318ac20312107c2310872083a118c231084610bc7f4423184623fba11ac23517f9047608180c48067204487e90891116091c08e80331dc208ec76f42479ee23db411dc5fd0c3508e62148fc8846b1e6c5cc4231883a3fda107c42908663f9a0d7c72911fe189c0d7420d896e2fe2105c4af114d07ee0fd8a1517f212dc5c841fb83f628c42558a0083f712f42568b9c83bf040c03180c483bb37b475680e71ac105de0818500801b05dc00641d5a0a200320e9c90300190706420800c837f139400641bd904a00320ddc95d001906ce201800c80eb01d4006409d813a00320d3c4590019064e0c9800c833f26bc006419b921200320cac7130019064635e800c831f16ec006401f803e00320c5c74b00190626499800c830f164c0064185902e00320c1c47100190606433800c82ff2464006417d8e7600320bcc3cb0019058e482800c82bb1eb4006415187ca003209fc31b001903e607c800c82674fc40064129a7ba003208fd24f0019042e855800c820b444c00641038b3a003207ec57d001903ee2cf800c81db061400640eb830e0032072c4d10019037e266800c818b16ac00640bb8b52003205cc5a70019028e2c1800c8137160400640638afe003202fc59b1809016e21f84331b39012e231800c80831774006402d8ef60bb200dc77f0ef645a200ac00d249e13441f04005801a00540e681cb030a001400d802d072e00849a4804120ba13bc0e787210536270c272805b0a7a0464025831a80b7003400a81cb000a006c016839700424d243be85c70b3a0ae42c189b8808300343be85c70b3a0ae41cb858327ba26e44c940218e161c94010402d801a006c2ce8005057200540e681cb13860e5c0c2802d27ba264c278852d0082)) (q (ReplayFast.packedGroup 6 0x1eac4f68915042e0332019c001049a040c15188c9123603940e68065122a09d40368ab3079a14cc33f804f0b4a127c39786730195008602f800112d20a8c46480e50492023405581030066020c0e68065122a09d40368ab30a6614bc33f8021035e1b5c51081688067017c000896905461cfc124808d119202440558243020626a4049824501ca1a3c0038039007a00ec89d807d1566036c50a81b506ce0dac21382770ba61adc066821708d200cc14a40ab800205b2046c00101ca28141fd803f034a0fe492d86fd011a1ffa049c0e50002022450283fb034a03f429f8678811b1dc41a6824a80bf039400080d50146017c046827d0126005c4e68397018206d400380690122281405583f90d8218c42da868c8183024c00080e5018201ec06a812b988e357c21484331ab6042c6ac408d802e017c53787d10119024e4d580c0811b030402f800100f6129c07987cf107202342548aa306861e5c9268aa525d6291a046c7cf107209245528381011a12a4533885b14b647ac2a28a8e80bf000407280c100f6129c04986dd1356017c3988c3501e62e7c5f38b13159a1f34050837f10021ff44b781c3181d017e06089ab01261b74000807b094e4bac0d58c3504fe03cc5cf859900be1f2c3e787db107204ac42d807916e20d1c5a441ab818226ac04986dd01ca000403d80d5094e06dc2cd928f0fc21f3c3d980ef012e06ac1ff84a308ae2c1c1428b98836f2b4c5cf41ab84fa0394000839702522cf404840c193be039450a8001094e024c50381ab13da12ec50e89f90fc2201c3d98343067e0cec0608a3513f627fc1a38a2a83571f441cb92eb02b6039450a80a301aa000425384bb146e28744fc87e10fca166c22b86950f66137425180c107fe28ac08182a90ea602ac04841a5849a0fea0cac45304b604d20c8c10302e1061e6118c1d0f362e920b6c53f02e104b6096871082a717044968632825b16d483b89991865041608181d081d341fc08e401594da190457d400fa552210c948400d801e0034156834b02821dc42f481c0801b003c00683f100020614129800f23d6012c0d580fb0b22003c1248001069a1dbc0b6872b11d209f415182a92552382c0a9827901d2224403b844303c60052074c0fb0b2242e40ec813500ee005605280150fa203a408281551d323a0474d8a0f1d2d04167278e511c8e283c72640e99caa055474f40158cea29e4082801d149200545dd80e91581041653c8675020a28dc5528c0f15c623bc5ac410589521f4400a80e9148e27b45668aab159103a6322821115022f9c3238b06802b3a740aa8e52801b003c000834d0ee21dbc9d2872b001a03ec08f8488801b09241a693a50ede1cac85f8771000241fc07480c50c6a064400685d1002a15a429d816d0d7e057c0b28b6d056e0bc41bd81e906460902074c00120fe047424440e382064ad2064c07520aa01cc198408d873e3e42020caa50b36303a00ec017140d003e0078001031e092405180ed002e047406281710ace16445038a37070227fc4ef833b21a208bc3ee827d115e050431b801d0e2a1d9c37087850af615e450a85cf144900763f1853913f648cc512400f8002009c00e808d0082092c06482a3023e03ec2b38001008223a41f583e700c609240b88141025a05b43d1819509163dbc36583532512003c45f8105088603a43fb80e3099103a606d80e904dd003e096800111d209240b8873f0d1e42a43af87ed214a003c0c38517036e03a40bd80c3043e3e6c10981a4836f38e470982071be9061e39f818701d2381c6fd82071be1061e39f87f90186081c798400f8e7e003c4558149040e3c5a082c8bf08861bfc3df80dd0d050326000808d003a0104474824b031e0324082891f255248cc1fe410581920004046801d008223a4125818f04920a7c0c3914d0e1a1d1439e92a9118204141fe86bf0a22098c12e82d6830f1a0420a40c9811a0074020824b05460004124814112520014338404180021d9c3b7804101924aa40c3938908421c8a0c3c24902e200040c3848b054604b40678389064a0b3407481b70a2a1f120dbce090a2e38ea067c8bf08860e9416640c980020e82020c00108a64a440f6891e803b0234000889b003a04f407d811f030a01043b3891b09110106125820d11d1007644d8001023a007485c8af1089204141518858803b000408e818f0ede1d9c0208409019e114c064801d0bd2061e15181408193411c83f401d80020074025819304920ed40648711054602042e3814104e216f41008670819f00043b3804b032617bc2b99389036e0a8c45f40c98c4e0b8c16c871c811b092400080c903ba1d9c0f385ef050e04d4067808d041a064c0258a190e220aa40ce88c10d7d023600081e703ba1d9c2f78153030e02320a9c0d521da054a106c90d027a054e08280fb01890236124800103ba079c3b385ef011a4aa41f785c114321c42067c001176604b2046c00103ba1d9c0f385ef020a031407d80c906a609240b88001019207740f38287026a1d9c2f7808d0b8a1c442e0819d20aa1afc4cc9295041a14642a5853902a6033c6a8408d9c16152c04681530fa235420a9c15301c2390a046c14d01190a1e3b385ef0002063c1248443007e01040828171018a03ec09e80d5074a07b416641e78192000422481e704db18341e7812c834b) (q (ReplayFast.packedGroup 6 0xc0ef404d820608c4001c00109ae018c1a6810301da000c274804d02f22ba409c8e790d9e1204239801e809b000c00084d70eca272c09f877f0435000e1aa800100061d9486a80d08007040c02d81ed000603b40a9834d06a60d54289876700ae1b8400280b10212266473c8efd23360d341a98355009a01464ff8a0711620142026c34d06aa01ec02681451162039a058c00109ae018c058848502ca413c068c545030d02c600084d700c6418c0b484ff06ce0dac38885b520720be413d405b800603b4081800109ae018c1a683530162016c27f80d11b2647f499d8767044616d49ec40d18002135c03180b10006016c0b480e506da30cc1aa8057043604c202dc48107ae016a058c0ed0002135c03183530161000e076800109ae018c1a9827d000602c64cc8b5102c241dc0da80d10e52294c02b400384fa0d5400084d700c6418c1a98c330c2e039409483d708ee07cc00180b10a3e1d9a072d06306ce0dac114806c815702ac5184057a0c600041aa805702620abc09981f280af1d9c00084d70206054c1a992390259014616889fa809b0004253834d06a60d54199873f00f601440a2804d00b60784072805701cf2d840908a6e80af01ec36f83bf10721f3c07980570392043c34b8d9481cb2d545c182d110fd013603d81c90a8a1a7c0268ba081c30d5405b408182aa3922011c08100fe008a06ecbe70142287206dc22b046d034e304896a819b182c3b291be81972f04848880a818314e42a08301075d02fe28f90568177302c3d08b9e81572b7c1458bb4812713041058c08812314e4610408f80e6448a046c5391749020e3248155029e390a03ec15102d901e6314803a80e3048c0928a5d02ee0a4437c406f802e02da035c18d153d019e43880f902e1017e97586990441017606f81de80171f4418140098012002c6ff80dd1e3d015654d82551bde03846a6404f8bd61ef2025c79d1f79011600b8251008a003411a404785aa1ad43588f2e808b08d429f802d10e100f619f8202807717a43c54039896e30d201bc5c7278500ce52f8844805700ac2a38541006603f4600403380020474602402d801a0004081804b0326093c0168153032a47f46c985b51432146a016c00d0002083a015cc0d0492000405180c503223034006853e804b144c0068021017e00040068135007e045434581ed0ee1008600680010d36083a00dc3a31519002e29c810902b21f5c3ed919f00162a3a004c00901be0082005c00b00360022010c00b0a7200240918a8f003703ec0cd400b8a72002c09180ed151d002e08485391e3e03b400b815f151e37fc0058a1517260374073812f0905002e23284671e361a8479140098012006c00380090016006e270843b087236ba005c009048214fc2938429087e10cc6d58d7718a236a483181a31dfa3644028871f1b6500262a2853f0a9a002401f800b00360934345801700420a8c46d87710579008600b80090f6200fc00d81a5049a1a2c7b281bf020614fc00581e9010600840af89990f860b2400082ae804330cc08f82ae803714fc01f9177001621c40b880eb054203e477e805d0c91002e01f808300ce07c420c8f6900c609340b88679247221e41ca4009801210cc1358009086608e403491ab1db1002678d81491dae46ac0348238800f135c000c0ed002e017c000800b0012001c00d8021054602648318883014607dc0f9810306a6000c023826080430024005809900be000483180208037017c000803720c6006c010c02101a60a8c13a402181ca00048cd8011113d006e004800b0132006c02f80a3004202e42b840218002418c1b9837900560a8c139401b8036001c004800b00be0394000855f0aca15b40af80211332026483183b700de103c48a8055004a0bb4128807900f6151454780bd011e11a46ac40218012002c04c800702be002c02f80e50002466c151907720c603fc3608a5321d2034408c820500424bac86a916b05d207d2010d0332345006e01080b901fa001c004800b00be0394000850d02be045c2b880050ef600b400d825100f6009462984691889008600084e9016d007e051907a800f0024005805f01ca000405c80bb003e001c01086b70d02026483b841120c600ac008806d113e04a42b8934b09de001492281968043001c005801f0012017c000803b04e9001e005801f000e002402f8001004200e4019803ba0c6026201cc367025242dc03780378012002c04c403381ca09cc4c3836b1f7204a2010c0010bc6026200fc2a300bd001e02f82a3001643a4003800900be000452980988013000405b80e50002008400f804501ca0004010801f21d200240518a450172002c02f812902ba13fc1b6810b00664cf41fa80250b6e117c2b880390a462a1c151806d006e085c566854502ae2a3c4f380bd025500e6005800101ca4cf4012893b0ece162c43a403389d224f40d38151227606cc89340218172028c00080e50832017c0b08efd10c22a9c15a84e9022216d4010857106e60de401991550a5e418c485802b04f500ce1bc83730016017c000803300d601c413d86bb04e100ce83b813902a20c5c52a40218b6a15bc0a5823f236200441028ecf031647dc1bd400b8002039400581a5016d002e0108001016e017c00082a312d223240448091123600cc04191ad001601f408280db0396) (ReplayFast.packedGroup 6 0x5455f400d8016002405c8fc7096a1b2415186bf03da04d4306868d0b6e038a005c00d017200440f686c900fa0034008807f0172040c07d855d0aca465c00587c705ba040c07d87c703da1574363801309fe05a41cb9118802703ec081813d061a0c442b481650112014c06d400b80fa003403f85670016250c05781bc801715942ae9197001a00440f6807d00fe00ac05c8b330012040c43880fb00261b1c1f180490892435437980790a16172c02f800a80270034008807d01720024081887103da01fc08186c707c60c9439b83130c16008a008c009096a21e41ab810310e20024006807d017203ec2b481ed0ace15942e78011002606840f290d5073607ac03f801908920c9428580cd06260c3c27f8b75045500662ae85651666040c04290550a1e051c088853c8027068408180fb0aba159409e81c70f8e0c440328317247a14441a2844310f61e1c4fa8053003100460048fc70969003605c8453001a0f9c03e400d88a6003400480110342152c16584b48023114c0ca83ed026a01d4008800d0012040c01283890c1a0f8c00982a30cfe172c36489e11262066433840138056040c43880fb120e1a3415481c526964a3401b858b00250096015819508a603ec363827d05460094285804b0a95009607d80d5020621c42c590d5002715d400981231545004e0248e608023002408185690ace15742b28737062602e409a8453017e3904308875f00220f9c8df8733033e171c0098161061e008c87b86c705520822011c1030e66171c0ce803b24bd004e0818009026a18448df80090025006607d87d0801b040c00c800d07ce20540314019801a03ec081813d062e0c3418882150012008c2f7850b07f2018c0648019068a2be200cc10301f6296400c813d062a0c34188821510f213fc7e3806705be4682011c10301f600242b2819f224601cc09a80010027435425a400d820603ec2ae85650a1e023c04c4009820603ec00483c5001202e402340098012040c00691b5010a1114018400d801a002455787710482142c05c8452801b0024011800d020602e403a85690ace157401280bf217223a43b2801300d2090448e81f4804b1dbc08180fb078a02e404040238206000c37d400da1aa040c438802502060132004c0b9020601bc03880b10da6003452784490bde2bc409a802d0aca00240af929501523f1c388807f069e008a004c07101621b4c0068103149e11242f78af1026a1d94438802d01f600943708f7300f200fc97d9239008613fc32787c10cc204242e180f72152232c05281f104fa0abc1228051026a01dc00480b5006605ec3fb826f0d2e00bc0438ff9006a3e72019c10301f600cc02b40b596aa0cdc5c1403f820621c40068025007d02c60168081808e1dba038c02d00e1003608188710a7e03ec0818871005a02e487c85670aca00342e781a1064a05cc038876508923c7c28581551d7101c60238770805b02e4038802d020603ec10a8449016202049c440b1820603ec1f8813c8103040c07d80b100e200b422483e913a6040400c813d001a071c1a6810301f61f1c032876f217e0c8c39585c301021c443278fc6810330cc07d85690726057426586570fe64a540f486310c2e0bac12380811d0d02c6038802d020603ec09e8215016204d406f93890ece0c5c3b840b180e200b405c844a8113040c07d889c805b040c07d8215058600b405c822c805b1a2c016407180e201f608180b680e343e407d8103027a08542b2800d00c61f1c4e9834d05ba48f400c8101088e0fb43b783230b8601c409492d7016901c60d083970cde17942aa40678ad20892031c0b90269015619f880e805b000c3b84021801a00b402a802080a7028c0e382150276448c18a8271003205a40ff80b48077014c72b803b0efa435445e88c080b7000435f4055800624ec3b8404b801a0004074887100924bac02584ad13be28d4503821913d9012e5408b9917f60864564404984b20942023c017008e03b4025887100b6018c0018453001a152c024815f00aa05cc6be8e0301b214e47308187063e142c3b34055a1aa26343b290a900aa14646be8e6101b2380a031c003001a29fc87c823c80b7011c001804b026a00340d09221009a3f1c914805b14621a743578057029a375202dc04701da000c025800d034224fc910804d08a63f1c94a84ff131a42a497d834d08a63f1c94a9373026a48a443880330a722a3c02b8b8316aa0f0c5da40578d5e22d2019c03302ed013601f8870809703b40744047869a0d540234033896e00ca023c04d02fe03ec86a876521f207b40c188710006003402386f900e200cc0bb84b70095011e4388003001a011c29c8c1c809b01dc001800d0e7e009c0b8804d06aa29fc02b805b030a03ec0f28189014e3cbc78585ff03d607b406180471e222e0c065845b1815016e001800d007d015e0c7819b0ace173c01f404d800600340b881ad01f603ac0c2803f8a72061a001c355016e000c0268135041e00fc0e9404d800601340f6835500ae01341aa853f10e209342a28001007e0fec8d9938d030d015e29f8871049a15140008089144a30741488ba4809b0d540018099000e11fc7e3800101a2000c04c847300fa1d9429f806703761dfc4e5401f8e2213d4140400381c2040c001804d00ae01a40c791ad2356007a02bc003032a)))) (q (q (ReplayFast.packedGroup 6 0x2b0406592ad00f1010600b80a70226039c05c809700da0e44560401f8022005c021879b181e00fc07680a700820e8c054806f014a03443f087db012e004c3e787b31066011406589d110b600565718b2d07222d62008c01701560034008801300f603b405383a3002a008c01380008023005c006801f01da004200fc06f01da029a008c0ab00ba005c43880a7074601cc02280d700fa1f843ef87db0f9e1f64419805304fa0ef40eb804f02420254008807700ae007c0ac4095800a0002008c05d002e21c40eb90bd06a628642c3877103f20bbc0084053814e0e8c029885b012e01b40268391009101ce06b80ab00ba005c4388023014603b401980a7012a02bc003807d0fc21f6c3e7883300a601cc42d809700ee01340ae835303ae1dc404e82ef152d01f603e800c8157005c0344093802e2e7a02ec017017a031c43880ed00be01740358c0d0156166c037807d0fc21f3c3d980930102025c5fd800f80de251c0658b2b001e2b82049c0430d3e23145cb405da472017404980bf00d602ac606859b00de0342055c3a3177101c60218071005d008687c886a803f0e4c08480970251005601080148013002400f4001800202aa01cc03900290386000818681270004049801480d7000403540db800207ea06cc00102e5035e00081a081a700240bf40a78002029a068c27f0029033e0008166819b05d400a407b80f60052065c63b002903260008700818b0a2400a40c386c60052060c269002902fe00a800107a502f600084b48177000421640b98532005205bc137002902d60b78014813f000404f80148167000433b40b1a6f60052057c001044d02b6004926881534b7400a40a58e360052050c009137102560008246812300045f4408f90da0052044c001028d021e9d08014810b408400a4081a5ea005203fd2bb002901f6947801480f34b1400a4075a49a0052039c0f3002901c6145801480df02f400a406d81420052034c0011769019e0008c3e80c7000459340618002307202fc0011879016e07a801480af03bc00a405381e20052028c0010cd9013e0008b82809b00045aa404b801215c2024c00115bd011e147801480870a4400a403f896e005201dc00101ad00d60008bf880670024062402d80022a7a013c0b3001d008e00a800114c100763358004802b0074011803321f200545124023800200b200aca1d004e28d4000800901da008c01a89df0b36056c019839b142a115c1dc80150aee1dec04d8a3125f6435412f86e10dda051c40d857109ba27b44fd828d021a1d1c05683610ab500d600080230066009c50a8a3113be28d44a392fb006900ce0008032806f40ac00240278002050a011c001004600741dc802721f2295a01ac00513f1008e0008023001228940c0854480670ee453f402d8772295a013c001004728c400b8a7c802700240cd400f87220012000c009004e00cc0b18013000205fc0b8800f055a0302007c0090066009c0078001018a05040168023009e18349484023806600042248af10045003e004800102fe00cc0cd85b90b82171c00782a9054619c4346805a801f00242e08001018a00cc013800f0281009e00080268067005c004800102fe031407e854500260a4c5d2400f81fa003a00cc3b1003100c603080d2805700ac05d402f80262b7a014c09b0dc5009636a82ce804703f442140138012047c0094021896230d200cc1cb07261c9c1a282b70dce499454a401593be0e8c5034013801200040c280208023090485c913b07fa0262006c02b1815002e29c8a8e8013005c0818871001600242a08bb88017040c4388541020621c400a93850fb620cc1d18025003200ac005800901f628d405e8013067e2d5c15b800d01aa071c929400d804a0024005801500320e8c0818871270a1f6c419802b146a02f4009833f16ae0adc3f087cf0fba00040148ae1051618ec5fd839300462cac151800d0762004448d871d06a21e2c0f78090804728d4015930918820a2c000867d03fa19d401186370d7d008e1c98a3505161ff49ab821d012e15e4011402d80021b1a014ca350056000415492eb261a2cac1428e8d129e0122009ca3501f649340098ae101aa2cac15482851d0d009600c802b0002005408188710246002c00480fb027a1cdc01293850a821f6c51a8b85106602f419d93751cba3c7c57084ad143e2fea012cbb916c2265c4424023a51a308200cc0150012040c43885410a7228d45dc8c3d0f360a44620803d03522d5a00ac009020621c407d85411545004e1d8810301f60004151800d03961a04008836503aa46fc10a81c70f5601b40ed87c71f0e06e2008c1cb05460ec408180fb21660ca40e38642801b040c07d82a321ee26140e38266801701f40048011096a02e4006800b0012040c86a801303da04d41e7929509fe0ba4014915320a9004e00990d5002202e4006800b0012040c43880fb0ace21ac94a848f09fe0ba47c1911d023242a40678a568027435400880b9001a002c00485e9020603ec2b3856508a64a44119807f0b7e454c1a282e905b204f40ae810725ce02bc04a866c802302e4006800b0022435434c865510d6038c1368a4e8023002c0048103018221c2006c00d01be15742b38493016612340048fc7096a002c1998009020621c407d86c905461afc0ce86750e12395c2c582ed0d52) (ReplayFast.packedGroup 5 0x2e00b8009000e010c035826517f600e4051803301be01ea004cbb9000f001c0088017000643e4046400781da001c006804300224bec5a48003007a2a32003c00b0086004497d801b000e005c001851301da435487c8fc70dee1bb40048005007612a406a87d1002a13fc04b8091010202cc749401580223f1c0018513000e006c97d90d521f21bdc37680090ca21dec0128b5108be012a004c77b0112206c0258009004a263a005c01125f6000c02680ed21f2002c0028071007a00b2005c01125f6013419f837d0006018c060800a8023001c02280150af600743cd8775002e004422b80030b2e03b4053815b015218043ee80e110ae20ac03c84dd005e48cc0028023019d005600e80170022001c02280030a26019c02180ed014e03641d180810ea200f404b806d0029007600b8bbb002e0044001859701da029c0378007008a115c06b80b10fc21ecc25280c90fba215c3f2815b0d2a01e426e84df01c248cc0028ac08037026c00b80fd01c214e40014011973e08ec00640078006004c29f400380ba001c009800300224e3400b887110d23f1a003c01121aa1b847e3863700ba009c00e80ed003e005c43890f925f61dec04d80070a3e1dbc1998021003600340218acd180203745a4835f10b5008602e801101361dec00b8871003a001c06983ff003e012c26e90d50dc2009c97d80ed094e43e401081d7116200a4547809f021a1d1c1598a66805302a4037859b0fc21f6c3d988330946216c22b8043006900860268ab50dbe296c5a580c31689001e008877b00ba005c438809b003a02b4013802121aa03b400f80d3000e129c87c92fb1176026427f8077012e4d2c85b81d711624ccc29987150eca020c014806f00aa027c02d87cf1072216c03a8a3a8053017400880ed25f600340218a8d16e22d240908836803f017400880d3000e005c43890f925f61dec04d80290ca205f482580a111fe102429988bb003d009e055805d0022034c003801710e243e497d877b0136009c33a80c9174a0104076801d009613740498b3b17322b045378383018501060be81cf0781009e00b8b9f00ba004400b90f925f61dec04d8b3b174a2e640138ac101da00741c18a6f00961374061402780ba005c5cc801101a6129c97d80ed14de001408d8afe803f008427f809900ca264a00ec05d002243e497d8fc7126e1edc86f401180ba005c4388011003e024c076803f002e029c037859b003a004c03d80c515fe009c042807f16c21f2c93981b0804f011c0138ac0803b005c053859b00de00fc022894715fe0104023869f1582021c00e88650fca02da020c0171776029c0378041000a)) (q (ReplayFast.packedGroup 3 0xc86a87a100164b1c09087df1046002438388d91676023c066877707fe022c38a81508013000c3d0854717490016034800700061d84005806f0b360e8c05487e10fb620243d9883300ea001402780bd00921dec91c803701b600d4031802301a2115c1df84a306b2095c2a08030800b001c00187610746002c05487db106601d405e804921aa00240308707009a001401183348017000c00b802a8013151c00140018002010c0238ac0800f1cfc001c0ed000e303400b800700d6002c00b8003014600cc00484a70152048c3f087cf001a010c05c8097000e003a006c00700bd002e00180a30066002c01a80df0a7d) (q (ReplayFast.packedGroup 2 0xc05187a1001600fc037859b02d61dec7e390d50bd2002400688d9128e2bfc01b83b100a22b0400085c70c5618b4036804b024e02d427484e2801b000c7e3800921aa028c3d0800b24722b041418aff0066001c3bd8059090a1b5427f86610a0a009400c91528013002400180130a99002600187a116c2) (ReplayFast.packedGroup 0 0xb8007000203b40354001802e001400180bb000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34748 : (runProg 6 (evenMask 217) (s34748,get4 s34748 0) p34748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [6, 9] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h44 h63 h64 h72 h76 h78 h80 h84 h103 h108 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34748 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3533,(R Z7785 u116 116),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),(R (R Z4851 u72 72) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1770,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1770,Z1770⟩,⟨(R u49 Z2587 49),Z6923,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3771,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1204,(R (R Z5284 u63 63) u127 127),Z1204,Z1204⟩,⟨Z1963,Z6103,Z1963,Z1963⟩,⟨Z2820,Z7096,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4252 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z5544,Z1369,Z1369⟩,⟨Z2170,Z6516,Z2170,Z2170⟩,⟨Z2988,(R Z7314 u116 116),Z2988,Z2988⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4619 u63 63) u127 127),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1504 29),(R (R Z5701 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),Z6774,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,(R Z7540 u116 116),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,(R Z4885 u72 72),Z1119,Z1119⟩,⟨Z1822,(R (R Z5851 u63 63) u127 127),Z1822,Z1822⟩,⟨(R Z2653 u20 20),(R Z6976 u116 116),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z263,Z3854,Z263,Z263⟩,⟨(R u84 Z1232 84),Z5310,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1996,Z6188,Z1996,Z1996⟩,⟨Z2850,Z7128,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z518 12),Z4412,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1404,(R (R Z5580 u63 63) u127 127),Z1404,Z1404⟩,⟨Z2230,(R Z6608 u116 116),Z2230,Z2230⟩,⟨(R Z3024 u63 63),(R Z7347 u116 116),(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4690 u63 63) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1555 29),Z5734,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z6821,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3282 64),Z7625,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1146,(R Z5214 u103 103),Z1146,Z1146⟩,⟨Z1845,(R (R Z5872 u63 63) u127 127),Z1845,Z1845⟩,⟨Z2750,Z7029,Z2750,Z2750⟩⟩,⟨⟨Z320,(R Z3994 u72 72),Z320,Z320⟩,⟨(R u93 Z1299 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2049,Z6284,Z2049,Z2049⟩,⟨(R (R Z2888 u116 116) u128 128),Z7202,(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨(R Z563 u76 76),Z4504,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u12 Z1429 12),(R (R Z5616 u63 63) u127 127),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6713,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u64 Z3053 64),Z7491,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4726 u63 63) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u80 Z1638 80),(R Z5762 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2512 113),Z6846,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3373,(R Z7674 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1181,Z5253,Z1181,Z1181⟩,⟨Z1924,Z6024,Z1924,Z1924⟩,⟨Z2777,Z7060,Z2777,Z2777⟩⟩,⟨⟨Z360,(R Z4038 u72 72),Z360,Z360⟩,⟨Z1345,(R (R Z5507 u63 63) u127 127),Z1345,Z1345⟩,⟨(R u45 Z2089 45),Z6449,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2946,(R Z7251 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4554,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1479 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2315 109),Z6745,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z7514,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4799 u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1733,(R (R Z5788 u63 63) u127 127),Z1733,Z1733⟩,⟨(R u49 Z2529 49),Z6887,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3464,Z7725,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R Z7806 u116 116),(R u65 Z20 65)⟩,⟨Z1091,(R (R Z4860 u72 72) u103 103),Z1091,Z1091⟩,⟨Z1799,(R Z5832 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2591 49),Z6930,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1211,(R Z5288 u103 103),Z1211,Z1211⟩,⟨Z1968,Z6124,Z1968,Z1968⟩,⟨(R (R Z2837 u103 103) u127 127),Z7108,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z459,Z4356,Z459,Z459⟩,⟨Z1382,(R Z5559 u103 103),Z1382,Z1382⟩,⟨Z2180,Z6536,Z2180,Z2180⟩,⟨Z2993,Z7323,Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4634 u103 103),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1527 93),(R Z5709 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6794,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3205 u128 128),Z7544,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,(R Z4891 u72 72),Z1128,Z1128⟩,⟨(R u44 Z1826 44),(R (R Z5859 u63 63) u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2708 113),(R Z6986 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3866,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u84 Z1240 84),Z5425,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2032,Z6220,Z2032,Z2032⟩,⟨(R u64 Z2854 64),Z7143,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z531,Z4422,Z531,Z531⟩,⟨Z1408,Z5584,Z1408,Z1408⟩,⟨Z2234,Z6624,Z2234,Z2234⟩,⟨Z3033,Z7360,Z3033,Z3033⟩⟩,⟨⟨(R u84 Z921 84),Z4704,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1567 29),Z5743,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2476 80),Z6829,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3317,(R Z7637 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1151,Z5224,Z1151,Z1151⟩,⟨(R (R Z1865 u108 108) u116 116),Z5964,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2762,Z7041,Z2762,Z2762⟩⟩,⟨⟨Z325,(R Z4011 u72 72),Z325,Z325⟩,⟨Z1316,(R (R Z5480 u63 63) u127 127),Z1316,Z1316⟩,⟨Z2055,Z6372,Z2055,Z2055⟩,⟨(R (R Z2892 u116 116) u128 128),Z7206,(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4516,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u84 Z1444 84),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6720,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u64 Z3057 64),Z7497,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z962,(R (R Z4731 u63 63) u127 127),Z962,Z962⟩,⟨(R Z1654 u128 128),Z5769,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2516 113),Z6854,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3385,Z7688,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1190,(R Z5260 u103 103),Z1190,Z1190⟩,⟨Z1943,Z6056,Z1943,Z1943⟩,⟨Z2781,Z7082,Z2781,Z2781⟩⟩,⟨⟨Z369,(R (R (R Z4048 u63 63) u72 72) u127 127),Z369,Z369⟩,⟨Z1349,Z5521,Z1349,Z1349⟩,⟨(R u109 Z2110 109),Z6460,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2965,Z7267,Z2965,Z2965⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4576,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1485 93),Z5675,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6753,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3100 u116 116) u128 128),Z7519,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4808 u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1750,Z5797,Z1750,Z1750⟩,⟨(R u113 Z2553 113),Z6893,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3489,(R Z7735 u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,(R Z7834 u116 116),(R u65 Z24 65)⟩,⟨Z1102,(R Z4865 u72 72),Z1102,Z1102⟩,⟨(R Z1812 u103 103),Z5838,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),Z6949,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1221,Z5298,Z1221,Z1221⟩,⟨Z1973,Z6136,Z1973,Z1973⟩,⟨Z2841,Z7113,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4368 u63 63) u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1392,(R Z5563 u103 103),Z1392,Z1392⟩,⟨(R Z2185 u108 108),Z6560,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2997,Z7335,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4646 u63 63) u103 103) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5717 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z6807,Z2382,Z2382⟩,⟨Z3209,Z7559,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1137,(R (R (R Z4900 u63 63) u72 72) u127 127),Z1137,Z1137⟩,⟨Z1830,Z5864,Z1830,Z1830⟩,⟨(R u113 Z2720 113),(R Z6995 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨Z1254,Z5438,Z1254,Z1254⟩,⟨Z2037,Z6248,Z2037,Z2037⟩,⟨(R u64 Z2858 64),Z7165,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z555,Z4460,Z555,Z555⟩,⟨Z1412,Z5593,Z1412,Z1412⟩,⟨(R Z2238 u108 108),(R Z6668 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3045,Z7374,Z3045,Z3045⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4708 u63 63) u127 127),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1590 93),Z5747,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z6835,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3327,Z7652,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1160,Z5230,Z1160,Z1160⟩,⟨(R (R Z1869 u108 108) u116 116),Z5988,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2769,(R Z7047 u116 116),Z2769,Z2769⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4015 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1328,Z5492,Z1328,Z1328⟩,⟨Z2070,Z6412,Z2070,Z2070⟩,⟨Z2916,Z7227,Z2916,Z2916⟩⟩,⟨⟨(R u12 Z579 12),Z4534,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1452,Z5645,Z1452,Z1452⟩,⟨(R u45 Z2297 45),Z6732,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u44 Z3062 44),Z7504,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u84 Z971 84),(R Z4772 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5778 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6861,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3397,(R Z7699 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1195,Z5268,Z1195,Z1195⟩,⟨Z1949,Z6064,Z1949,Z1949⟩,⟨Z2785,Z7086,Z2785,Z2785⟩⟩,⟨⟨(R Z377 u16 16),Z4226,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1354,Z5528,Z1354,Z1354⟩,⟨(R u109 Z2122 109),Z6480,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2976,Z7285,Z2976,Z2976⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4587 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1490 93),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6762,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R (R Z3104 u108 108) u116 116) u128 128),(R Z7525 u116 116),(R (R (R Z3104 u108 108) u116 116) u128 128),(R (R (R Z3104 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R u84 Z1037 84) u116 116),(R Z4815 u72 72),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1754,Z5804,Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z6901,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3500,(R Z7754 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,Z7846,(R u65 Z28 65)⟩,⟨Z1112,(R (R Z4880 u72 72) u103 103),Z1112,Z1112⟩,⟨(R Z1817 u103 103),(R (R Z5846 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2649,Z6960,Z2649,Z2649⟩⟩,⟨⟨Z250,Z3830,Z250,Z250⟩,⟨(R Z1227 u20 20),(R (R Z5306 u63 63) u127 127),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1983,Z6160,Z1983,Z1983⟩,⟨Z2846,Z7120,Z2846,Z2846⟩⟩,⟨⟨(R Z509 u76 76),Z4384,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1400,Z5574,Z1400,Z1400⟩,⟨(R u44 Z2199 44),Z6584,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3009,Z7341,Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4660,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1535 93),(R (R Z5724 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),Z6816,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3278 64),Z7595,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1142,Z5208,Z1142,Z1142⟩,⟨(R u44 Z1835 44),(R (R Z5868 u63 63) u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2742,Z7006,Z2742,Z2742⟩⟩,⟨⟨Z303,Z3889,Z303,Z303⟩,⟨(R u93 Z1286 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2043,Z6264,Z2043,Z2043⟩,⟨Z2870,Z7180,Z2870,Z2870⟩⟩,⟨⟨(R Z559 u76 76),Z4474,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1417,Z5605,Z1417,Z1417⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6683,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3049,(R Z7386 u116 116),Z3049,Z3049⟩⟩,⟨⟨Z934,(R (R Z4718 u63 63) u127 127),Z934,Z934⟩,⟨Z1606,(R (R Z5751 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6840,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,Z7662,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3674,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1172,Z5235,Z1172,Z1172⟩,⟨(R u109 Z1905 109),(R Z6008 u116 116),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,Z7055,Z2773,Z2773⟩⟩,⟨⟨Z354,(R Z4027 u72 72),Z354,Z354⟩,⟨Z1337,Z5499,Z1337,Z1337⟩,⟨(R (R Z2080 u72 72) u103 103),Z6432,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2933 113),(R Z7242 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4546,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2309 45),Z6738,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3067,Z7509,Z3067,Z3067⟩⟩,⟨⟨Z988,(R Z4777 u72 72),Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5784,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6875,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3434,Z7708,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3741,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1199,Z5275,Z1199,Z1199⟩,⟨Z1956,Z6084,Z1956,Z1956⟩,⟨Z2803,Z7091,Z2803,Z2803⟩⟩,⟨⟨Z429,Z4244,Z429,Z429⟩,⟨Z1359,Z5538,Z1359,Z1359⟩,⟨(R u44 Z2150 44),Z6500,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2984,Z7309,Z2984,Z2984⟩⟩,⟨⟨(R u80 Z756 80),Z4606,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1497 93),Z5695,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z6769,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7534,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R u84 Z1041 84) u116 116),(R (R (R Z4825 u63 63) u72 72) u127 127),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1761,(R (R Z5813 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u49 Z2576 49),Z6915,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3506,Z7772,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3534,Z7789,(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),(R Z4854 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1786,(R Z5825 u103 103),Z1786,Z1786⟩,⟨(R u49 Z2588 49),Z6924,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3773,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1205,(R Z5285 u103 103),Z1205,Z1205⟩,⟨Z1964,Z6108,Z1964,Z1964⟩,⟨(R (R Z2834 u103 103) u127 127),Z7098,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,(R (R Z5550 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2171,Z6520,Z2171,Z2171⟩,⟨Z2989,Z7318,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4620 u63 63) u127 127),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1505 29),(R (R Z5704 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6775,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u64 Z3169 64),Z7541,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1121,(R Z4886 u72 72),Z1121,Z1121⟩,⟨(R u44 Z1823 44),(R (R Z5852 u63 63) u127 127),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2654 u20 20),Z6982,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R Z268 u14 14),Z3855,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1234 84),(R (R Z5311 u63 63) u127 127),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1999,Z6196,Z1999,Z1999⟩,⟨(R u64 Z2851 64),(R Z7131 u116 116),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4418 u63 63) u127 127),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1405,Z5581,Z1405,Z1405⟩,⟨Z2231,Z6612,Z2231,Z2231⟩,⟨(R Z3025 u63 63),Z7348,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4691 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1556 29),Z5735,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R Z6823 u116 116),Z2435,Z2435⟩,⟨(R u64 Z3283 64),Z7633,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1147,Z5217,Z1147,Z1147⟩,⟨Z1848,Z5874,Z1848,Z1848⟩,⟨Z2752,Z7037,Z2752,Z2752⟩⟩,⟨⟨Z321,(R Z4006 u72 72),Z321,Z321⟩,⟨Z1304,Z5469,Z1304,Z1304⟩,⟨Z2050,Z6288,Z2050,Z2050⟩,⟨(R Z2889 u116 116),Z7203,(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨Z564,(R (R Z4510 u63 63) u127 127),Z564,Z564⟩,⟨(R u12 Z1432 12),Z5623,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6714,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3054,Z7492,Z3054,Z3054⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4727 u63 63) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u80 Z1640 80),(R Z5763 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2513 113),Z6848,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3375,(R Z7676 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1183,Z5254,Z1183,Z1183⟩,⟨Z1936,Z6032,Z1936,Z1936⟩,⟨Z2778,(R Z7062 u116 116),Z2778,Z2778⟩⟩,⟨⟨Z363,(R Z4040 u72 72),Z363,Z363⟩,⟨Z1346,(R (R Z5508 u63 63) u127 127),Z1346,Z1346⟩,⟨(R u45 Z2090 45),Z6451,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2958,Z7255,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4559 u103 103),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1481 29),(R Z5664 u103 103),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2316 109),Z6746,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3072 44),(R Z7516 u116 116),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4802 u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1735,(R Z5791 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z6889,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3465,Z7728,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,Z7808,(R u65 Z21 65)⟩,⟨Z1095,(R Z4862 u72 72),Z1095,Z1095⟩,⟨Z1800,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1800,Z1800⟩,⟨(R u113 Z2612 113),Z6946,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3795,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1215,(R Z5289 u103 103),Z1215,Z1215⟩,⟨Z1969,Z6127,Z1969,Z1969⟩,⟨(R (R Z2838 u103 103) u127 127),Z7109,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z462 12),Z4358,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1383,(R Z5560 u103 103),Z1383,Z1383⟩,⟨Z2182,(R Z6548 u116 116),Z2182,Z2182⟩,⟨Z2994,Z7324,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4638 u103 103),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1528 93),Z5712,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),Z6798,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3206 u128 128),(R Z7553 u116 116),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1131,Z1131⟩,⟨(R u44 Z1827 44),(R (R Z5861 u63 63) u127 127),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2713 113),Z6988,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z283,Z3868,Z283,Z283⟩,⟨Z1242,Z5426,Z1242,Z1242⟩,⟨Z2033,Z6228,Z2033,Z2033⟩,⟨(R u64 Z2855 64),Z7148,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z550,Z4426,Z550,Z550⟩,⟨Z1409,(R (R Z5585 u63 63) u127 127),Z1409,Z1409⟩,⟨Z2235,(R Z6656 u116 116),Z2235,Z2235⟩,⟨Z3034,Z7362,Z3034,Z3034⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4705 u63 63) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1580 93),Z5744,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6830,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3319,Z7641,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1154,Z5225,Z1154,Z1154⟩,⟨(R Z1866 u108 108),Z5968,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2763,Z7042,Z2763,Z2763⟩⟩,⟨⟨Z340,(R Z4012 u72 72),Z340,Z340⟩,⟨Z1321,(R Z5483 u103 103),Z1321,Z1321⟩,⟨Z2056,Z6384,Z2056,Z2056⟩,⟨Z2893,Z7207,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z573 12),(R Z4522 u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1446,(R (R Z5637 u63 63) u127 127),Z1446,Z1446⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6723,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z7501,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4732 u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5771,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6857 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3392,Z7689,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3694,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1191,Z5264,Z1191,Z1191⟩,⟨Z1945,Z6057,Z1945,Z1945⟩,⟨Z2782,Z7083,Z2782,Z2782⟩⟩,⟨⟨Z372,Z4198,Z372,Z372⟩,⟨Z1350,Z5522,Z1350,Z1350⟩,⟨(R u109 Z2115 109),Z6464,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2970,(R Z7278 u116 116),Z2970,Z2970⟩⟩,⟨⟨Z724,Z4580,Z724,Z724⟩,⟨(R u93 Z1486 93),Z5678,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z6756,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7520,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4809 u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1751,Z5798,Z1751,Z1751⟩,⟨(R u113 Z2554 113),(R Z6895 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3493,Z7736,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R Z7835 u116 116),(R u65 Z25 65)⟩,⟨Z1107,(R (R (R Z4867 u63 63) u72 72) u127 127),Z1107,Z1107⟩,⟨(R Z1813 u103 103),Z5840,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2616 113),Z6950,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1223 u20 20),Z5299,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1974,(R Z6148 u116 116),Z1974,Z1974⟩,⟨(R u64 Z2842 64),Z7114,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u78 Z502 78),Z4378,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1393,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1393,Z1393⟩,⟨Z2189,Z6564,Z2189,Z2189⟩,⟨Z2998,(R Z7337 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5718,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2384 45),Z6809,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3275 64),Z7568,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1139,(R Z4901 u72 72),Z1139,Z1139⟩,⟨(R u44 Z1832 44),(R (R Z5865 u63 63) u127 127),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2726 113),Z6999,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3876,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1255 29),Z5441,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2038,Z6252,Z2038,Z2038⟩,⟨Z2859,Z7176,Z2859,Z2859⟩⟩,⟨⟨Z556,(R (R Z4466 u63 63) u127 127),Z556,Z556⟩,⟨Z1413,Z5595,Z1413,Z1413⟩,⟨(R Z2239 u108 108),Z6676,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3046 u127 127),Z7375,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z926,Z4710,Z926,Z926⟩,⟨(R u93 Z1591 93),Z5748,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z6836,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,(R Z7654 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,Z5231,Z1161,Z1161⟩,⟨(R (R Z1870 u108 108) u116 116),Z5992,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2770,Z7048,Z2770,Z2770⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4018 u72 72) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1329,(R (R Z5493 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2073,Z6416,Z2073,Z2073⟩,⟨(R u113 Z2921 113),Z7229,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4538,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u84 Z1454 84),(R (R Z5646 u63 63) u127 127),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2300 45),Z6734,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3063 64),(R Z7506 u116 116),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z979,(R Z4773 u72 72),Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5780,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,(R Z6869 u116 116),Z2522,Z2522⟩,⟨Z3399,Z7703,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1196,Z5271,Z1196,Z1196⟩,⟨Z1951,Z6068,Z1951,Z1951⟩,⟨Z2786,Z7087,Z2786,Z2786⟩⟩,⟨⟨(R Z378 u16 16),Z4231,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1355,(R (R Z5531 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u109 Z2128 109),Z6484,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2978,Z7290,Z2978,Z2978⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4588 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5692 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z6766,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,Z7527,Z3105,Z3105⟩⟩,⟨⟨(R (R u84 Z1038 84) u116 116),(R Z4821 u72 72),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1755,(R (R Z5806 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z6903,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3501,(R Z7757 u116 116),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3566,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R (R Z4881 u72 72) u103 103),Z1114,Z1114⟩,⟨Z1818,Z5847,Z1818,Z1818⟩,⟨(R Z2650 u20 20),Z6971,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z251,Z3837,Z251,Z251⟩,⟨(R u84 Z1228 84),Z5307,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1984,Z6164,Z1984,Z1984⟩,⟨Z2847,(R Z7122 u116 116),Z2847,Z2847⟩⟩,⟨⟨Z512,(R Z4390 u103 103),Z512,Z512⟩,⟨Z1401,(R (R Z5576 u63 63) u127 127),Z1401,Z1401⟩,⟨Z2203,Z6588,Z2203,Z2203⟩,⟨(R Z3021 u63 63),Z7343,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨Z883,(R (R Z4670 u63 63) u127 127),Z883,Z883⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5727 u103 103),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2397 45),Z6818,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3279 64),Z7597,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1143,Z5209,Z1143,Z1143⟩,⟨(R u44 Z1836 44),Z5869,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2743,Z7007,Z2743,Z2743⟩⟩,⟨⟨Z308,(R Z3984 u72 72),Z308,Z308⟩,⟨(R u93 Z1287 93),Z5459,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,(R Z6272 u116 116),Z2045,Z2045⟩,⟨Z2876,(R Z7182 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R Z560 u76 76),(R Z4482 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1419 12),(R (R Z5607 u63 63) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u44 Z2247 44),Z6692,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3050 u127 127),Z7390,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z936,(R (R Z4719 u63 63) u127 127),Z936,Z936⟩,⟨(R u64 Z1615 64),(R (R Z5752 u63 63) u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u113 Z2509 113),(R Z6842 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3352,Z7663,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1177,(R (R Z5246 u63 63) u127 127),Z1177,Z1177⟩,⟨(R u109 Z1906 109),Z6012,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,Z7056,Z2774,Z2774⟩⟩,⟨⟨Z356,(R Z4030 u72 72),Z356,Z356⟩,⟨Z1341,(R (R Z5502 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2082 u72 72),Z6436,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u113 Z2934 113),Z7244,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4550 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),Z5658,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),Z6739,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u44 Z3068 44),Z7510,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4778 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1712,(R (R Z5785 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z6876,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3460,Z7710,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3756,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1200,(R (R Z5276 u63 63) u127 127),Z1200,Z1200⟩,⟨Z1957,Z6088,Z1957,Z1957⟩,⟨Z2806,Z7092,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z434 65),Z4246,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z5539,Z1360,Z1360⟩,⟨(R u44 Z2151 44),Z6504,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2985,Z7310,Z2985,Z2985⟩⟩,⟨⟨(R u80 Z757 80),Z4608,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5697 u63 63) u127 127),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2337 45),Z6770,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7535,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1042,(R (R (R Z4837 u63 63) u72 72) u127 127),Z1042,Z1042⟩,⟨Z1762,(R (R Z5815 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u49 Z2577 49),Z6918,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3527,Z7773,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R Z7803 u116 116),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),(R Z4855 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1788,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1788,Z1788⟩,⟨(R u49 Z2589 49),(R Z6926 u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z194,Z3774,Z194,Z194⟩,⟨Z1209,(R Z5286 u103 103),Z1209,Z1209⟩,⟨Z1966,Z6120,Z1966,Z1966⟩,⟨(R Z2835 u127 127),Z7099,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4336,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1380,Z5554,Z1380,Z1380⟩,⟨Z2172,Z6524,Z2172,Z2172⟩,⟨Z2990,Z7320,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4622 u103 103),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5706 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2360 109),Z6776,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3183,Z7542,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z35,Z3577,Z35,Z35⟩,⟨Z1124,(R (R (R Z4888 u63 63) u72 72) u127 127),Z1124,Z1124⟩,⟨Z1824,Z5854,Z1824,Z1824⟩,⟨Z2681,Z6983,Z2681,Z2681⟩⟩,⟨⟨(R Z269 u14 14),Z3857,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1236,(R (R Z5312 u63 63) u127 127),Z1236,Z1236⟩,⟨Z2001,Z6200,Z2001,Z2001⟩,⟨Z2852,Z7137,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4419 u63 63) u127 127),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1406,Z5582,Z1406,Z1406⟩,⟨Z2232,Z6616,Z2232,Z2232⟩,⟨Z3028,Z7351,Z3028,Z3028⟩⟩,⟨⟨Z908,Z4695,Z908,Z908⟩,⟨(R u29 Z1564 29),(R (R Z5737 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6824,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R u64 Z3284 64),Z7634,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,Z5218,Z1148,Z1148⟩,⟨Z1851,Z5956,Z1851,Z1851⟩,⟨Z2754,Z7039,Z2754,Z2754⟩⟩,⟨⟨Z322,(R Z4008 u72 72),Z322,Z322⟩,⟨Z1307,(R (R Z5472 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2051,Z6356,Z2051,Z2051⟩,⟨(R Z2890 u128 128),Z7204,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4511 u63 63) u127 127),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u84 Z1441 84),(R (R Z5624 u63 63) u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6715,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u44 Z3055 44),Z7493,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4728 u63 63) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u80 Z1644 80),(R Z5764 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2514 113),(R Z6850 u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3382,Z7678,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1184,Z5255,Z1184,Z1184⟩,⟨Z1937,Z6040,Z1937,Z1937⟩,⟨Z2779,Z7064,Z2779,Z2779⟩⟩,⟨⟨Z365,(R (R (R Z4046 u63 63) u72 72) u127 127),Z365,Z365⟩,⟨Z1347,Z5516,Z1347,Z1347⟩,⟨(R u45 Z2095 45),Z6452,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2959,Z7257,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4568,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1483 29),Z5667,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z6748,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3082,Z7517,Z3082,Z3082⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4803 u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1736,(R Z5792 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2531 49),Z6891,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3467,Z7730,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,Z7810,(R u65 Z22 65)⟩,⟨Z1096,(R Z4863 u72 72),Z1096,Z1096⟩,⟨Z1801,(R (R (R Z5836 u63 63) u103 103) u127 127),Z1801,Z1801⟩,⟨(R u113 Z2613 113),Z6947,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3797,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1216,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1216,Z1216⟩,⟨Z1971,Z6128,Z1971,Z1971⟩,⟨(R (R Z2839 u103 103) u127 127),Z7110,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z475 12),Z4360,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1389,(R Z5561 u103 103),Z1389,Z1389⟩,⟨(R Z2183 u108 108),Z6552,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2995,Z7332,Z2995,Z2995⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4640 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5714,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6801,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3207 u128 128),(R Z7554 u116 116),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3594,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,(R Z4895 u72 72),Z1134,Z1134⟩,⟨Z1828,(R (R Z5862 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u113 Z2714 113),Z6990,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3873,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1245 84),Z5427,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2034,Z6244,Z2034,Z2034⟩,⟨Z2856,Z7149,Z2856,Z2856⟩⟩,⟨⟨Z551,Z4450,Z551,Z551⟩,⟨Z1410,(R (R Z5586 u63 63) u127 127),Z1410,Z1410⟩,⟨(R Z2236 u108 108),(R Z6660 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3035,(R Z7364 u116 116),Z3035,Z3035⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4706 u63 63) u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1581 93),Z5745,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),Z6831,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3320,Z7643,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨Z1155,Z5228,Z1155,Z1155⟩,⟨(R Z1867 u116 116),Z5980,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2764,Z7044,Z2764,Z2764⟩⟩,⟨⟨Z343,(R Z4013 u72 72),Z343,Z343⟩,⟨Z1322,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1322,Z1322⟩,⟨Z2067,Z6404,Z2067,Z2067⟩,⟨(R u49 Z2895 49),(R Z7209 u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4526,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u84 Z1448 84),(R (R Z5642 u63 63) u127 127),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6729,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u44 Z3060 44),Z7502,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u84 Z968 84),(R Z4769 u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5773 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z6858,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3393,(R Z7691 u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1192,Z5265,Z1192,Z1192⟩,⟨Z1946,Z6059,Z1946,Z1946⟩,⟨Z2783,Z7084,Z2783,Z2783⟩⟩,⟨⟨(R Z374 u16 16),Z4210,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1352,Z5526,Z1352,Z1352⟩,⟨(R u109 Z2116 109),(R Z6472 u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2973,(R Z7280 u116 116),Z2973,Z2973⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4585 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5681 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6759,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7522,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u84 Z1032 84),(R (R (R Z4812 u63 63) u72 72) u127 127),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1752,(R (R Z5801 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u113 Z2555 113),Z6898,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3495,Z7739,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3550,(R Z7840 u116 116),(R u65 Z26 65)⟩,⟨Z1108,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1108,Z1108⟩,⟨(R Z1814 u103 103),(R (R Z5842 u63 63) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2617 113),Z6951,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3818,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1224 u20 20),Z5300,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1975,Z6152,Z1975,Z1975⟩,⟨Z2844,Z7116,Z2844,Z2844⟩⟩,⟨⟨(R u78 Z503 78),Z4380,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1394,Z5568,Z1394,Z1394⟩,⟨(R u44 Z2197 44),Z6572,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2999,Z7338,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),Z5720,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),(R Z6812 u116 116),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3276 64),(R Z7572 u116 116),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,(R (R (R Z4902 u63 63) u72 72) u127 127),Z1140,Z1140⟩,⟨(R u44 Z1833 44),Z5866,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2731,Z7001,Z2731,Z2731⟩⟩,⟨⟨(R Z296 u72 72),Z3877,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1267 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2039,Z6256,Z2039,Z2039⟩,⟨(R u64 Z2860 64),Z7177,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z557,(R (R Z4468 u63 63) u127 127),Z557,Z557⟩,⟨Z1414,(R (R Z5597 u63 63) u127 127),Z1414,Z1414⟩,⟨(R Z2240 u108 108),Z6680,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3047 u127 127),(R Z7383 u116 116),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z927,Z4712,Z927,Z927⟩,⟨(R u93 Z1593 93),(R (R Z5749 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6837,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,Z7658,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,Z5232,Z1167,Z1167⟩,⟨Z1871,Z5996,Z1871,Z1871⟩,⟨Z2771,Z7049,Z2771,Z2771⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4020 u72 72) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1330,Z5496,Z1330,Z1330⟩,⟨(R (R Z2078 u72 72) u103 103),Z6420,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2927 113),Z7230,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4539,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u84 Z1457 84),(R (R Z5649 u63 63) u127 127),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2303 45),Z6736,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z7507,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨Z980,(R Z4774 u72 72),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5782 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6870 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3410,(R Z7706 u116 116),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1197,Z5272,Z1197,Z1197⟩,⟨Z1953,Z6072,Z1953,Z1953⟩,⟨Z2787,(R Z7089 u116 116),Z2787,Z2787⟩⟩,⟨⟨(R Z379 u16 16),Z4240,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1356,(R Z5534 u103 103),Z1356,Z1356⟩,⟨Z2133,Z6488,Z2133,Z2133⟩,⟨Z2979,Z7307,Z2979,Z2979⟩⟩,⟨⟨Z750,(R Z4590 u103 103),Z750,Z750⟩,⟨(R u93 Z1493 93),Z5693,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z6767,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7531,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u84 Z1039 84) u116 116),(R Z4822 u72 72),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1759,Z5809,Z1759,Z1759⟩,⟨(R Z2574 u116 116),Z6908,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3503,Z7761,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3570,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1117,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z1117,Z1117⟩,⟨(R u44 Z1820 44),(R (R Z5849 u63 63) u127 127),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2651 u20 20),Z6973,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z259,Z3847,Z259,Z259⟩,⟨Z1229,Z5308,Z1229,Z1229⟩,⟨Z1987,Z6172,Z1987,Z1987⟩,⟨(R u64 Z2848 64),Z7123,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u12 Z513 12),Z4402,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1402,Z5577,Z1402,Z1402⟩,⟨Z2209,Z6592,Z2209,Z2209⟩,⟨(R Z3022 u63 63),Z7344,(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨Z901,(R (R Z4671 u63 63) u127 127),Z901,Z901⟩,⟨Z1553,(R Z5728 u103 103),Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z6819,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3280 64),Z7608,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1144,Z5211,Z1144,Z1144⟩,⟨Z1837,(R (R Z5870 u63 63) u127 127),Z1837,Z1837⟩,⟨Z2748,Z7014,Z2748,Z2748⟩⟩,⟨⟨Z309,(R Z3990 u72 72),Z309,Z309⟩,⟨(R u93 Z1292 93),Z5460,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2046,Z6276,Z2046,Z2046⟩,⟨Z2882,Z7183,Z2882,Z2882⟩⟩,⟨⟨(R Z561 u76 76),Z4494,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u12 Z1423 12),(R Z5609 u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6696,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R Z3051 u127 127),Z7489,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z953,(R (R Z4720 u63 63) u127 127),Z953,Z953⟩,⟨(R u64 Z1624 64),(R Z5753 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2510 113),Z6843,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3357,Z7665,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1178,Z5247,Z1178,Z1178⟩,⟨(R u109 Z1917 109),Z6016,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2775,Z7057,Z2775,Z2775⟩⟩,⟨⟨Z357,(R Z4034 u72 72),Z357,Z357⟩,⟨Z1342,Z5503,Z1342,Z1342⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨(R u113 Z2939 113),Z7245,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4551 u63 63) u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1474 29),Z5659,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z6740,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z7512,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4781 u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1729,Z5786,Z1729,Z1729⟩,⟨(R u49 Z2527 49),Z6884,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3462,(R Z7720 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3763,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1201,Z5280,Z1201,Z1201⟩,⟨Z1960,Z6092,Z1960,Z1960⟩,⟨(R Z2809 u63 63),Z7093,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4250 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,Z5540,Z1362,Z1362⟩,⟨(R u44 Z2152 44),(R Z6511 u116 116),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2986,Z7311,Z2986,Z2986⟩⟩,⟨⟨(R u80 Z758 80),Z4612,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1501 29),Z5699,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z6771,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7536,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4839 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1763,(R (R Z5816 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2578 49),Z6920,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3528,Z7774,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3538,(R Z7804 u116 116),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1789,Z1789⟩,⟨(R u49 Z2590 49),Z6929,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1210,(R Z5287 u103 103),Z1210,Z1210⟩,⟨Z1967,Z6123,Z1967,Z1967⟩,⟨(R Z2836 u103 103),Z7107,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z455 u77 77),Z4350,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1381,(R (R Z5558 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2179,Z6528,Z2179,Z2179⟩,⟨Z2991,Z7322,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z813 80),(R Z4627 u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1509 29),(R (R Z5707 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),Z6777,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3202,Z7543,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,(R Z4889 u72 72),Z1125,Z1125⟩,⟨Z1825,(R (R Z5856 u63 63) u127 127),Z1825,Z1825⟩,⟨(R u49 Z2682 49),Z6984,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3861,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u84 Z1238 84),Z5420,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2030,(R Z6212 u116 116),Z2030,Z2030⟩,⟨Z2853,(R Z7139 u116 116),Z2853,Z2853⟩⟩,⟨⟨Z528,(R (R Z4420 u63 63) u127 127),Z528,Z528⟩,⟨Z1407,(R (R Z5583 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2233,Z6620,Z2233,Z2233⟩,⟨Z3029,Z7354,Z3029,Z3029⟩⟩,⟨⟨(R u84 Z920 84),Z4698,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1565 29),(R (R Z5742 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2470 80),Z6826,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 (R Z3289 u63 63) 64),Z7635,(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1149,(R (R Z5221 u63 63) u127 127),Z1149,Z1149⟩,⟨Z1857,Z5960,Z1857,Z1857⟩,⟨Z2757,Z7040,Z2757,Z2757⟩⟩,⟨⟨Z323,(R Z4010 u72 72),Z323,Z323⟩,⟨Z1309,Z5474,Z1309,Z1309⟩,⟨Z2053,Z6368,Z2053,Z2053⟩,⟨(R (R Z2891 u116 116) u128 128),Z7205,(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4512 u63 63) u127 127),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1443,(R Z5627 u103 103),Z1443,Z1443⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6719,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3056,(R Z7495 u116 116),Z3056,Z3056⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4730 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u80 Z1649 80),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2515 113),Z6851,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3384,Z7680,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3689,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1186,(R (R Z5257 u63 63) u127 127),Z1186,Z1186⟩,⟨Z1940,Z6052,Z1940,Z1940⟩,⟨Z2780,Z7066,Z2780,Z2780⟩⟩,⟨⟨Z366,(R (R (R Z4047 u63 63) u72 72) u127 127),Z366,Z366⟩,⟨Z1348,(R (R Z5520 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2107,Z6456,Z2107,Z2107⟩,⟨Z2962,(R Z7259 u116 116),Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4574,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 Z1484 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6752,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),Z7518,(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4806 u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1749,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1749,Z1749⟩,⟨(R u49 Z2532 49),Z6892,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,Z7733,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R Z7833 u116 116),(R u65 Z23 65)⟩,⟨Z1101,(R Z4864 u72 72),Z1101,Z1101⟩,⟨Z1811,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1811,Z1811⟩,⟨(R u113 Z2614 113),Z6948,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1217,(R (R Z5297 u63 63) u127 127),Z1217,Z1217⟩,⟨Z1972,Z6132,Z1972,Z1972⟩,⟨Z2840,(R Z7112 u116 116),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4366 u63 63) u127 127),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1390,(R Z5562 u103 103),Z1390,Z1390⟩,⟨(R Z2184 u108 108),Z6556,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2996,Z7334,Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4642 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),(R (R Z5716 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6804,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3208 u128 128),(R Z7555 u116 116),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1135,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1135,Z1135⟩,⟨(R u44 Z1829 44),Z5863,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2719 113),Z6992,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3874,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1251 u72 72),(R (R Z5430 u63 63) u127 127),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2036,Z6247,Z2036,Z2036⟩,⟨(R u64 Z2857 64),Z7150,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z554,Z4456,Z554,Z554⟩,⟨Z1411,Z5587,Z1411,Z1411⟩,⟨(R Z2237 u108 108),(R Z6664 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3041,(R Z7371 u116 116),Z3041,Z3041⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4707 u63 63) u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1582 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),(R Z6833 u116 116),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3325,(R Z7646 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,Z5229,Z1158,Z1158⟩,⟨(R (R Z1868 u108 108) u116 116),Z5984,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2768,Z7045,Z2768,Z2768⟩⟩,⟨⟨(R Z347 u72 72),(R Z4014 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1327,Z5490,Z1327,Z1327⟩,⟨Z2068,Z6408,Z2068,Z2068⟩,⟨(R u49 Z2908 49),Z7213,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4530,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u84 Z1450 84),Z5644,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u44 Z2263 44),Z6731,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3061,Z7503,Z3061,Z3061⟩⟩,⟨⟨(R u84 Z969 84),(R Z4770 u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5776,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6859,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3395,Z7695,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,(R (R Z5267 u63 63) u127 127),Z1193,Z1193⟩,⟨Z1948,Z6060,Z1948,Z1948⟩,⟨Z2784,Z7085,Z2784,Z2784⟩⟩,⟨⟨(R Z375 u16 16),Z4219,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1353,Z5527,Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z6476,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2975,(R Z7281 u116 116),Z2975,Z2975⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4586 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5682 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z6760,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),Z7523,(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u84 Z1036 84),(R Z4814 u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1753,Z5803,Z1753,Z1753⟩,⟨(R u113 Z2556 113),Z6899,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3498,(R Z7742 u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,Z7844,(R u65 Z27 65)⟩,⟨Z1111,(R (R Z4877 u72 72) u103 103),Z1111,Z1111⟩,⟨Z1815,Z5844,Z1815,Z1815⟩,⟨(R Z2626 u116 116),(R Z6953 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R Z1226 u20 20),(R (R Z5302 u63 63) u127 127),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1976,Z6156,Z1976,Z1976⟩,⟨(R u64 Z2845 64),Z7119,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u78 Z504 78),Z4382,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1396,(R (R Z5571 u63 63) u127 127),Z1396,Z1396⟩,⟨(R u44 Z2198 44),(R Z6580 u116 116),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3003,Z7340,Z3003,Z3003⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4658,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5722,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2393 45),Z6813,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3277 64),Z7586,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1141,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1141,Z1141⟩,⟨Z1834,(R (R Z5867 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2734,(R Z7003 u116 116),Z2734,Z2734⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨(R u93 Z1281 93),Z5449,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2040,Z6260,Z2040,Z2040⟩,⟨Z2869,Z7179,Z2869,Z2869⟩⟩,⟨⟨Z558,Z4470,Z558,Z558⟩,⟨(R u12 Z1416 12),Z5603,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2241,Z6681,Z2241,Z2241⟩,⟨(R Z3048 u127 127),(R Z7384 u116 116),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z929,Z4714,Z929,Z929⟩,⟨(R Z1604 u127 127),Z5750,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2507 113),Z6839,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R Z7661 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1169,(R (R Z5234 u63 63) u127 127),Z1169,Z1169⟩,⟨(R u45 Z1873 45),Z6000,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2772,Z7054,Z2772,Z2772⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4022 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1336,(R (R Z5498 u63 63) u127 127),Z1336,Z1336⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6428 u116 116),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u113 Z2928 113),Z7238,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4542,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R Z1462 u76 76),(R (R Z5651 u63 63) u127 127),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2304 45),Z6737,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u44 Z3066 44),Z7508,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z981,(R Z4775 u72 72),Z981,Z981⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5783,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6872 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,Z7707,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3738,Z141,Z141⟩,⟨Z1198,Z5273,Z1198,Z1198⟩,⟨Z1954,(R Z6080 u116 116),Z1954,Z1954⟩,⟨Z2797,Z7090,Z2797,Z2797⟩⟩,⟨⟨Z406,Z4242,Z406,Z406⟩,⟨Z1357,Z5537,Z1357,Z1357⟩,⟨Z2136,Z6496,Z2136,Z2136⟩,⟨Z2983,Z7308,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z755 80),(R Z4591 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1495 93),Z5694,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z6768,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7533 u116 116),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R u84 Z1040 84) u116 116),(R Z4823 u72 72),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1760,(R (R Z5810 u63 63) u127 127),Z1760,Z1760⟩,⟨Z2575,Z6909,Z2575,Z2575⟩,⟨Z3505,(R Z7770 u116 116),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R Z4883 u72 72),Z1118,Z1118⟩,⟨Z1821,Z5850,Z1821,Z1821⟩,⟨(R Z2652 u20 20),Z6974,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z260,Z3850,Z260,Z260⟩,⟨Z1231,(R (R Z5309 u63 63) u127 127),Z1231,Z1231⟩,⟨Z1989,Z6184,Z1989,Z1989⟩,⟨(R u64 Z2849 64),Z7124,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u12 Z517 12),Z4408,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1403,Z5579,Z1403,Z1403⟩,⟨Z2229,Z6596,Z2229,Z2229⟩,⟨Z3023,Z7345,Z3023,Z3023⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4672 u63 63) u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1554 29),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),Z6820,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3281 64),(R Z7618 u116 116),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1145,Z5212,Z1145,Z1145⟩,⟨(R u44 Z1838 44),(R (R Z5871 u63 63) u127 127),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2749,(R Z7025 u116 116),Z2749,Z2749⟩⟩,⟨⟨Z310,(R Z3992 u72 72),Z310,Z310⟩,⟨(R u93 Z1293 93),Z5461,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2048,Z6280,Z2048,Z2048⟩,⟨(R (R Z2887 u116 116) u128 128),Z7185,(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4502,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1425 12),Z5612,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6704,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3052,Z7490,Z3052,Z3052⟩⟩,⟨⟨Z954,Z4722,Z954,Z954⟩,⟨(R Z1627 u16 16),(R (R Z5760 u63 63) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2511 113),Z6844,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3359,(R Z7673 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3679,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1180,(R Z5250 u103 103),Z1180,Z1180⟩,⟨(R Z1920 u103 103),Z6020,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2776,Z7059,Z2776,Z2776⟩⟩,⟨⟨Z359,(R Z4036 u72 72),Z359,Z359⟩,⟨Z1343,(R (R Z5505 u63 63) u127 127),Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z6444,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,Z7248,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4552 u63 63) u127 127),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1477 29),Z5660,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),(R Z6742 u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3070 64),Z7513,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1730,(R (R Z5787 u63 63) u127 127),Z1730,Z1730⟩,⟨(R u49 Z2528 49),Z6885,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,(R Z7721 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3767,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1203,Z5283,Z1203,Z1203⟩,⟨Z1962,Z6096,Z1962,Z1962⟩,⟨Z2817,Z7095,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4251 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,(R (R Z5541 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2156,(R Z6512 u116 116),Z2156,Z2156⟩,⟨Z2987,Z7312,Z2987,Z2987⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4618 u63 63) u127 127),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1502 29),Z5700,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),(R Z6773 u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7537,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,(R Z5819 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z6921,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3531,(R Z7782 u116 116),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34748 ok34748)
