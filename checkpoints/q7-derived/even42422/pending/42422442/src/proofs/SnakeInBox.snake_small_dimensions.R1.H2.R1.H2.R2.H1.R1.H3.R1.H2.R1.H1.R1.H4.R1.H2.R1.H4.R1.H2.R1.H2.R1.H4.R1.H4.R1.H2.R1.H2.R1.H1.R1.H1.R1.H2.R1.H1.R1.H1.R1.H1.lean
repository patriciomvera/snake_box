import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s26020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 59926672416781) (lf 123158187999296) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793800333) (lf 6789149506826970382372) (lf 121509793800333) (lf 121509793800333)) (lf 8855504637150434525356)) (node (node (lf 13624270987) (lf 8855301925681393827856) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 1130534357884059662) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 14496235568) (lf 135804250415303) (lf 135804250415303)) (lf 1135041812513849524)) (node (node (lf 9731932296) (lf 131953475846196) (lf 9731932296) (lf 9731932296)) (node (lf 516147) (lf 15570526312) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 9445840970003470270552) (lf 16980386013) (lf 16980386013)) (lf 70926889525345)) (node (node (lf 122056462254230) (lf 7084333437505344225310) (lf 122056462254230) (lf 122056462254230)) (node (lf 125907840344261) (lf 90169349013516) (lf 125907840344261) (lf 125907840344261)) (lf 15906676901) (lf 3424565))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763625100) (lf 131955623329876) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 7969822192339821985828) (lf 1728595) (lf 1728595)) (lf 140203907735727)) (node (node (lf 95118293082253) (lf 116558702215196) (lf 95118293082253) (lf 95118293082253)) (node (lf 103916265447573) (lf 1071941933532561430) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691792317210438565960) (lf 7969885253729721565240) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 140204310323383)) (node (node (lf 117110136283283) (lf 123158187999296) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126003272882405530) (lf 7231799291609604079624) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 1040479) (lf 1157564759124213952)) (node (node (lf 125906229502117) (lf 139648580960286) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007083520135) (lf 90169483231246) (lf 127007083520135) (lf 127007083520135)) (lf 15638257831) (lf 3293509))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (node (lf 130853629149326) (lf 1130493675550572552) (lf 130853629149326) (lf 130853629149326)) (node (lf 102762974726248130400632852) (lf 9076843009546522525732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 70926084153393)) (node (node (lf 2080497675) (lf 131951999451166) (lf 2080497675) (lf 2080497675)) (node (lf 65424633159703) (lf 882796796832153638) (lf 65424633159703) (lf 65424633159703)) (node (lf 778267) (lf 134153572876356) (lf 778267) (lf 778267)) (lf 114852675792889672658419804)) (node (node (lf 84023517546408279781031942) (lf 1736788) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685058205) (lf 8560036922513145774088) (lf 12685058205) (lf 12685058205)) (lf 123709958095064) (lf 3227913)) (node (node (lf 1035927981531652230) (lf 131952938975276) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259970569) (lf 134149948997646) (lf 57729259970569) (lf 57729259970569)) (lf 131957033582792) (lf 3457359))) (node (node (node (lf 1122313) (lf 1179664) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 698136016963354636) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 8560262118987189125158) (lf 1761367) (lf 1761367)) (lf 16443662515)) (node (node (lf 1187857) (lf 100067235512366) (lf 1187857) (lf 1187857)) (node (lf 1107986675685277846) (lf 130852286480432) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2056395) (lf 127557845188696) (lf 2056395) (lf 2056395)) (lf 115457138711704186097745982)) (node (node (lf 1302683) (lf 86871887822876) (lf 1302683) (lf 1302683)) (node (lf 4362543153) (lf 108860778528776) (lf 4362543153) (lf 4362543153)) (lf 1990891) (lf 3326245)) (node (node (lf 7046733833) (lf 8855355988668131672116) (lf 7046733833) (lf 7046733833)) (node (lf 1044953874296258696) (lf 972859988790083606) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 139104396091627) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 112163608428616) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990904631520952460) (lf 8707610890496253411364) (lf 990904631520952460) (lf 990904631520952460)) (lf 1957999)) (node (node (lf 42334217707533) (lf 123154966773776) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638464533) (lf 1130504671472320532) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164759) (lf 16509747248) (lf 135804116164759) (lf 135804116164759)) (lf 69826975260759)) (node (node (lf 12013707411) (lf 105565330604086) (lf 12013707411) (lf 12013707411)) (node (lf 1007659) (lf 15973179502) (lf 1007659) (lf 1007659)) (lf 14832803997) (lf 141304359002353)) (node (node (lf 4362330141) (lf 9371729702649489375262) (lf 4362330141) (lf 4362330141)) (node (lf 125908377247941) (lf 1152998479011119116) (lf 125908377247941) (lf 125908377247941)) (lf 1892455) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060967) (lf 139652339056726) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916691) (lf 107763145932836) (lf 14295916691) (lf 14295916691)) (lf 1080995317913796782)) (node (node (lf 112710479093893) (lf 1277980) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702859460757) (lf 828752501791981604) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441764553) (lf 129754720993336) (lf 119311441764553) (lf 119311441764553)) (lf 1144050111280365750)) (node (node (lf 117110136283269) (lf 139650862661696) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389140541) (lf 738665108900970504) (lf 8389140541) (lf 8389140541)) (lf 17114603743) (lf 3187075)) (node (node (lf 125355869642884) (lf 8855247897879028072492) (lf 125355869642884) (lf 125355869642884)) (node (lf 126457260597382) (lf 7969741115451901263886) (lf 126457260597382) (lf 126457260597382)) (lf 16577781959) (lf 3260743))) (node (node (node (lf 4765048839) (lf 85771570872336) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622125) (lf 137997836484616) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510599237781) (lf 972868784883105830) (lf 121510599237781) (lf 121510599237781)) (lf 132507192107241)) (node (node (lf 96216999387275) (lf 95669054717996) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730988573316399126) (lf 16845684774) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827037) (lf 127556637229126) (lf 1827037) (lf 1827037)) (lf 114852565098911132447113276)) (node (node (lf 100615985488007) (lf 1753174) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091037) (lf 828737101985349640) (lf 16980091037) (lf 16980091037)) (lf 140752589652184) (lf 3244303)) (node (node (lf 7046750245) (lf 9372080991117006307372) (lf 7046750245) (lf 7046750245)) (node (lf 128106595147973) (lf 9445705821332718682126) (lf 128106595147973) (lf 128106595147973)) (lf 15906726091) (lf 3408215))) (node (node (node (lf 110510650499205) (lf 86871082516496) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703057) (lf 10403020812) (lf 7583703057) (lf 7583703057)) (node (lf 65426915254295) (lf 9445777892120896274470) (lf 65426915254295) (lf 65426915254295)) (lf 2007157)) (node (node (lf 1140973577) (lf 116559910174766) (lf 1140973577) (lf 1140973577)) (node (lf 35737953558581) (lf 16845832248) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 129757942218856) (lf 6510321749) (lf 6510321749)) (lf 9445881521099734106334)) (node (node (lf 1946329101) (lf 105563585773596) (lf 1946329101) (lf 1946329101)) (node (lf 141300197728441) (lf 130851011411976) (lf 141300197728441) (lf 141300197728441)) (lf 7852597349) (lf 3309863)) (node (node (lf 7046897673) (lf 131953475846196) (lf 7046897673) (lf 7046897673)) (node (lf 15772262603) (lf 7969822184643240591382) (lf 15772262603) (lf 15772262603)) (lf 130307900154029) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 9298113888429124780108) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097415308) (lf 11006246948) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7584210991)) (node (node (lf 95117487743115) (lf 86871887822876) (lf 95117487743115) (lf 95117487743115)) (node (lf 93089501971846011145191444) (lf 1130537656821645332) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571222) (lf 1071975465952673840) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13798732086116386258998)) (node (node (lf 7748434236364146507923) (lf 131953610063926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548443) (lf 16846340214) (lf 1548443) (lf 1548443)) (lf 9298167940976408625308) (lf 141304358904001)) (node (node (lf 6510092319) (lf 109961766567966) (lf 6510092319) (lf 6510092319)) (node (lf 954875284611965060) (lf 129751768203276) (lf 954875284611965060) (lf 954875284611965060)) (lf 7047274535) (lf 3522875))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122169870) (lf 138554572243056) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1089988771796639890) (lf 127554355527716) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1974385)) (node (node (lf 7527046280383705464964) (lf 95668115193886) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759956) (lf 1044925283906158628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311374647496) (lf 9076770962947600744504) (lf 119311374647496) (lf 119311374647496)) (lf 1024123)) (node (node (lf 954862087049461892) (lf 117661435084876) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094009373) (lf 8560027915313891016712) (lf 4094009373) (lf 4094009373)) (lf 17114587295) (lf 3416479)) (node (node (lf 3691372583) (lf 105564659515436) (lf 3691372583) (lf 3691372583)) (node (lf 48933166964805) (lf 1044913185855242254) (lf 48933166964805) (lf 48933166964805)) (lf 1908841) (lf 3375437))) (node (node (node (lf 13355786375) (lf 98965710602256) (lf 13355786375) (lf 13355786375)) (node (lf 3288719377) (lf 16845438984) (lf 3288719377) (lf 3288719377)) (node (lf 134705007206549) (lf 1153012772662280230) (lf 134705007206549) (lf 134705007206549)) (lf 1153054011731837160)) (node (node (lf 96217938911371) (lf 112161729380396) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107859607) (lf 1071947981182058534) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 135253218738246) (lf 1810587) (lf 1810587)) (lf 9445872513900345000124)) (node (node (lf 819742003734659206) (lf 1835104) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523358271) (lf 1071931485487235080) (lf 8523358271) (lf 8523358271)) (lf 942183) (lf 3277079)) (node (node (lf 3825524745) (lf 105564793733166) (lf 3825524745) (lf 3825524745)) (node (lf 128106595147913) (lf 9002839851673342902292) (lf 128106595147913) (lf 128106595147913)) (lf 9224444023324234301610) (lf 3178841))) (node (node (node (lf 109960357789828) (lf 7084324422609508073488) (lf 109960357789828) (lf 109960357789828)) (node (lf 3691421747) (lf 698140415144149006) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1062950674377408560) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 139104664576181)) (node (node (lf 26939175837705) (lf 138550143057966) (lf 26939175837705) (lf 26939175837705)) (node (lf 105565532897460) (lf 1098979474550980664) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820749) (lf 140753058660456) (lf 6241820749) (lf 6241820749)) (lf 1148555360443678942)) (node (node (lf 990878240020267148) (lf 117658213859356) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17181450428) (lf 8560262102494514708488) (lf 17181450428) (lf 17181450428)) (lf 7852564549) (lf 3457325)) (node (node (lf 11611234443) (lf 9372080995515052818484) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 118757322850326) (lf 59928551661581) (lf 59928551661581)) (lf 139104396091597) (lf 3539297)))) (node (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 1062952877763674276) (lf 138552156323916) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1504253957554880526) (lf 1098968476816900132) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 140203907735787)) (node (node (lf 112711552835723) (lf 100066027552796) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740181) (lf 891797948437413910) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 1153051255569743920) (lf 1777753) (lf 1777753)) (lf 140204310421719)) (node (node (lf 10182981059645083369476) (lf 109964048269376) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056371) (lf 6124958618387998687240) (lf 2056371) (lf 2056371)) (lf 8523620447) (lf 141304224555201)) (node (node (lf 6510092305) (lf 117658348077086) (lf 6510092305) (lf 6510092305)) (node (lf 5839069255) (lf 7305586271203111387150) (lf 5839069255) (lf 5839069255)) (lf 6912794663) (lf 3522881))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971407) (lf 698134917183275016) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 135250937036836) (lf 64327403610181) (lf 64327403610181)) (lf 62129856913457)) (node (node (lf 1171471) (lf 109961766567966) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 91269867372582) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 118760409858116) (lf 761931) (lf 761931)) (lf 2056435)) (node (node (lf 47832447049751) (lf 139651667968076) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559213) (lf 747672308155727880) (lf 12953559213) (lf 12953559213)) (lf 12987084341976450695256) (lf 3547567)) (node (node (lf 100067236438150) (lf 116559775957036) (lf 100067236438150) (lf 100067236438150)) (node (lf 48933166964745) (lf 9076689875064563744782) (lf 48933166964745) (lf 48933166964745)) (lf 132506789388489) (lf 3539277))) (node (node (node (lf 11208417415) (lf 116557896908816) (lf 11208417415) (lf 11208417415)) (node (lf 4362477613) (lf 1130533257969762312) (lf 4362477613) (lf 4362477613)) (node (lf 9003002018649834406036) (lf 127554489745446) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140753663525096)) (node (node (lf 783705509597364358) (lf 131952938975276) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135801968418983) (lf 1269808) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826971) (lf 9076843028238220197958) (lf 1826971) (lf 1826971)) (lf 70927023792239)) (node (node (lf 963870386419851398) (lf 139654083887216) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523341871) (lf 8560117987306438590472) (lf 8523341871) (lf 8523341871)) (lf 1925349) (lf 3490077)) (node (node (lf 3288637449) (lf 9371909855430677545006) (lf 3288637449) (lf 3288637449)) (node (lf 128107668906121) (lf 8560027923010472411158) (lf 128107668906121) (lf 128107668906121)) (lf 62129722466349) (lf 3359067))) (node (node (node (lf 9597722763) (lf 9297942718657935556624) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 10403037198) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 1044943972181000240) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139104664330421)) (node (node (lf 79724123619464) (lf 112162266251316) (lf 79724123619464) (lf 79724123619464)) (node (lf 12886417588) (lf 13288824902) (lf 12886417588) (lf 12886417588)) (node (lf 6241755165) (lf 135255903092846) (lf 6241755165) (lf 6241755165)) (lf 70927023841345)) (node (node (lf 1302559) (lf 139648446742556) (lf 1302559) (lf 1302559)) (node (lf 11953940561512800755716) (lf 9445777875628221857800) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15638241477) (lf 3506479)) (node (node (lf 1053937981860438154) (lf 131953610063926) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 130305886871749) (lf 8707836062781040951318) (lf 130305886871749) (lf 130305886871749)) (lf 130307497500845) (lf 3342691))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 59926403915789) (lf 131954281152576) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 91270471270436) (lf 130305886822541) (lf 130305886822541)) (lf 9298240007368015970476)) (node (node (lf 7453250302387237781643) (lf 105562780467216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 1130493676355878932) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 15570108464) (lf 119311441649815) (lf 119311441649815)) (lf 1103514964915290292)) (node (node (lf 1204243) (lf 1474612) (lf 1204243) (lf 1204243)) (node (lf 516139) (lf 16846225512) (lf 516139) (lf 516139)) (lf 15101304989) (lf 70926889525313)) (node (node (lf 122056462254222) (lf 8855220868584682405918) (lf 122056462254222) (lf 122056462254222)) (node (lf 112713432342661) (lf 9445480640251838119948) (lf 112713432342661) (lf 112713432342661)) (lf 16443547845) (lf 3473717))) (node (node (node (lf 4630683653) (lf 3309943) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 8560118002699601379364) (lf 5839167571) (lf 5839167571)) (lf 140203773485231)) (node (node (lf 112710479126669) (lf 117658213859356) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716973625493) (lf 747687708499165220) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549287205854937160) (lf 9076689898154307928120) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 140204310192311)) (node (node (lf 99516339626117) (lf 131954281152576) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548349) (lf 7969669054559328321544) (lf 1548349) (lf 1548349)) (lf 778271) (lf 9482770506746634698944)) (node (node (lf 125906229436549) (lf 7084333445201925619756) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044231) (lf 747675606690611214) (lf 127008023044231) (lf 127008023044231)) (lf 16577847527) (lf 3162439))) (node (node (node (lf 1543626759) (lf 3473791) (lf 1543626759) (lf 1543626759)) (node (lf 130853629116558) (lf 747682759421771784) (lf 130853629116558) (lf 130853629116558)) (node (lf 119311307530437) (lf 9445777891021384646692) (lf 119311307530437) (lf 119311307530437)) (lf 13577380161132323242088)) (node (node (lf 3154370575) (lf 1294366) (lf 3154370575) (lf 3154370575)) (node (lf 93696104730989123407855638) (lf 1130511269750145062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007691) (lf 135253084520516) (lf 1007691) (lf 1007691)) (lf 114852675792889672658419772)) (node (node (lf 100615985488019) (lf 138552693194836) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 8707610875103090622472) (lf 16980091061) (lf 16980091061)) (lf 1153045214564942040) (lf 3326217)) (node (node (lf 3288653861) (lf 9372026947921477763116) (lf 3288653861) (lf 3288653861)) (node (lf 57730333745161) (lf 135249460641806) (lf 57730333745161) (lf 57730333745161)) (lf 131957033566408) (lf 3539279))) (node (node (node (lf 4899086345) (lf 138548129792016) (lf 4899086345) (lf 4899086345)) (node (lf 62125695672337) (lf 738675560435449868) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106587207) (lf 8781623047872106397734) (lf 48934106587207) (lf 48934106587207)) (lf 16577880275)) (node (node (lf 9346855575561) (lf 105564793733166) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107986675685179542) (lf 138005084799024) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1663131) (lf 129756868477016) (lf 1663131) (lf 1663131)) (lf 115457101795695841518534718)) (node (node (lf 1269907) (lf 6641602571436743295004) (lf 1269907) (lf 1269907)) (node (lf 70922862534705) (lf 118756383326216) (lf 70922862534705) (lf 70922862534705)) (lf 133056612319460) (lf 3211559)) (node (node (lf 3825606665) (lf 9298077846437966217268) (lf 3825606665) (lf 3825606665)) (node (lf 1044953874296242312) (lf 1107967979624464406) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 132507057873101) (lf 3539291)))) (node (node (node (node (lf 1138821) (lf 3244399) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 138551887888456) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 9002758795676143108132) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 69826572574827)) (node (node (lf 42334217805837) (lf 131951059927056) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864357) (lf 882790749048438804) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 17180917808) (lf 135804116066455) (lf 135804116066455)) (lf 69826975260727)) (node (node (lf 14161191059) (lf 109963377180726) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558540946620442) (lf 16846274670) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16980353229) (lf 141304359002337)) (node (node (lf 6509813789) (lf 98966650126366) (lf 6509813789) (lf 6509813789)) (node (lf 117111747289221) (lf 101164465455116) (lf 117111747289221) (lf 117111747289221)) (lf 7449944167) (lf 3391803))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060943) (lf 131956428636256) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309215443) (lf 108862657576996) (lf 16309215443) (lf 16309215443)) (lf 1144046262788374702)) (node (node (lf 112711552835717) (lf 138548935098396) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322458773) (lf 1130504672546062372) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509769) (lf 130854232637496) (lf 123709622509769) (lf 123709622509769)) (lf 1144050111280234678)) (node (node (lf 810733704834072708) (lf 116561655005256) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094074925) (lf 6789140484234552836104) (lf 4094074925) (lf 4094074925)) (lf 15101321375) (lf 3195139)) (node (node (lf 125356406513796) (lf 98967589650476) (lf 125356406513796) (lf 125356406513796)) (node (lf 1035945575462789254) (lf 8560036925811680657422) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16577781927) (lf 3293511))) (node (node (node (lf 9597689991) (lf 86871082516496) (lf 9597689991) (lf 9597689991)) (node (lf 26941189365777) (lf 828747552714588168) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704738771141) (lf 1044926379994775590) (lf 134704738771141) (lf 134704738771141)) (lf 141303419363565)) (node (node (lf 87420906365063) (lf 98967589650476) (lf 87420906365063) (lf 87420906365063)) (node (lf 101717107957927) (lf 972868789379727398) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810643) (lf 129755660517446) (lf 1810643) (lf 1810643)) (lf 141304224719085)) (node (node (lf 118208171532423) (lf 138552827412566) (lf 118208171532423) (lf 118208171532423)) (node (lf 9298023808193998979228) (lf 9127198728) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 843877) (lf 3195157)) (node (node (lf 3825606695) (lf 7896026214343152943150) (lf 3825606695) (lf 3825606695)) (node (lf 110514274869385) (lf 90169885884436) (lf 110514274869385) (lf 110514274869385)) (lf 15906726059) (lf 3424599))) (node (node (node (lf 79174032212100) (lf 9297870661063897497616) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446929) (lf 16845471756) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426781003847) (lf 12348489776) (lf 65426781003847) (lf 65426781003847)) (lf 68727329169461)) (node (node (lf 26939175854089) (lf 117659421818926) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362543159) (lf 1044936279022436408) (lf 4362543159) (lf 4362543159)) (node (lf 6510321741) (lf 130857453863016) (lf 6510321741) (lf 6510321741)) (lf 1153061709118619886)) (node (node (lf 85837127663780156267462668) (lf 109961632350236) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953551032) (lf 134149546344456) (lf 12953551032) (lf 12953551032)) (lf 7047258181) (lf 3326247)) (node (node (lf 1400875) (lf 9298239976024551850036) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 9076626829067826954262) (lf 13758980235) (lf 13758980235)) (lf 139104396091621) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 130304812884133) (lf 117661435084876) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449698375) (lf 972867685371478052) (lf 7449698375) (lf 7449698375)) (lf 8523735147)) (node (node (lf 112709673787531) (lf 94568469331996) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337364) (lf 1153002877058244628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 1108004263508508720) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13798700558169410289718)) (node (node (lf 1220629) (lf 1490998) (lf 1220629) (lf 1220629)) (node (lf 2056381) (lf 17181139072) (lf 2056381) (lf 2056381)) (lf 1826911) (lf 141304358772929)) (node (node (lf 4362313745) (lf 112160789856286) (lf 4362313745) (lf 4362313745)) (node (lf 1026932878649892996) (lf 135249326424076) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7986864231) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943849737030778894) (lf 139654083887216) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1744981) (lf 129753378816036) (lf 1744981) (lf 1744981)) (lf 62129856946281)) (node (node (lf 7527046286980976582794) (lf 98966650126366) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9002839869819446395028) (lf 1130531060825522212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866687688) (lf 9445777902016500924472) (lf 123159866687688) (lf 123159866687688)) (lf 1040507)) (node (node (lf 7822230220957683957892) (lf 131955086458956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107757) (lf 8707601867903835865096) (lf 8389107757) (lf 8389107757)) (lf 1843297) (lf 3449251)) (node (node (lf 10847144912193109417990) (lf 109962706092076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259987013) (lf 101164599672846) (lf 57729259987013) (lf 57729259987013)) (lf 7584161865) (lf 3391821))) (node (node (node (lf 10134610055) (lf 100065222246416) (lf 10134610055) (lf 10134610055)) (node (lf 7583703087) (lf 1130522262853320712) (lf 7583703087) (lf 7583703087)) (node (lf 134704470204565) (lf 101166210285606) (lf 134704470204565) (lf 134704470204565)) (lf 132507124990184)) (node (node (lf 96217938911367) (lf 116559775957036) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669479) (lf 101165472088112) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 140750776959046) (lf 1827027) (lf 1827027)) (lf 9445872513899808129212)) (node (node (lf 963857191810515078) (lf 138553498501216) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309039) (lf 1098953083654111240) (lf 4228309039) (lf 4228309039)) (lf 942187) (lf 3326231)) (node (node (lf 7046897703) (lf 7822320302841473335342) (lf 7046897703) (lf 7046897703)) (node (lf 128107668906181) (lf 129752305074196) (lf 128107668906181) (lf 128107668906181)) (lf 1941613) (lf 3211609))) (node (node (node (lf 109960827576454) (lf 94567664025616) (lf 109960827576454) (lf 109960827576454)) (node (lf 12282405043) (lf 747682759824424974) (lf 12282405043) (lf 12282405043)) (node (lf 103366625961301253300994070) (lf 13153894448) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 134706483601589)) (node (node (lf 3288473613) (lf 139649654702126) (lf 3288473613) (lf 3288473613)) (node (lf 105565532897460) (lf 1130537659237564472) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369941) (lf 130857722298476) (lf 8389369941) (lf 8389369941)) (lf 2105473)) (node (node (lf 990895282651873428) (lf 123155772080156) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17181450424) (lf 9076770936559321677832) (lf 17181450424) (lf 17181450424)) (lf 6778560549) (lf 3359023)) (node (node (lf 15772000427) (lf 7896071254737473241142) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601153092) (lf 129752439291926) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 139104396091565) (lf 3162467)))) (node (node (node (node (lf 1409359877) (lf 3195253) (lf 1409359877) (lf 1409359877)) (node (lf 1062944631225090188) (lf 139651667968076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1504262753647902734) (lf 1153011673150652452) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 132507192090799)) (node (node (lf 86321394720901) (lf 105563585773596) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702591025331) (lf 10403102742) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287348821) (lf 1153052355081388080) (lf 53332287348821) (lf 53332287348821)) (lf 140204310421687)) (node (node (lf 10182981059645553156100) (lf 112163071557696) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1400987) (lf 639585917098639368) (lf 1400987) (lf 1400987)) (lf 6510338079) (lf 141303419248833)) (node (node (lf 3557138469) (lf 123155906297886) (lf 3557138469) (lf 3557138469)) (node (lf 12027736550504451858438) (lf 7969669057857863204878) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16040927463) (lf 3547567))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 1130481580922486792) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 140748495257636) (lf 48933972254741) (lf 48933972254741)) (lf 70926084186217)) (node (node (lf 25840603766799) (lf 112160789856286) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772698647) (lf 137999849750566) (lf 31339772698647) (lf 31339772698647)) (node (lf 761883) (lf 127556503011396) (lf 761883) (lf 761883)) (lf 2056427)) (node (node (lf 10256777031044682629126) (lf 117661971955796) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559197) (lf 6789149491433807593480) (lf 12953559197) (lf 12953559197)) (lf 141302345490649) (lf 3383707)) (node (node (lf 126456052433063) (lf 8855401020266358947884) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729259986953) (lf 127552879132686) (lf 57729259986953) (lf 57729259986953)) (lf 1080992019110461640) (lf 3359055))) (node (node (node (lf 13355901063) (lf 117657408552976) (lf 13355901063) (lf 13355901063)) (node (lf 3288702993) (lf 1130534357481406472) (lf 3288702993) (lf 3288702993)) (node (lf 9002984002601856041108) (lf 129753513033766) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1990771)) (node (node (lf 783713206245908618) (lf 1409068) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135801968320663) (lf 2056240) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 9445777909713082318918) (lf 1728715) (lf 1728715)) (lf 115457138711704186634747998)) (node (node (lf 237595) (lf 2064508) (lf 237595) (lf 237595)) (node (lf 8523341855) (lf 9445561702846107680776) (lf 8523341855) (lf 8523341855)) (lf 1990885) (lf 3522845)) (node (node (lf 7046832165) (lf 123156980039726) (lf 7046832165) (lf 7046832165)) (node (lf 1044953874296258756) (lf 8560036930209727168534) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 68726792233005) (lf 3391835))) (node (node (node (lf 11476770955) (lf 9371729694952907980816) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 16845488142) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 1062958370958917680) (lf 119311441748167) (lf 119311441748167)) (lf 134705544077493)) (node (node (lf 79724123619464) (lf 116560312827956) (lf 79724123619464) (lf 79724123619464)) (node (lf 516157) (lf 16845946950) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 9076843038133824847960) (lf 8389369885) (lf 8389369885)) (lf 70927023743073)) (node (node (lf 2080563215) (lf 7527046288075924013086) (lf 2080563215) (lf 2080563215)) (node (lf 11953940565910847266820) (lf 78074720927756) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15638241445) (lf 3522863)) (node (node (lf 59926672416811) (lf 116561118134336) (lf 59926672416811) (lf 59926672416811)) (node (lf 112713566560397) (lf 9076770944255903072278) (lf 112713566560397) (lf 112713566560397)) (lf 139104127393965) (lf 3178857))))) (node (node (node (node (node (lf 155659) (lf 3244397) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651620) (lf 138551351017536) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629901) (lf 7969741127546529169444) (lf 130306960629901) (lf 130306960629901)) (lf 9298226494919463764140)) (node (node (lf 1155085) (lf 116557896908816) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 747682760227078164) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415255) (lf 15838576688) (lf 135804250415255) (lf 135804250415255)) (lf 1135041811574325428)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (node (lf 516123) (lf 15838961772) (lf 516123) (lf 516123)) (lf 14832804045) (lf 70926889394241)) (node (node (lf 999886538786652302) (lf 95668115193886) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377215173) (lf 828739301008605196) (lf 125908377215173) (lf 125908377215173)) (lf 16443547813) (lf 3408183))) (node (node (node (lf 4630814725) (lf 3342711) (lf 4630814725) (lf 4630814725)) (node (lf 34637904994343) (lf 131955757547606) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430150867) (lf 8707691955289546227748) (lf 14430150867) (lf 14430150867)) (lf 140203773452463)) (node (node (lf 112711552868493) (lf 123155772080156) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025317) (lf 90170355744804) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549291054346977352) (lf 118759604551736) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 135805189939383)) (node (node (lf 117108525670533) (lf 1572928) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575925) (lf 8559964864919107715080) (lf 4362575925) (lf 4362575925)) (lf 8523603999) (lf 1157564758318907584)) (node (node (lf 98967590576260) (lf 7084360466799689891884) (lf 98967590576260) (lf 98967590576260)) (node (lf 126458200129735) (lf 7305658328797149446158) (lf 126458200129735) (lf 126458200129735)) (lf 16040911047) (lf 3211591))) (node (node (node (lf 4764852231) (lf 3506559) (lf 4764852231) (lf 4764852231)) (node (lf 1071952929991475342) (lf 1130494775062216712) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307530389) (lf 828753594659766310) (lf 119311307530389) (lf 119311307530389)) (lf 111225898279995991999184944)) (node (node (lf 81604190059559036492267526) (lf 138549069316126) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93696104703966975552176150) (lf 891803996086911014) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 614427) (lf 140750642741316) (lf 614427) (lf 614427)) (lf 114852675792889672658288700)) (node (node (lf 118208171532435) (lf 139652204838996) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992669) (lf 9002758780282980319240) (lf 12684992669) (lf 12684992669)) (lf 140752589668572) (lf 3195149)) (node (node (lf 3825524773) (lf 138550008840236) (lf 3825524773) (lf 3825524773)) (node (lf 12101532526851584983048) (lf 8781623034677966864398) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 7449976939) (lf 3424597))) (node (node (node (lf 9740205138888510980100) (lf 139647641436176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362477585) (lf 85221546786828) (lf 4362477585) (lf 4362477585)) (node (lf 65426915254343) (lf 8707908129171172032550) (lf 65426915254343) (lf 65426915254343)) (lf 16577880243)) (node (node (lf 1140973581) (lf 109962840309806) (lf 1140973581) (lf 1140973581)) (node (lf 1107986125593821334) (lf 891813891691561016) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956932425629850) (lf 135254426697816) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358953199)) (node (node (lf 1269899) (lf 95667980976156) (lf 1269899) (lf 1269899)) (node (lf 8657575985) (lf 127552476479496) (lf 8657575985) (lf 8657575985)) (lf 1876069) (lf 3227943)) (node (node (lf 7046897713) (lf 117659824472116) (lf 7046897713) (lf 7046897713)) (node (lf 1663051) (lf 7305739397988488773654) (lf 1663051) (lf 1663051)) (lf 132507057873069) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 130303739125925) (lf 139651399532616) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464460) (lf 9445480653445977653284) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8523751535)) (node (node (lf 81000833945388945089052676) (lf 138548129792016) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325255864341) (lf 16845537300) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571270) (lf 1044953867785797680) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69826975031351)) (node (node (lf 12013723795) (lf 112162400469046) (lf 12013723795) (lf 12013723795)) (node (lf 1548467) (lf 16846323828) (lf 1548467) (lf 1548467)) (lf 14832738461) (lf 141304359002305)) (node (node (lf 4362330129) (lf 9297969747952281223198) (lf 4362330129) (lf 4362330129)) (node (lf 125907840311429) (lf 8707691942095406694412) (lf 125907840311429) (lf 125907840311429)) (lf 7986815079) (lf 3473723))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 138553498501216) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 9445624768634053771300) (lf 14430134419) (lf 14430134419)) (lf 1144046262788341934)) (node (node (lf 112711552966797) (lf 139648446742556) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936804533563976614036) (lf 11007123492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622493385) (lf 135252279214136) (lf 123709622493385) (lf 123709622493385)) (lf 1112522164304265398)) (node (node (lf 954848892909928580) (lf 1638472) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094074909) (lf 90169080578056) (lf 4094074909) (lf 4094074909)) (lf 17114587351) (lf 3318163)) (node (node (lf 1026919682631049348) (lf 9297969755648862617644) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126458200121478) (lf 9529851918) (lf 126458200121478) (lf 126458200121478)) (lf 15503777959) (lf 3342663))) (node (node (node (lf 10134560903) (lf 94567664025616) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688749) (lf 1130504670667014152) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307415701) (lf 1071947978161651750) (lf 119311307415701) (lf 119311307415701)) (lf 141303419363561)) (node (node (lf 96216999387271) (lf 100067101294636) (lf 96216999387271) (lf 96216999387271)) (node (lf 101717107957911) (lf 1044926383417786406) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810635) (lf 130855172161606) (lf 1810635) (lf 1810635)) (lf 9445872513900345131228)) (node (node (lf 118209782210711) (lf 139652339056726) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 972852292208689160) (lf 4362592311) (lf 4362592311)) (lf 876645) (lf 3277077)) (node (node (lf 3288653833) (lf 9371765740242601426990) (lf 3288653833) (lf 3288653833)) (node (lf 128107668906183) (lf 828743699055116308) (lf 128107668906183) (lf 128107668906183)) (lf 16040943819) (lf 3473751))) (node (node (node (lf 900799099506311300) (lf 9371657637358869921808) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91882494649641645491191824) (lf 1062934733606715404) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 65426781003799) (lf 972878680487821360) (lf 65426781003799) (lf 65426781003799)) (lf 13724904574675183108148)) (node (node (lf 3288473615) (lf 131953073193006) (lf 3288473615) (lf 3288473615)) (node (lf 4362543157) (lf 1130531062167699512) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 134155988795496) (lf 8389402717) (lf 8389402717)) (lf 1153061709118619870)) (node (node (lf 103914386137229) (lf 112160655638556) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441906360) (lf 135249057988616) (lf 140750441906360) (lf 140750441906360)) (lf 7315693637) (lf 3375405)) (node (node (lf 3154485291) (lf 138550545711156) (lf 3154485291) (lf 3154485291)) (node (lf 128656552321162) (lf 108861718052886) (lf 128656552321162) (lf 128656552321162)) (lf 132507057823949) (lf 3490145)))) (node (node (node (node (lf 80273610948740) (lf 3408241) (lf 80273610948740) (lf 80273610948740)) (node (lf 130303739076749) (lf 131955086458956) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449665551) (lf 1044925280483147812) (lf 7449665551) (lf 7449665551)) (lf 8523735087)) (node (node (lf 95118293049483) (lf 95667980976156) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593222676) (lf 747682760361295894) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061472918) (lf 1153049056546455600) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 13798732086115580952630)) (node (node (lf 46732801187861) (lf 138550679928886) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466539) (lf 17181925504) (lf 1466539) (lf 1466539)) (lf 6510338135) (lf 141304224686305)) (node (node (lf 6509797393) (lf 9298077834343338311710) (lf 6509797393) (lf 6509797393)) (node (lf 1026937276696404100) (lf 140746884644876) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7449927751) (lf 3375425))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 96218744414351) (lf 9372081028500401651824) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369477) (lf 130852890460196) (lf 48933972369477) (lf 48933972369477)) (lf 62129856946225)) (node (node (lf 7527046286980775231620) (lf 100066161770526) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857884217955877012) (lf 1062939682415673380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866671304) (lf 9445840952411284226104) (lf 123159866671304) (lf 123159866671304)) (lf 2072827)) (node (node (lf 954862087519248516) (lf 1671244) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8389107741) (lf 9002749773083725561864) (lf 8389107741) (lf 8389107741)) (lf 6510321753) (lf 3482023)) (node (node (lf 100617059360903) (lf 112161729380396) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 108861181181966) (lf 40136939708425) (lf 40136939708425)) (lf 13282160193960349040712) (lf 3457357))) (node (node (node (lf 11208351879) (lf 105562780467216) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446959) (lf 1044920334828765192) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002018649834406084) (lf 8560118003799113007142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140753663541484)) (node (node (lf 6420178585566483398790) (lf 117659287601196) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802102669463) (lf 138001057775664) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 8560262136579375169606) (lf 1827019) (lf 1827019)) (lf 9335178535360133824700)) (node (node (lf 963870386419851410) (lf 1966192) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341879) (lf 1152996279987863560) (lf 8523341879) (lf 8523341879)) (lf 1594336947366314084) (lf 3391773)) (node (node (lf 7046750217) (lf 9371900848231422787630) (lf 7046750217) (lf 7046750217)) (node (lf 119310502109321) (lf 6789140491931134230550) (lf 119310502109321) (lf 119310502109321)) (lf 68727060930637) (lf 3293529))) (node (node (node (lf 109960827576452) (lf 7084333429808762830864) (lf 109960827576452) (lf 109960827576452)) (node (lf 12148170899) (lf 85221681004558) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 13288128560) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664461525)) (node (node (lf 3288473609) (lf 100067638165556) (lf 3288473609) (lf 3288473609)) (node (lf 12416630964) (lf 13154607172) (lf 12416630964) (lf 12416630964)) (node (lf 6241820701) (lf 135255768875116) (lf 6241820701) (lf 6241820701)) (lf 70927023841393)) (node (node (lf 990895282651873420) (lf 131951865233436) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 8707908112678497615880) (lf 1613893) (lf 1613893)) (lf 15906709733) (lf 3408175)) (node (node (lf 11745452171) (lf 105565330604086) (lf 11745452171) (lf 11745452171)) (node (lf 12249052438445024641036) (lf 135249997512726) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 132507057627309) (lf 3195235)))) (node (node (node (node (lf 2483101701) (lf 3309941) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674252) (lf 9372081008709192351820) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1504262754990112782) (lf 7305739405685070168100) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 140203907735783)) (node (node (lf 95117487743109) (lf 109961632350236) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702322573461) (lf 16845553686) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348809) (lf 107764488110136) (lf 53332287348809) (lf 53332287348809)) (lf 135805995245751)) (node (node (lf 99516339626131) (lf 116561118134336) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056363) (lf 78074452492296) (lf 2056363) (lf 2056363)) (lf 778327) (lf 1157564759124345056)) (node (node (lf 10773348927599370608644) (lf 131951999451166) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 127008023060679) (lf 9076473702282449567758) (lf 127008023060679) (lf 127008023060679)) (lf 16577798375) (lf 3178821))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (node (lf 96218677297294) (lf 1130485978969063432) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327403610133) (lf 8560262117887677497380) (lf 64327403610133) (lf 64327403610133)) (lf 62129722695729)) (node (node (lf 2080514063) (lf 116558836432926) (lf 2080514063) (lf 2080514063)) (node (lf 30239992635415) (lf 828753601303609382) (lf 30239992635415) (lf 30239992635415)) (node (lf 778323) (lf 129755526299716) (lf 778323) (lf 778323)) (lf 2072701)) (node (node (lf 10256777044238822162438) (lf 123159530176596) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980123837) (lf 91268592222216) (lf 16980123837) (lf 16980123837)) (lf 141302345474265) (lf 3178761)) (node (node (lf 126455515504774) (lf 117659287601196) (lf 126455515504774) (lf 126455515504774)) (node (lf 57730333745221) (lf 129751902421006) (lf 57730333745221) (lf 57730333745221)) (lf 131957033582820) (lf 3408207))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (node (lf 7583703085) (lf 1130537656016338952) (lf 7583703085) (lf 7583703085)) (node (lf 9003002017000365523092) (lf 130853024677926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986913395)) (node (node (lf 783713206245908614) (lf 138550008840236) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 828762948696850582) (lf 127553751547952) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 2056403) (lf 9445795924111591833670) (lf 2056403) (lf 2056403)) (lf 115457138711704186634747966)) (node (node (lf 253979) (lf 2080894) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 107761266884616) (lf 1581121) (lf 1581121)) (lf 1925351) (lf 3359007)) (node (node (lf 3825508361) (lf 131953073193006) (lf 3825508361) (lf 3825508361)) (node (lf 972888033719779464) (lf 891795194289455126) (lf 972888033719779464) (lf 972888033719779464)) (lf 110016382146554406048989228) (lf 3440987))) (node (node (node (lf 13624254603) (lf 98965710602256) (lf 13624254603) (lf 13624254603)) (node (lf 16308920467) (lf 1044920335231418382) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748119) (lf 1107994367903711280) (lf 119311441748119) (lf 119311441748119)) (lf 1135041812513980628)) (node (node (lf 9731948684) (lf 117659824472116) (lf 9731948684) (lf 9731948684)) (node (lf 499763) (lf 14496784472) (lf 499763) (lf 499763)) (node (lf 15101305045) (lf 9445777919608686968920) (lf 15101305045) (lf 15101305045)) (lf 70927023743041)) (node (node (lf 86441664369572064459407374) (lf 94568603549726) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11953940565911115702276) (lf 666609713886167052) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16443613413) (lf 3309873)) (node (node (lf 26941055082509) (lf 117660629778496) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 9076843001849941131286) (lf 130305886871693) (lf 130305886871693)) (lf 9298240007368016167116) (lf 3211625))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3309933) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 90673421238059478307651596) (lf 139650862661696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464516) (lf 8560036937906308562980) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 9298240007367613317292)) (node (node (lf 42333143965709) (lf 117657408552976) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412501) (lf 828747553519894548) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 15972810800) (lf 118211661586583) (lf 118211661586583)) (lf 2023543)) (node (node (lf 10134659219) (lf 139650057355316) (lf 10134659219) (lf 10134659219)) (node (lf 417835) (lf 16846258284) (lf 417835) (lf 417835)) (lf 16980353237) (lf 70926084087873)) (node (node (lf 2080612369) (lf 9297942726354516951070) (lf 2080612369) (lf 2080612369)) (node (lf 117111478853765) (lf 9395634188) (lf 117111478853765) (lf 117111478853765)) (lf 15369543845) (lf 3424567))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 26941189316623) (lf 138552827412566) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309199059) (lf 9445561718239270469668) (lf 16309199059) (lf 16309199059)) (lf 1144046262788374758)) (node (node (lf 95118293049477) (lf 131951865233436) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025301) (lf 137999715532836) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509781) (lf 127555697705016) (lf 123709622509781) (lf 123709622509781)) (lf 1144050111280365782)) (node (node (lf 117110136348821) (lf 138551351017536) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575917) (lf 6125057697579801018376) (lf 4362575917) (lf 4362575917)) (lf 15101321431) (lf 1157563658807279808)) (node (node (lf 125356406571173) (lf 7527082324569524437036) (lf 125356406571173) (lf 125356406571173)) (node (lf 117661167575174) (lf 91268994875406) (lf 117661167575174) (lf 117661167575174)) (lf 16040911015) (lf 3227975))) (node (node (node (lf 4764917767) (lf 3539327) (lf 4764917767) (lf 4764917767)) (node (lf 3288719405) (lf 85221278351368) (lf 3288719405) (lf 3288719405)) (node (lf 117112149942421) (lf 11140464678) (lf 117112149942421) (lf 117112149942421)) (lf 13577380161132323242032)) (node (node (lf 87420906365067) (lf 139648580960286) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407757334) (lf 11141341222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608356753915930) (lf 118760544075846) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 114852675792889672121417788)) (node (node (lf 118209782145171) (lf 131955757547606) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091053) (lf 9445480638052814864392) (lf 16980091053) (lf 16980091053)) (lf 140752589668568) (lf 3211535)) (node (node (lf 2617548809) (lf 139649520484396) (lf 2617548809) (lf 2617548809)) (node (lf 119310502125765) (lf 9076770939857856561166) (lf 119310502125765) (lf 119310502125765)) (lf 16040960235) (lf 3359063))) (node (node (node (lf 110510650499207) (lf 85771570872336) (lf 110510650499207) (lf 110510650499207)) (node (lf 7583834161) (lf 882790748511567884) (lf 7583834161) (lf 7583834161)) (node (lf 48934106488855) (lf 9076843010646034153510) (lf 48934106488855) (lf 48934106488855)) (lf 9224480056519836713138)) (node (node (lf 26939175854093) (lf 112161863598126) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515577) (lf 12349300792) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 140751984918616) (lf 1810525) (lf 1810525)) (lf 140204310388959)) (node (node (lf 1286173) (lf 98966515908636) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241712) (lf 129751499767816) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7315726437) (lf 3260711)) (node (node (lf 7046832137) (lf 123157382692916) (lf 7046832137) (lf 7046832137)) (node (lf 630859) (lf 101165136543766) (lf 630859) (lf 630859)) (lf 139104127639757) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3309935) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 116561923440716) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 828752495148138532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826572574767)) (node (node (lf 86321394720907) (lf 139647641436176) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987297813) (lf 1098963531162615828) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191327264458147414166) (lf 1062968266563715120) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13798732086116386390102)) (node (node (lf 14161207443) (lf 117659958689846) (lf 14161207443) (lf 14161207443)) (node (lf 1548459) (lf 16510050422) (lf 1548459) (lf 1548459)) (lf 16980353181) (lf 141304358904033)) (node (node (lf 6509813777) (lf 105563719991326) (lf 6509813777) (lf 6509813777)) (node (lf 1026937276964864197) (lf 108861046964236) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7047274567) (lf 3506491))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122169894) (lf 139653010145376) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309182611) (lf 118758262374436) (lf 16309182611) (lf 16309182611)) (lf 1144045712696983726)) (node (node (lf 6346382602072256233604) (lf 94568603549726) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002857885867424759972) (lf 16845668388) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866687700) (lf 140749837434936) (lf 123159866687700) (lf 123159866687700)) (lf 1144050110474928310)) (node (node (lf 954862087519248530) (lf 116561923440716) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8389107765) (lf 7969732104954111623176) (lf 8389107765) (lf 8389107765)) (lf 14967038111) (lf 3350935)) (node (node (lf 1368103) (lf 9371756731943835041836) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 972855590743572494) (lf 1646665) (lf 1646665)) (lf 9076870068535266164902) (lf 3375433))) (node (node (node (lf 11208302727) (lf 95667175669776) (lf 11208302727) (lf 11208302727)) (node (lf 4362477615) (lf 10402988040) (lf 4362477615) (lf 4362477615)) (node (lf 134704738771093) (lf 1098969576328527910) (lf 134704738771093) (lf 134704738771093)) (lf 141303419347177)) (node (node (lf 96217938927759) (lf 105564659515436) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802102669491) (lf 1130531060959739942) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056413) (lf 134153707094086) (lf 2056413) (lf 2056413)) (lf 9445872513900345131196)) (node (node (lf 118209782145159) (lf 131956428636256) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592303) (lf 1044909887320358920) (lf 4362592303) (lf 4362592303)) (lf 942181) (lf 3162391)) (node (node (lf 7046832167) (lf 8855301942174068244526) (lf 7046832167) (lf 7046832167)) (node (lf 119310502125705) (lf 101165002326036) (lf 119310502125705) (lf 119310502125705)) (lf 16040943787) (lf 3490135))) (node (node (node (lf 900799099506311300) (lf 6420241635954756255760) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 1152998479011733516) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 1044936275599491120) (lf 65426780905495) (lf 65426780905495)) (lf 139104664576213)) (node (node (lf 1140957193) (lf 1425454) (lf 1140957193) (lf 1140957193)) (node (lf 106115288719541) (lf 1071957876786708536) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321693) (lf 135255500439656) (lf 6510321693) (lf 6510321693)) (lf 1153061709118554334)) (node (node (lf 846763051944411276) (lf 116558702215196) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441906360) (lf 140746616209416) (lf 140750441906360) (lf 140750441906360)) (lf 7315693605) (lf 3391789)) (node (node (lf 11745468587) (lf 139650057355316) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 8560181045397803286550) (lf 1679437) (lf 1679437)) (lf 132507057823917) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 846771849111306380) (lf 9372026965513663807564) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1504262754990112838) (lf 1062939679261065252) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 110621361578709332567834670)) (node (node (lf 112710479093899) (lf 98966515908636) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973740197) (lf 85222217875478) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 1071986461069115440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 113039213249465437307715638)) (node (node (lf 10182981046450943836164) (lf 139650191573046) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466523) (lf 76974940848136) (lf 1466523) (lf 1466523)) (lf 794719) (lf 141304224686273)) (node (node (lf 6510092317) (lf 116558836432926) (lf 6510092317) (lf 6510092317)) (node (lf 1026937276964839556) (lf 9445705820233207054348) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7986798663) (lf 3408193))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971431) (lf 139654889193596) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 134151425392676) (lf 64327135158341) (lf 64327135158341)) (lf 70926084202601)) (node (node (lf 7527046286980976582788) (lf 105563719991326) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 9002857885867424645268) (lf 1130537657895387172) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 108864805060676) (lf 778333) (lf 778333)) (lf 2089211)) (node (node (lf 1237015) (lf 138552156323916) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 9445471630853560107016) (lf 12953559221) (lf 12953559221)) (lf 8657838169) (lf 3514795)) (node (node (lf 127005875364007) (lf 9371864818334892130348) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 7969885230639977381902) (lf 57730333745223) (lf 57730333745223)) (lf 132506789404873) (lf 3490125))) (node (node (node (lf 13355835527) (lf 112159850332176) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688721) (lf 1130531058946473992) (lf 62125695688721) (lf 62125695688721)) (node (lf 8117540287063797563540) (lf 9445561719338782097446) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140753663541480)) (node (node (lf 711647915559436422) (lf 123156845821996) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 100617327796375) (lf 108862053597232) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056415) (lf 9445705852119044259910) (lf 2056415) (lf 2056415)) (lf 2089087)) (node (node (lf 963870385950048390) (lf 138554572243056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228243487) (lf 101164197019656) (lf 4228243487) (lf 4228243487)) (lf 1892581) (lf 3473693)) (node (node (lf 3825606693) (lf 117659421818926) (lf 3825606693) (lf 3825606693)) (node (lf 128106595131529) (lf 90170020102166) (lf 128106595131529) (lf 128106595131529)) (lf 68727060930605) (lf 3342681))) (node (node (node (lf 1006739467) (lf 95667175669776) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 828747553117241358) (lf 16308936883) (lf 16308936883)) (node (lf 103367511405016791359471638) (lf 972886377069330480) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 139104664461493)) (node (node (lf 79724190736521) (lf 105565196386356) (lf 79724190736521) (lf 79724190736521)) (node (lf 12886417590) (lf 16845930564) (lf 12886417590) (lf 12886417590)) (node (lf 8389369933) (lf 134156391448686) (lf 8389369933) (lf 8389369933)) (lf 70927023841377)) (node (node (lf 8117414155484147122316) (lf 138548935098396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 9076842994153359736840) (lf 46734412161093) (lf 46734412161093)) (lf 16443580645) (lf 3457327)) (node (node (lf 15772016811) (lf 117659958689846) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601153036) (lf 8560262110191096102934) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 139104127590605) (lf 3228003)))) (node (node (node (node (lf 4630585349) (lf 3162487) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 123159530176596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1504262754990080014) (lf 101166076067876) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 132507192058031)) (node (node (lf 112709673787525) (lf 112160655638556) (lf 112709673787525) (lf 112709673787525)) (node (lf 103916265447589) (lf 1044920335768289302) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287332425) (lf 108863999754296) (lf 53332287332425) (lf 53332287332425)) (lf 140204310323415)) (node (node (lf 117108525670547) (lf 117660629778496) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056347) (lf 8559928836122088685576) (lf 2056347) (lf 2056347)) (lf 8523604055) (lf 1157564759124345024)) (node (node (lf 99517413499013) (lf 138549069316126) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 738668407435853838) (lf 118210990497927) (lf 118210990497927)) (lf 15638257863) (lf 3195205))) (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (node (lf 130853629149350) (lf 738675560167014408) (lf 130853629149350) (lf 130853629149350)) (node (lf 64327135043605) (lf 8707908128071660404772) (lf 64327135043605) (lf 64327135043605)) (lf 70926084186161)) (node (node (lf 3154255887) (lf 117658348077086) (lf 3154255887) (lf 3154255887)) (node (lf 65424633258023) (lf 1130504672680280102) (lf 65424633258023) (lf 65424633258023)) (node (lf 778315) (lf 130855037943876) (lf 778315) (lf 778315)) (lf 70926889558125)) (node (node (lf 10256777044239291965446) (lf 131955623329876) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685058221) (lf 7969741112153366380552) (lf 12685058221) (lf 12685058221)) (lf 1153045214564942040) (lf 3211529)) (node (node (lf 126456052375686) (lf 123156845821996) (lf 126456052375686) (lf 126456052375686)) (node (lf 48933166948361) (lf 130851414065166) (lf 48933166948361) (lf 48933166948361)) (lf 128108541542600) (lf 3440975))) (node (node (node (lf 7305658333200028598407) (lf 131951059927056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416605713) (lf 1130538755527983112) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834291348) (lf 140748629475366) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577896691)) (node (node (lf 783713206178758790) (lf 139649520484396) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1107986675685277862) (lf 138004279394352) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1728667) (lf 9445804931310846591046) (lf 1728667) (lf 1728667)) (lf 115457138711704186634616894)) (node (node (lf 1286299) (lf 139654889193596) (lf 1286299) (lf 1286299)) (node (lf 8657575999) (lf 9076680864566774104072) (lf 8657575999) (lf 8657575999)) (lf 1990887) (lf 3490079)) (node (node (lf 7046897701) (lf 105565196386356) (lf 7046897701) (lf 7046897701)) (node (lf 1044945627757707400) (lf 10066722838) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 110016824881924623227781164) (lf 3473755))) (node (node (node (lf 11476787339) (lf 100065222246416) (lf 11476787339) (lf 11476787339)) (node (lf 1089971177462849682) (lf 1071941932995690510) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 122610110881943) (lf 1153030364848504880) (lf 122610110881943) (lf 122610110881943)) (lf 1135041812513980596)) (node (node (lf 9731948680) (lf 123157382692916) (lf 9731948680) (lf 9731948680)) (node (lf 499755) (lf 16846094424) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 9445831962804215513176) (lf 15101305037) (lf 15101305037)) (lf 70927023611969)) (node (node (lf 87421510402190) (lf 9297933719155262193694) (lf 87421510402190) (lf 87421510402190)) (node (lf 117111747322053) (lf 6789140486433576091660) (lf 117111747322053) (lf 117111747322053)) (lf 15906676933) (lf 3391797)) (node (node (lf 59926672416805) (lf 9371909865326282195008) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629957) (lf 747687701318516772) (lf 130306960629957) (lf 130306960629957)) (lf 9298240007368016167084) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p26020 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x376a72bc39b0276395c3d44e678b2e11bc1cd4e65809a01c2731c5a900a20eaa730c02701ee388272fc5770b7d3976006800902a1396e00481529cb304f43b38e57901a1d4272ac3d900e50ade02b83a885670adc18682b29ca713f4728c5270a81356602e8d589c9f12041d24159899e1324376415582b200440aa4e4d85da240a725c03103493926083812a8d0b13f425685408d031a142ad86808c0f004c04b87f28c07181c2ac86029c8f140438a85449c8b1ac427b80891b6a176c1038e43906a1dc640c87709c8305c408387f29c7f1504294871f0a8d38f60f682309c77161c0d644b78c1a098c25b482f846220bc41887749c7301e40574e378c5e194a71ac3110a56060a719c8c3031a2492718c10702a538be2bf84030c0d38b63d988310f7938ae0c788b09c5302fc3088bbe9a3f08c43598d1e9c4f15fc6a34e25820e04c2700ce0116f603cc5d64e2380f20362710c0790161387e35b86b50e411abe32f86828d571aac2af86ae9c3b321464386331905374e1858dd31059349e0b08d2709c9254e08f89529c37060c2978156929f253c0c788c09c3322a40c388c29c2f06644924e1589fa13fc1cb4e13924a06644a8454986720dc22a3c5490992151a3c8c84706161e6c3c84e118586383e4208787904e1e1a706c5a30dca1aa2705c1951151254e2848172927b0fb427248ff92a623fc335893c9c13230c0c789509c0f22a40c9892482eb057c0ba4e058a561502701ce03031a064c4484e039136061c45b48a5914a06640ca89689b5b36b44a84e0181da03945c34dff884e199a6fec7a5103720ac40d4dfb80f2035a6fcc299025537de0f880149beb212c424818b10b937ce024839a9be309cc1904def806e04b26f6c5a70ac537ae087847d086137a607e80729bcf169c02781bc9bcb012c07e4de38886376a6f0c82b0e7d377e3d188290e793776008801301ad2bce0f7823c85132bcc1448a908f8b209c3e24d178d62345a6edc3d51bb300b41ca46638ac61ae433184e49baf0f4c2dd4dd58b3616f26e9c83d0f1137461a783669b9f02e41194dcd86521b0a360c4ed0d81372e41487a29b93062c45846c38d621b0a6e3c04d00d9371607780f5170d370e425818910a91b0635886c090b7216c42981391095370624b84b09b7f166c2dd4dbd8c5236ee0f783209b7319e436840b78a621bba059c0b3001602da6dbc50506fe102233ac6b70a5a1a8c376466f8cea19bc2b14db58666176c363418182c20602369c6b70a521c4c37685a3067a14043698db38b8e04d26d7c5291b5d36c627b85d51a2d36be35b87130ddd36b60ca818f112136ae4a789530e062482452c8a5032624826d4c50b0da504d635a86d10da6197c2be8562825f04bc00681349b4f00ac03ac585054a06aa039c075001201ca6d2c04d00e5368e01b83909b43004c008852f01ad367e2e683ec891312242724d6d80b635b26a7cd110fcd00060008d4e9adb122c6b64d9d8af20e3a6cdc2d1037d366603f823501a9365e32f82d50d59365613d83209b2709cc16f4d91806e04c26c7c01302a5363608381568de31adc3784a818072005240ec3c91b0d1cb6396881c94ff2a0453f84e49b17161c01c83929b13197c3564d878b3e0ea23b0c10906411cbe39787609b0b05940414d4f8946353c1bd4d218b4a16b411f47c19a421f026c1c5c70c4d36066b0882c9aff1adc0e085a70b561bc26bec5ad075135ee2d581be9af304340a84d77820e0542682c5031a091eee3dd883d0fcd35d6092811f002935ce2b0867e9ae307bc1204d6f8a0a115a6b6c5a9075935ae2d683ac9aab057c6aa4d698b5a07026b3c33b06e1359619e83709ac7057c6a9476d8eda358641e87ba900b20844024d5f89fe10226aec6b50da5356e415879e9ab316b40df47c7907a1f1a39ac7350f811dbe418876e8f9f1fbc3e747338e661f2a6abc787104e1efa6a5c15f1a9535562868d53867605d26a8c3391a61353e3cf882b0fa5341e2868d069a97143c6a546eb8d6e1baa6a6c16102ca035a6a5c34902e935260cd8c149a8f171c2ff48139026191a6a2c781104e20ca6a1c5a30c4d35060f7823e9a7f16742dd45c38aee19fc2af85ba8b8317042ab85c29a7b157c2b086269077155c2ac8626902720ec41e8812902f1cd440b48158662205269dcd11105934e635985210c1a1b6a69bc33906d534d61728315048934ce05481749a6307bc10e4d2f87d61392696c6b5068e17ec36a462d8d6218b2695c05301ad1d5641887549a53034c0c14d27821e06023bfc8310efd34962118474843f02ac0cf821e9a47175c103481589f6175c363473b84e61cc60f7833f064112e668a8796896f1ac419985d70c8e204c40a873b0e621eec41786c7096e12e23f9c17502e20d04098462d89f61b12315c58307290376315855d0c59036e06d800f01b91e6642383670e731ce43cc477b8e721dea394c7290fe6155268fcd1f0dc1348640c88429a3f210c3bbc8190eed347611888130ee720f43b94d1b820e005268cc1610305345e32386c7102a3456418882e8ebb20f43ae4d13908a1d7e3f7875e9a2320f441d4d0f9076210c39d8735105a1f0436384b989721072686c33706d5342e0f7833f043134262aa87fb10521fca683c15f015a34161a281748e6f1cdc3ac417382be05ca681c3e9080d) (q (ReplayFast.packedGroup 6 0x4f425187530f261f5a041c861186200f45968c2b01060aa41eb8c2907b230bc08c811718223a2c601859900922e0401080fd06c60bd417b8281066e046c1538e6f186e0e6c6ad8494823716640248b8100422ab45e5816f087605a408d88990e9a06c440688950f52033c1cd846102a90d8e02482d51b4230e41148e8308ca30d43d287a3105620a43cf87d1092a129461b8c3b0aee19346ea4117986200f45968c2b01060aa41eb8c2902322e04010806907b230bc5568bd7008e119c1b1859907361e943d4882b101a1e7c3a58751092a30dc08b8bcb054e0bd417c82b9027a040c098812b08a2354a08bc021020a10ec0b4811686c730ac6178bd708ce30c460185a1037e0b4c2498948823330ac04182a907ae30a41ec8c2f155a03dc6088ba1008a0d8c6018599044e22745eb892b1b420bd414081191796041c70d8d7682330114011843b092a30dc6c4839b0f4a1e8c3d3882b105220843a587d10e92046408d84a1000a062c0624d8988c2119461c859d1b1136862cc82b905aa06cc61c876b1cfa3a0a495c5991742011455687a10f3a1f9441487690f4606cc1cd8e83057210542308c39186a1aac0aa86e703052276022846702f60e6c72b87a7000a20843a480c486c72e846178c2b155a16846cd81bf17ae0b4c233817b092605fc45f42a99d4e01c4016802918522f2c5c08aad055205a4617889d087605c4284892a85532f2c5c08aad02d222740b885090a0612d2041cc1f0106159415483d7185215b46198eaf183e16842de864f06c60dcc49242a9983e16fc2d08eae8107307c6d082a901062f5a136c50902e1020e13680831d5d3aae2ac86288efb16742de408387b230bc6158aad0b4206fc0de82db1872119443080691292051c00a80c903ea020c26d84d5091909b6757826d17010aa6154859798063ab460f436185ba0b6618a823c855336845c08c1f0b4206fc0de826d18563a6461482b9008e0f6461784671d1a2f2c0148b81004204dc5568eab0572011c2338e8d179604dc5578aad046a08ec61a85950b2e0e6c16c87a50f5220ac406879f0ea20dec24a813d086630dc08182a9026109b674c8c29004216840de82230b8216fc318857518660fc41bc87a10fca1df4608820106c209b26d0cc1f1b423abe6018ead839630426d0cc2b004e16840df81bd1d4e0f646178da117ae0b6c61c846500d6009c60f80f7129230440a38361002a249403d809106e6090446d864d04ba25526d0cc2b1d4e0f6461785a1037e0ae474c8c29004e04dc02384671d1a2f2c75688871d5e01e400a8da10216123a757c137155a2e840bf817b10d13ab609b8aad01ee3aae5d08ea982fe05ec4614ea7804e01c2751c30f04793a167428c349d331684747c3d702d93a36011843b020a0dec09e879d1ce320a43a7403d9ce200f22a5c0330a951546226844f0aa230a2405c2a7089e1a0a3a0c2a105320c82396c5c50bb91a56082813c8b2f2f5c61c846905720b84139827b0d2a1e843cf87e51056208c3e98693094619742cb4695892a0dec2cbcc3708663a322a6c2cd0641152e20183928a6f10041fd84e4807f10fc61b403d986200fc01e8e9e894b14dc252403d8aca152c2a685a1037a06fc2de85bf04460ae4318859718723a5c60f8d9b17ae00f434a8c290ada007c61986490c9e30d461d86d90c2e202c03288210e811a561e983c9185e000c61545978b423a8a2a8c571186d0b6616c8320807f00fc61840038b2e000a01fc03f0aea1a5461c872d0b3e3a942de85bf1852192432783cd003e30d461d8c11185e1b640f181cd183e300c6cd81bf17ae0ae401e846900ca15443a1879310491cb601f8c2b0e5a207e2d08e9e901f1844519472d8d2a30e42cb80410aea16f431886490c9e30d461d8c110db2078c0e68c1f1806366c0df81bd17ae0ae41118e6708de1eac3f2880f1046185c2a986968d2b167460881e3039a307c7498c028d231cb43d041339052207a01fce9f1d323a3c01f8c391d4a30a4617859f186606fc74b82b9183e366c1658bd708d204ca01fcea51852007c6178ea7180600fc0e88c1f0d221a52753c59f1d473a8c0df4ea58b3e0f240b6c5790b7d04ce01e8aaf155a007c032873f0e7a20ac414879f0e9e12541bc837b027a30dc1f884330876040c5c08bcb005e0a9c00a813300f605b41904ea385a63a8674b8c1e8d231a440324e8f9d1e3a666158e97183e3a6474fcc031d3b07346084e9b8db228ca001c04108ce000c1cd4e99808216846cd81bf17ae0ae41698c391cce11bc001c7a30f5220a4406873d0ea20194001813c9d2f078c6084e958b8e1802749c2d3037d3a462e386289cdf11842338d8d17ad3786324859b0c510d8e3278c3b06c63042357ce6f0bf91a5600f837b092a10ec3578c37054e2f2a348cde10f3d154634a85510d211abe00f837b092a10cc61b85770d5d3a3e2cf83cd07513a362bb86829d0f00dc7434e8b8b42366a744c017003e006c5e58c29089a15e4743c3d307293a163268c3a9d07165c232839a9d0314c40c04e7f889a04b26adcd5b0f4939f63c987ac9cf71aac35685a31b5d39ce3d58e730b6939e626a84069cef15843174e7588fe11f42724e738fca1ffa738c0f5182139be2b0867c892b15c421c837a8927124c26984949cdb01746be4e6b884a1242734c5830896) (ReplayFast.packedGroup 6 0xebc1e58c29022e2f2c014806b0b1a15ac0818ba1155a3aa2081c0050736013c5eb8003047603246088c35002a18e408185b50e9e04f23acc05107591d4e31985b48ea300fc3a8800500a2000c1b08071179600b4614856b077a3a323a8c00508c211a47318c388d2b1d4c60f460b807e000c34a860a8e7b16941d44695879e01446be454b8afe152a22dc75906161fbc3c74183809e1542082c7930ed500fe001845b185600fc6178005020a00a45568c03009e1d8c60f855100d630e4232894909260b440838d8d1aee005429780c7030500fe00281050052000c615803f075e182c002868f809e01c2320c3eb081900fe01f839b8c6e300a01fc03f000a000c2c7804f0ec6307c2a8839b18722f5c73387ab0fca1ffc2da8c11000a013c0018aaf155a094c31c864104ce23bc61a8c3b124a169c11b8369037e1a2e1658320807f001400185650ad600fa31bc45b0005041600181050c17116c601454f8b461cf2251c02d07aa399222dc1cf182104163b28bcb000630ac2c78005009e154461c8105185e0edc2328e830f561e8c3d487e5105220343ff88230fa21d442518433087a10ec61b8c290b06116c15c82d10d2a2f5a22dc005009e154461c8003037e157c2d38c3508b630ec33e82f70e2e1b2c3b3895488b718dc36c85b50a9e1a3a082c005009e30ac0018105075e0ecc22d41058eca2f2c6158005009e154461c80030b1e0e6c5eb810508de399c3d287ab0f5220ac3f2880d0fea1ffc4118751027a0ae40df85a7186a182c61a8c390d161e7c4a4439b800a013c2a88c390006163c16881b9037e169c61a87a108c211fc1cd86f10f4a1eac41587e50fea1ffc411868b0c1730dc2b4865d0b6a1a3c30585548d170014001858f1cd2244c4ae8c290d1615ac2aa860b0b691e86002815502ae003403580cf082a2e823cfc52d0de11e260e98c028b2f14741f384c70b2e11d23b4c06b001603623b3c63318650b6e16d8d7a8ecb307c3b1c0030ea70794608474f9ce21fea3a6c2d305ed1d2e16987498b5606ea303c50d0c0d1d0e2d48e4e800b0014608473f86860c8239ec6e50d4d1cae02e8d6a8d2f16941d646178b4a0eaa2efc05b074d177622684b08b2f1f2c41387dc8ae30b446ac455380ae0eb22a8c5ab1d2500160028b2c894b0eec49640c1986a30e400185b1155e30ec32b86e91d3500160f38003986200142cf8003075e03041be8b2c81833a7406044a18ed615543c987f8888b1114272449f80b6122c1d540c1986200142cf8003075e0304601445f8a0a11621bec0510751030602e83a8800f127c4a04005800e30ac618837d165a012c5d080c118220df4596845f1862000c6158e8f18520ec46178e55075e16fc2ba8c331cbe30dc2ad85c1000e012c5d0804f180601345eb803b155e089c20a8c350c9a30ec35f800505720bd417b83370d9e12841608c3889430ae4354862111e1001611380e10b3206cc3b28767104220343a4875102f60014062445f9822001c1be8b2d009e300c0e58c1e86fb30c440f837d185502ee2b8843f0cd9001e6158003075e02ec0038c2f07720ec4596845b985205460168070800f000c1d78c31155a304422d8e550b820d84038863117960034016802718522e0400385890b42166c2ce8c03186a30e4114845f00922f5c07e816902a206cc3b1876b10561e4c4018811104a1254619864f18761b6430b855307321a5a24ac2010ada0fc4396415185720bd417b8151066e033c0b7896488bf011c08282c108de39640d9400780060ebc61885c10c6216fc72f85650aea30dc619820107e2001c3d087e5100e17742ef85c50d7e3a1222dcc1118622cb422d85a1039a300a22dcb2d06fb30c400183b518520ebc0b64361805201c214cc579053102ee05d8596800f15e46148565000e008c1be40c18b36030215dc70f028314a42a24005800a0e640a040bb9862168460f8003075e3a845968e990b7e397c6148575186e30cc0388029004e2f2c1598b81000e0a341f888fb017623e214cc44d1d0d04fe41e8789061502ee2828410807b0ebc0384003807a000c0288b2d00ba3a7a001c03d186230ac001804f1806012c5d08c11044e16640268bd701da02ec44e8c2e81772e845eb817b155a0f6405d413b8e220dc205dc17f117100fe2a88ddb1851000e618803d165a000c74f401b8cbe1a9a003c5790aee00fc6144003965a01645eb801b185e01545d080bb0b4230ac01d80e908ce2abc55680071796000c17a81bb05320a8419082370183105461a400385720b4c0018c38803702ec7448055174201645eb85a1185600ec0748aaf155a01943a187930f5a399c20a8c39186a0b4c17a82f703760cdc11b8321053209dc5e586ad08c2001e00d8105000e019205dcc2b0182013c6018599183e01345eb82bb00962e8401d8361185e119c09d839b00ce1eac3d487e5101a1da43a881b3027e02ec4304361809e012c02683d90277300c60f8bd705762e844858c11044e0d8447240c1983e3a5c59640078e7a20a43a7873f10561cac09d80c1000d11462b0862886f715c421f837a810700a4036403d810600f459680e100d6009c5c080f31821020e01e8b2d1862020c1b1c59f07a20ea2154c02900d5046e22d84cb08bd046621d802309461f4c3ea882b0fca1e7c411837b0a9e1a4a08bc1050876))) (q (q (ReplayFast.packedGroup 6 0x1c547644ee18e2a151a76fc60d0dc13b762818e709db716040d54ed9866a13ec2e986c69daf02846a54ed5814205ba769c3e708393b463fa840c9d9f015400a4ecd8c1e204a765c04b01bd3b262f98d5c9d8f20dc3c785389d8b03f40808217009630ba761c5f5014a0872409c8130dc13b0672182048f231acc34682710f213afe2d483a49d7b1f0420b4ebb8e3228c275cc5211d6f0f9c7574eb58c2a1b82759c68d14493ac66a282929d5f1b843e0841c9d5b0ad418a82189d5302140b54e7b8e260dc2228ce7b0b461142093c12702e51e363c688448e9f1d3c42247918f221b8a750c503100d3a7e34686de850f0a1c0b54e9d89a61152747c5271d1d3a6e19584f101163a6608a816a9d2f033c3eb4e938e26359a747c4a70a853a3606782409d1716840dd47c38ef61f0a744c7cf10893a1e3c688369d0b16140d34e7d906a1e2c1fb4e71814205d2737c2171cc707cc2fe4e5985de343272bc5db1461395601a81a49ca70d6c0be86df026e1a1c1704e4f8af6069a722c5031ac5390628181749c63213c061884a9c3715ec6ffc02b0351346e0298d1a8e7f1a0c33e82730e7d37e6084827e9bbf14bc0c041c1838208ec0a680de861708c43bb830a9baf015c39e492b80aa24aa6dfc5610d0536e619d836a9b6b25544ad86f512b936c62af84509aa7161c6a94d33806a34ca6d4c52f1a3136862bd8dd49b37198413f473b8b0e00e439d4d9980b2366a6c4c0350b0a0aac0d54d7d80660e426bdc58700720e5a6bbc07d1b3d35ae0fc83209ad3173c0fc4d5b8ac215643414d5380720e525d0c03917411d8e1fb878b0ec534ce2bd8d2d854606aa691c3e9093d343e13982e09a0b167c1e685be987716842df4c398b5a06f20cec281033901966ef806484230a7c1084c37868205ba61ac3d900563992619c7c50ec930c62ab83a8985f00ac0384c2b8b4a194a614c5570351307e19f8d30982302942054c03809601c25ebc57b03512f561db892c9797134c2a0421184220692036c02700d92e862d0857b0e7706fc0de81ab0e7606a25c0c58703552cb62c381a8955f01340354785805606921b1c05106c510463c282c28817102c26684108fb71b943ed4aad8bea194a0e0c23b0b4e07024b2c107022e38c2495c23b0fa5112621786650221111622484449217119c5ea48e58642083e10785cb00f522e60fb8562913b009c03548678aba17f241ec5cf00f701ec0fc47df8b461f7a418c83b1ba920ae2cd85750c9216f2414c5750b79209e27f853e904b0c3c0ba42cd859a055a411c2a708a920862988d18903f13fc20348198242044240ac5790725204626a8544901b16742df4807867605ca401c27502211e263c48c231802073c60747ff8a1a05c23fcc4db08111fde27f84090feb13542a047f380a20e9a3f7c53103091fb61f58d848fcb1f642e047e38c9a17023f0c08f00291f7e69e86a68fbb20ec6df47db9a7a153a3ecc71b06e51f5e2958d188fab140c0b847898f1230540e58c068fa7169c0de47d18b5a0eaa3e5c59f07551ede3588d0e8f6b057c72047b38d6236c23d6c15f0fe51eae1998e448f530ccc69144958c6a12523d3c1091bf11e963588db48f471ad46dc46d38da636ba3d0c5791bad1e6e2868d328d931ac4364416b82b605aa0bec15d02f91b7635986dc8dc71acc37146df8d661b7a36dc6b30db51e4e35888148d8b1ac436246c78d621b1a370c6b30dc11d6e3cd875a8e9f1fbc3a7478f8fde1fb23c6c7ef0f6d1e2e40c87b48f03209c3c046ef90621bba376c8310dd91dae41887b28ea320f43a8474590561d122aac7f90aa91d9e3fb8554898f1f8c26347658fba131a3b1c7df098d1d463ec84c68e9f1f8426346ef8fb6131a185c78d06151bb63c5830a8dd315842ff426d82be09b236ac5a507491b462538e528d9f1ae46ff46cd8d6a36a234ac0551b31199e0af8d048223058c08846378d72199a316c6b70dd1182e35b86ec8ba31adc377416f82be05ba0b8c15f02e105de0af8176893f1aec2e8447f8d6a1b421cdc6b50d9d0b6e35a86cc830b05840c2417f82c205fa110c6b50da904f619a862c8207016416d40d58b52127a060c0591d1502de35b80b6807f01746b440058a1634b2001c31505bd00065578003000a2ab4000804d020630ac01f804500922e8460180c11822079411040c1827a040c615803f0092300c0028001009a0b6c0228ba1000616c45568da500d6002c0168029004e0f6c5e58b8108fe035411d8c35182218e40f280c1183e0b4417b836902de03cc0b4886681ab06e40a680d4827b040c615803f0092300c0228ba1000a000402680030c160e6c09e460b820630ac01f804918060014000804d000601ac006815707370b4434a4221983e0b440dc80cf046a35e4190821b85ea0cdc17b413d82aa033c0dc4119877a24b208bc0c70029040e31b8c03000215c43b2400180021d92021c21b061e0882000c103000a0004617839b009e2f5c02380431855040e00280010c1630ba021c5ad079e0ea2000c00317ae040c0218ba1073600140278047185616b40de8aaf155a3564165823506420ae40c18c3908d20ea41d783cb022e30a45e5856b00020a84219812f06760be208bc0030b1a00141d783cb023230a2081cbd7000a0e6c0c18c3908d200fc6ac82b9009e16b40de80030ea2) (ReplayFast.packedGroup 6 0x85601882148e97007c527874b0001288e2ba8a808e97076456c455186361d2c77585509047288c3068a2081db00dc0764691947e208c52a40bb8d2202ea51fca3f159a071c5584a3f83aa078455148239486072451f401f9046013c00f8ac715ce072c56c42158b0208540d44a7181ee006200fc01f1046012c0278051009a2a5454b8a711532073c54f882b082a2a82411c019004e3e3a00fc01f0012009c00c47cb9c06370c424443b82c2057c020cdad1be9007e020813706220c5c00f8f8f009e014453f857515b210ec1ec880d0b820b94327837105ed10ee4118f950875007e02087cb0096013c0288a7f1056000456c81c3003d29fe7c88add154a2ae2020c581008206a251cca3914e9010610a801900960c6c027823d00822b64560882b150a29fc033884e95832b6400c804b0636013c11e804102c228e456080671c612b0600c804b1bd12a1618d83111d8a01ca21dc4df09a2115c26c8137091e2b2c5628ac1150a119c21d893a95eb058c0b2805d00292b46271815f09a2059405980af0066101a55ec0311f1d2a6e00480de94fb13ec19a86c694db2b840e68ad094cb040406d4a6180ba30e251cca7d039e29ca076c16302be39fa072c1e3157901960668628808300640208a6501de0394523804b14e9010607a80f301da28e40258a60803329b4032801910562c0200cc01902c605940208a7915b10196032801915b2058c0b28b01002a00ac53cc1db0001019618d80650b4200640de824102c605940b080d714f201a400a4a818c9e16f253cc0650b4229b4534c5750b7d298e2e38de08f97058c0b2802d00290196563801915b2058c0b281c300020106015801480330c6c0b281610f962be45318b09003208fc06f841514f1006652787cb15f2006456c8a691f362c04020816302ca07640f1800115ce2a04060855115ea2a6c58783b500c9298e5278a6d15b23e6c58085750c92073440e8ac68033058c0b28a631502006240ec5a10b791f2e7cd8b0114da15d47cf84d909be20747d085711a0a15442488f6d0f953e865278ad903c62b9a7cfca4f15d72b640e68ac694cf078c575401f95a22b1420a8a728033006400f8a669f3b0c441b54d739ae617fa531c01d0032298a7cdcad903ce293a302c5610c0929a60788a689f27171c6f64aa583922a92411c16302be134426f812d104604aa032c0651ccd3e360cf8216951715743024a6d95b22c14188831b043a3e3c7c98a4f14da08040af802d00523e34545816911253e3626884e3005a103c1008f8c94db138c2688a6d14713e4e7c98a689f33079c5804f9383b20804188831b043a138c0b184d102ca0004540840f1f2529b6016802b081e29b47c9cf9311a13e5e1688e5c9f1b0fc44684ab58b4206f2536cab51f1a29b255ac1fd04022ad253fca7f0456089c5684a7f89c6136426884df14e608a453f4f95838600027c9ca6907e22bd27c8cf9103b6073c5514f919562070c5664f8f82c6059400a4f8d83fe298a3d1c50706861e8a7c5c5ad00ba1cea7c4c2a5034d3e1e2f185ed0ac53e162bf857d08a93e0e35d85cd09c93e06284808100f2139418981749eff352c0178c3e9efb065c4244f7b828a052c00a4f798a321acc0ad84ef0ddd3dde2758f1c9eeb17ac2f085629ee719c433b8562849707b405f824a9ee314bc0a681809edf145428c89fe9edb0f8c1ee859f07593dae39a87cc8497092c7b4c3590c2a347a7b3c14902fd3d9605481769ec7136c26a84909ec332ec5b283b519913d7e2ab855d0c0a194a7a7c44d08113c861a4847e8d9313dc73e86c89a270d6c6894d458a1e3c8261fc50f1e9d302619382491ebd2cce5998c3f03aa302214acd4505291e962758ec70f493d7e0f682069ebb1c3c7adc6210ba13d66001823e8e9f0f9c3a74f57886a1d4278cc5d704c23c627aac2610bb23c627a9c0a31a953d4628085290e1615127a7c34902e53d3604283f69e97028c0b84f378a023cda3d5c1ed04961eaa7a4c66b05253d1e37983729e8b0cf438c83709e5f14941ad868d1e5d3d0e02a81b88f8b1f144194f4186b614943704f3f8e1a0dba6a4c25d1a911ede30687b71dbd3cf62c081a88c8b13ec2eb86f50c8a1b1a79dc0c30f8708c43e1841c90730cc474d866b0eb620e43644f398e3211fc6ae8dbf8afa36fc3004f378e32357279ac4f70d8d3cce0da82f49e6309347664e0f866e0dc2371ce0f0dc53cbe09c86e31a27344c0be4f2d8e260502795c581034d0a0e141816a9e5313fc15d4e8f89fa3a3a322c1ed105a20d43b98771102e08bc10281c90c893c9e2c2858104413c960518d549e4707b412682068d93176c27b86c89e430d246ae4f1f89ee1e9278ec3e707ed3c6637e8f189e37149c2a24e958afa3a5278cc3511e2f183429088129e2b14a437847c58f8a1102789c5e50ac53c461a886de9e1f0bb46e84edf8a423b7a786c32f0cd61b12764c3471d913c2e27f85409e0b02747824f098a460d6c76f4f078c1e1b82782c09100293c0e05285fb1da13c0626a840c9dff15fc1ca4efd8c1a204a77dc4db08193be670786de9def02940804ef587ce0fca779c70f0a8d3ac61978eb10d893b262808ec89de3160c1c94eef8b4e06ea776c50302e53bae02a82409dbb0d1476e4ee9814a1032773c42902213b960e38c4a9dc706d4066823c9d93)) (q (ReplayFast.packedGroup 6 0xc4816c57b035540ae0f08c6ea05300ac0d54f49822a3d22813c5a11ce140962ab867ea047043413f4b8180722e02810c5770cfd407e006801100d540761a182a706dd2cb61a88ede8c47188c5964fbda0323ef4058501b848208fc02a8dfaa033003c00480b0996b1aac65a5017868619e42838220a02b141420784db08b9404e016840aa0233f44069804d02fd403e0e98b46a01b0e741f0500b83ea025c3f650098af615dc15950078ac215743564d6f86fe35ba607c0590485080e6388c0f04062e127fcc2ad1ff206a2802ce4304110b7611a82dca00715742ff50018292050c00a4f659eca016411e4e3b8d7238ea7b2c241047a169c0df4d69801203625c3c00b00d50a9e1538ab880ff01fc6b44a01940228b2071cb4b175a038c5c341358a1e351409a85c7016d28be28683411ec9280651786f914013ffe21684e49ffb2c2477ec34102be14343cd86071dfa2baa7fdc73308e93fe6156858505613fde014812c9feb142c2f88220857f0d643b982be9fe7012c0354ff1806638e27f7c353027d305660a8a009fdb0d6430782309fd714142034fe98a5e05340c24fe78b561aa27e3c1df18952c9e59d8b2703be2d027d7c6191f5d3b9626e84cf08ad30565158a2e97ff166c7e342a7854e30fa594cb29182a3b945a74b29965207540f08bfe9fcb16dc3294eaf8a423aba7f1c04b009e08f209aca81016e168c09a4fd796aa31440e38c1a852f0cfc14b8fd696532ca40e48b38872f0e5c6bd8033042d3ed619f819f1f693efe19f819f1f7d3f8600781b89fbf078c0f381cd18a929565bc81db166d292e2678aea948f3664738817e81cb039452a8a4703ca292a7eec3b316c13f6e5a38b55039e2de27ecc27305b93f5e10683209fab06040298d189fa70cfc09180a702dd3f46035889d005205ba7e7c82d1a222a62711ce2302fd3f367e58a4d03ca295a7e5ca4915aa07a456f4fc99baa16f47e3c59d0de13f1618a82169f8710c4272476980961da27e0cc57168e07746064787809a055a162c78705893efe01382169f7b00340ab4fbb848208f42d3804f037d3ee635c85629f6f147c5424ae78bde2b9a7dac0a7042d3ece00481b88297052c0c24d7f8a6235fa7d8c6a30de128ae37e8a2a9f5f178c6914fad8ba6081a7d5c5f500851896312823f1f5316ac5cd46cd8be21b327d3c6090d0e2e6a75ac5211d693e9626584db081d3e8e31080b69f4313247804f9f8d7607cc19042bf857e08ba7cdc3bb194d3e660b182750e613c360698f0c96373c7c7438b1a9ecb048c7b240238cba008a7c8cd1900f237a27c4c2e1037b01640de4f818a2213927bec07f1bd13cfe08e812300293cde0438f358f163c72694c5051a513cc61bf840a963713dc2ed8b1a9e433dec0c04f1387d637a26bfcd7f00aa2082755c5571d553c3606880149e0f06046938156817709dc31b40238176008a781c27500292c7e3508b1e824f14341a081270f3605cc3a986071dfb047400a4eeb847e39c41204ecf87d20fac0fc4ec580660f8a733c1731cce05d274fc8b9064139fe0188bd69ce301540df4e67805e02c2710c17502e600bc7104e3b84ee0c8261cc33f187137d60d080429bd3060468c805301b1378601983969b87004c0ab475987c61d641ed4d9b809e06e2694c37f080d349603f81f89a0b067c0214c3984322eae14b8320973714c43784b2d8c4a158a58fc69b0ac52a862848aa09637022478e4b1983e6348a587c345015a0872584c341024d2be626d840695df175479a4aeb868205ca573c33f034207bc10c461b8c36187c2b14ae586b23cc2552c6fb15492b860af8f80838301640e04add8a023c0a303c00b0c0d2a161ac8f068b17145454245678b16159a125c52104952b5e0cc8f7c859b04341664a9f8a4a2a7a54cc35515312b362c28f88959713cc786437b867a3cfa011c02306f52b1e1a28e70824f1424093421180620842023c0471ccd1e6e0af879a8ea70584694429d853a1d4a562c03916592b0619e8f369573143c79047d180ba1f42558c0391c752a9628c8efc954705d47bf80b0954305cc0ba80791ae92a7e1ad86de9533147c74f46dd8e4e02da15fcd110dc21b7426082bf027d2a5e38b8d64952b14ac38d8544950b126c6924a818a62182a53fc23f048201e47674a7788ca2e6a53ac50d02e90ffe2fd86cc8603188437542c787f20ffc27242c5858e0c0416247538212366a2b3c5670ea529ce0268d8c94e329c453981e703aa2e8a539cbb1039a2eaa538cb191636073c58f4a6d8b4a189a357c57d0d5d299e00483a894cb014c06f4a43809629c251fc15f02c21d2e0cb81911121154645b818b1135137e4288115109106ee582805f03763e6456c41bb803e293a072c0e503d2079c56940e594ce2b7202fc82b003e293c02f80e515c2078c57740e5803e1d2c10a8a4f00be0064072805d09be015420a81ba89bf2b5c0f18ae4837729dc0f18a7480bf017c00f8a4f10561544575405f80be007c3a58215149e006402c805b00a620ac53681bb082a2b5c0e68ac4837729d40e68a7280bf1d2c10a8019003e0c6c0b081bb0b3e16842cd805f047e2992072c4df01ca2ae226fc1cd03a22b4a0ddc74b042a00640048bd70aea06ac00f8a4f062e137c1708aeb063601540dd882b0481137e2ba831709be0a9431b8f130b79) (ReplayFast.packedGroup 6 0x294201dd0e100760ebc0f381d5036639b456141b38b0e30cc55d41058c722b6a01dc6bb063a138435c831f09ae133c35b831921c215ac1e081051866198c2b185890b4a120401d805b00ae01441d18a3d05ca091451d8a4514be296c160822d139627340d986130d121282240d0e107820ebc6178a50820b43841de83c1075e16142c085570ad60adc618803b00b601740288a3d148a294c52c8a5d1476164486f8a5b0b8a08b4082848114bd041632e82c10aaa04140d950e1a06a2c0a850c051185d40d62bd903498671aec35c90a0888313c4211844107ce147461944818d721adc24049d78d1a275a240c5a909021a9a837c6b90d6a0a9483750df8d760c7435b85a51bae08f43174d138a4a344a81ac6bb0d7240d286ec6b90d6a19f286dc5870d721ad486d4b17962e354a1bcc3f106f1436e225867c9f731aec7dc50d9889e19f286bc74b12a1435624185dea1a72bec1d98af680932b240248afaa1a3150470f50cf8aae1a9a866c6bb0d72161c2b150b7867a42da865c2d10301432637f8f10a18f0cec0b747f98a0a1fe422e5033862a40ca862c52b03013f067e081d1038a2cda861c0a3081537ce1f4840c8b3316646f950c1838a2cf285fc33b20d942f649988d90116229a85dc50508a942e60528042a16f1c6423f50b584c20d9a859c5f10e120b6a858c33d0e2e1b32857c2e906cd42b60cd80009a47167c1d245e78bce348a3e2cacb0cd61f1281dc05515693ad61ad817c94571bfc515460782be181a217c3591d6909f613e842e9e730c6c0dd85d30622087200ec01d00011ede37a87b69ca714947294c918a023ce23c8c3550f21259602989649497057c1518a4b1755318e1a08f3f1e060ad25e2c1db0386316259fc16320752cbe5978b3e975f0d441a7834d13992ea66318ba9178a08a45d74c6398c6324462450ab86661b12598c1e503c6075c59850a9801e002405a50a79696071c62350958af242525e1c44d1fd52c5e22582b081d72db40748bc281cf038c07580e7162d429602d83aaa147003c00480aea14316b42b14c078806301a84fc103091942760f081c718b1426e3cb8366a133136c26684588163004c00680b09f97070c0ec8b3c8443143c1104aed83aa2aea425caed1f9519ce299884a84eb10a413a427784ee19ca84bc3c119713f360b08df095db3f340f181e715d92cee79f817296732cec59c509580660e52849cd530815160e6c5838f1b46160c1594aa38a1e352c03c8aa2a1232d2c0e88c46a11f15dc2bd82ae9fbf15e41ca42c986aa0b2277cc68d13f90b2677c82c89b5b250c24d894a909736b47ef85331b5a212a7efc18b10912d361a18f7304412d0671d867c967f304c62481c716992cee7ef8b3f039e079459d4b3f9fbe2d040e58b588c0b156c3024b2fa11e2cfc0e18b2ea11f07640e68c048d9f0a8c3674819813e0052367cd8b0d9d09d613a8818a11b16046ff4a8b8aae2a2a367c2a508b919ce33986ce85572b1422b82ab08a903565cd80d50301422e6638ce107762d8a756c33f1d591d2e3a585509bc31d2c45b4c238afe0e3a603c57f1bc1300601482b480df0144015806e97570a7c5d54b2b8d6e37c2593cc0718022cac0e481e1164d300660381e903a62c9a595cb2b03aa3002603cc07184607140ee8b26984731540e38b58980f308c60381d116612dc65b8908b0392078459f508b965e07546024b71987a2dc40e38c6095af14cc56b88a510a942064a4849b1281312e18a830f0569122e2458180967342046228c4b03d22ce2840d081169e074c5a4508183aa07446374fd9a10227f2438c05300aa3f62437c86f10e142261a0815f210f3c0c190508580a203fa438c8711346096c43a4c638456089c631486f84ca21ba648c22d1921420e2af85570cf929d60518a74942313b427584e91421420624d89faa0ff14cc704884b0322215224ec949093a24b2437c24f04b221ba6e1c00f1b851b262ed83330d9121c6128824710e141f62848ac6845f091c1174e9595723a546a2507b843a00d476d422f83da08ba322c60f0662191283ccac51e56392c2055077950a34ec57750759a761b1a839c271209539567258e5502dd41c619082cb047941be2c2867ea0db14240ba506b80a6054a834c5810359419e55881ad0b02101a09ac349026937166e28b1701e62d2a5c5cb8b01de2d5a5c3c04b170e035a6b4c00b1ad14196005800901ad418e80f8786a0c300ac03550499d0a3cac16d4e998a4202fc82444f5865a13d474c47998f322a6275bc5210c1a3ada25cc4b91ba1417e09c8e109e4314bc790505d9fc601aa82dc1d518a135e602c8d78a0b307245b24e6b8a5e39aa82bce5520290a4e1928292a0ab00d410b505386521b1a828c42b09c9198e2d48662a09f1a7424b4f1389aa3c4a826c557206d412e0f6832b0dd9412630a8ed29cef157c73b50478016004c0985045987e3dfc098504386920dc2820cd1515dd0a163b786ed050a08121ffc34707fd40fe1a383208eeb004c00880d8898308c43e1877509821bb281ec50509ca0fec22e46618cc219fa217c42f0c6d1b8e1aa86e3059140ee35c827d064140e61978aeea06f156431750358b3e158a03fc23900fd38461aa868d1c222a626b9c57d1ae540a62c09028a0670b5c11e4f379e6e20d2818c279064140be0f78d310432)))) (q (q (ReplayFast.packedGroup 6 0x2bdc26784e1080e1ae435d85630aca12045838b0d162219745858021000217142c987291002125453581d91cc229420c1cadb1816168458a85c1063a19341208ab5009e39b426e80210626288c10c86b90d76158c2bc824501fe060c4374245848a24b2605cadb18162b260e18ac89817008400044dd89ae13740608481092d0f061e0892c947b008435c83130d6a0c642bb8a3d20411b9e37386a6855b0c5418782ac966b180c2bf8408962f1ad435b871e9033024c40c47e181361f82490cfd912412bfe2c08f9295f72af400c46df801a396a238c8af0316224a209c51f0d66108c27485390fce34443e386df0db611c4182841295eb033c6b84aed8a5e2752574c4cf09ae1512561c53115392afe12b83591d992aee1778d92955b028410b4a9d8e1a1742546c6f71e3d294e38e8d668f130b3419041c58f1207140eb81db038631520e2ca53038a3f1a53dc25d1651297e0eb800094bb1c741b84a5b814a102252cc0011f96429a529cc45039231ba51ed0d905590db619b836c9477310c0e78c0c93ab033c68c49d38666273683a8f4090470c3c168823c889f2ae42278c3e90370bec5774437886e1bba3fec021063a0c4c10c47fb8e1a35923cec0cf10410c7e1dd8b5c820b0c7c08246d98be23512354c53103022a0416a83728d270f9c73e45f3868e17cc1cd4177869205da1b6c2ef06d90ac619b82b08d1314347a5466d9832302c0e68b34856309cc17782b08cc7146486446499a9e14e230bcc5d082a2e9a246c527091917f60ed81c318c115b62b68c768b6b149c2474599867204ea2cac52d09c9163e285847e8b1b0f047ee4589902e190a2c2c7111c1d15c60138ec48adb324c2378be08ad7062c45345438a56150a2b4c3330bae13b4363456788ae3bc422c431f83b60c7a2aacd8b014a2b1221fc5b3133910f627e854088670dcc1b5833d0e390c7e08281df18d5041665381d7190501261298ecc808f140485b403b8072008457a8f8a804300ec5748adb00420794581402180422b6c01d8ae9219a168418f403b808e2bfc0108b81050243342c38ac50076133c26e82a5007a2c3422c8a8d1af610f40828b030ad20124556843315b501262d285a70b462bec024843f162110ce5108639039e2c2c2d38ac8820b011c57f802117020a945868587007a2a3421e84cf09ba11646a990cd0d6e166c2db88231615011e02381051605011e023802117020c4c18c83d305322c5a082c433020a2c32219d0db004104162d8804700422e042c38313063219a4158844d1bb6212a023c021219a16245c0858700761aec35c82a5008e37b42aa8b0d161615a421981050b6910ce0108b81054a2c342aa90cd008e16ac58885690cba161c14087fd103619b42198ddb14a2079c56d45558042433402385a11605011e010803b008e2c0c1e9892c887f19747418dfd0cd90fc626b84cf21a106ce1f0892c83071c6c25941338b4a158a011c1e715d900860108afb206a2c0c0118b070b0230cc023cadb039e2b22011c02115f640d4581818300422bec81a8b0300462c3457b856b0076011c5648d5900ba15c415c82d3153a2c4432e858d03662c2c56d863d0b6a1fec099869308c211a430b8aff079e079c52841b38b1a19742b585c5087d011e0108afb206a2c0c0e78ada8047008457d903516061614619906f03a5008657b802116060fc45868023008d060e57481e515b5008e01d82150b022b6c0f381e5039e29445748ac90056060c01e81b31622008c5464047960e008458180471616171457b83f1161a15ac2c7803b15b6079c0f281cf14a22ba456481831622197421fcd090acd011e5838af700422c0c2b5858f00762b6c0f381e5039e18f45288ae91592060c2d38b111b32011c54e43f195b6079c0f28a511b4e2ba2010c57b15b600846c490dd1dca41bc57481e30396294456483d9187500862bd86bb0d7200841bcc5a10ac5008658685550af600843248b0b0d761ad42fe864f162a2b6c2e98af700760c7426786b709ba2b2411f822903962ba46998a8d08ba10fc4ea89d30db20de2010c57b15ee155401d86bb0d722c1c3318b0b0b2a17142b1859d0b422c44564802114d62b6c0e68a510d52105453d40218ada1adc1f880210f3a372c39485990d12286a4e5c0f71139192635d86b50c9217f242ec6bb063a1adc31380dd0b4e08f2367c5a70c5d1aa602586a880470a0401146638af61aec35c86628d5303dc83043798d761ae435a857b0ac616742db85fd19e9008601083788cc7166c2b141d383a62afc0f28aba83a7074c0e78ad48827104c3a84613831e218a240c6b90d6e16ac16986a8808f39cc023403d806a34b201dc3af007a12046c5803b14a20ed457b403b80762bea240c481007a155486685a10b23294456481cd15b5155627084cf081208542034481960600f401d84808943229456b885c890329441dd8afa807b00f45c0802b205a00ec1d1d0d3160500f601e8555007612848698245009a013c1d786bb0d72135c26784dd1606386c2bd85630902164436783a28b23155c4068dc08aab0ebc03944a1807a00ec1d78ac51b1601cc240c31d0096013c1898ec315f60c7411e8a7b0d6e037420a8b0a807b00ac01e43a395b62ba418fc1cb1591091657b8aff07622bea0d9c31d062606940d58581043900ee1d7803b2142) (q (ReplayFast.packedGroup 6 0x186c80d50d98e36359a337c5a921b112a652884a88a0f16e432c42db8a0e19bc16d50d9875a35b402b87eea1a707d480050d18d361bc2581c619160541be297906f1b514336800817ea19314bc85bcf7b030942d604b80a9002942ce0f68b74a14f355442588069dab0d1476a509f8a5e39ae08b8d188c5b187431644a98a5a10947bd8b9b030a39ac24b84a91bad41d62978da91a9630fc837c84b030141b628b87a4a07f1c446b344b99e3e092425c4803885a051408e8802a06b05fc08bc0cb022d40c6786817ea05b4084284817f1a32050c26a87e1104a3f1a810c0cb1ecd3fb653980fe9fbb3d2c4104fcb8a6220027e3cd7504d93d2e0658f4a9f830cec53c4fbd9d02352c61f884b1041050638984fd0281113e22785469f571c641ff4f8b8a063c6a7aec7130a8d3d3e2938f0a97ff1a240518f4e8b772ffc2dd40d59042375c06a4f4b818e35d43444f49806618aa333c3a5074e155c0048392812b0d14333809502e6029c4d64f0784aa0ca438186110f653c0628183450cce212c0b94ef184760b92772c3591d5d3b4638d85489d9b14ac28185449d8b18347574df18baa29f25bdc3371be1260e05f80bd130528065008b7b1d831c1437f8a3696f728045bccb79140917f62fe8b7a9d6b082c5d54cb39e1a06125bcc6f7140d07466598b7903a231a274ec90305d22492412c7e1104a3612741c52b2002060273ec32721692a8e1a48aa29ce7174c3798d4490030cf428588009cc32e6c3cf86de97cb11a42328be4825700540958131012a41b272dc34502e92fae06782428b13162441a4be997ca2fac2328be88b9315f42e485629a3f084c0d44039807201d25c2c16917092d1e0ec8b46966f073459b4c658a060aea5bac3591a3d2d0e2958e4696672ccc5a18c65038e2dd25a1c1e103922d0a728c34114e937f62eb8dd189da345a6e5c1ed1fd9309e7e08c57184e071c5ad4dc186663c7c2ed8ec09b6713b47638aca9b4f0cfc5954d999bd613926c9cac5006a046a6c5cd59213d362632b85c70cb11b2e2558e508cc30b5c190429b85361982357c6cb0d5d15862b086008b0f161c01e44c789ee0f9c2634221869208826bdc5770aea0b6a6aec00d0012055a6a7c2d105960442699c0431a5b2e04205475b8eb6044c0b54105820a000251ec1ef047a06d435a8347147a3c140b19030947b0d1c35a81ef1e72365451e464586b21912109c02104251aee29886ba961b1c545864ba180422e82581c70916052abe0148aae94d714bc5354b2d8dfa2cb2684c5251d6901f61fe807c963317a458c4a4180422902559c021156515a63808568850b0cac1424c919faa3c1a15fc6b3057d1ede29087b698ef0cf46484645849a1912638cdc31f791e4628f879096770d0459d4c6f866a3d2214bc021052d1cee866873a81ab14c406a4bab80422eaa54ec52d14a2182a31bc52d067a200213dc27b0c6d2006386880115392a0e38486cc93533a0454188208e171c2c4d44c61814a3eaa62ac6b5207d2ab61a28aac989f070c0ed8c6885270ba41388292957f146455f4c45888637aa61ec70f150130ee0f68611105e1e4a619c4ff1c0930962948c24986314a47ae4a4583922912612c70f104d306621e84fd1d39302e28590b2845708b41158c468dc3146437041778a1e05da602c6f515092e3627686f721552d4e30a80c31e5d116e22d8e9a968b110c29b466d8cda2d1462781c716a52dee60281cf187907f66128c7103fa2e325a2c1d903862d1258ec31302e52c5627f8ed0960f05742918b06961b140441385f11e012c1e1f38762960717842e884c909aa3574187849e8d3f2c7c375462d8d3e18b257fc1ef0482057c1a2832104f209ec4f58af7812a029c00a40f18c421bc2073c59f0aa5038e07180e7163a03c45bd48b586aa22d2571c2411f2608f2099c5630266166c1ed4ad59e1a0902564c4fd06fe357c25684db08ad2ade29583a28bcf07dc2f34aab819e05fa553c2491ba12006400860a95130ddc65e4a83818e346a526c33b0a063904526817294f334647ea8aa094d710b40a2849094a31a7c34c8562949b431442587d693d707bc4f54a3d83de35c44f5c23d1a622bfc10b49e38a521c4c30549e18a561d4a316c52d0c5926b629587d71a3606024d4c5290a02182c40085d084270834109832091af14a406e484b80f200bc68d48018b4636cc6ae47c580ae0e9a099c5c702651ca62058ab100011b3e1ad86f51dbd1aee35b8d26874713fc2a2407d8b9201f41f64289875215741f641d38e2a113c770418383060a241d181d28acb1aec35b86ce87470e8c14485b10306212a1d1c289125a39b42d883a3005a1a3a279c42309bb13cc3e24495805a0e421f8c82d0633344421742af9a762a7a146c28d055e269c2ea89a8855f176c2eb89e0851b278c4d685d913d50a260c1828915b600841468a4d03ae2902146c02103b2078c55542899606060c58a802106260c641b58289055e28f41f842899606060c48180210d721ad4140902105120a3424a8ac900010a360108ad5154e0a2c571428980420a245558ab7051a2a0a144c28905160a3c54444818aea120224ac04f06c1120632785fe848b11c446b418395b609140c18b02848b008453c4183962a008435d831d0d720c4c60585a10ac617045118e5f0af2193410c818315b6) (ReplayFast.packedGroup 6 0x1ac42634d1f8b02347a61dc24d1b952afe37d8abe8dcf168c3734c39a1ee36aa16bc2d71af1272e02589ca975734dc0f78f3906722eaa2e3c24d187504ce2e381328827126c209404986b201222f5c7fd1871049e0af8126873702e45ba40bb8e122c0c1a1847f1ee6132c1cd85eb1eea294405d4aa79e3e233a23fc3431ee611fa21bcef5086e1b020f9c1f103e60fb251fc4eb09d224ba2f2c24911b112a644a88f11be223b2048c09d012243ba10ec33f0bca427c10e819f034207c40f984a8927b0d0c33b839a90f736045654727864e2a9a13fc9250322230c4928199032242ec86085331ee221ec430812304fe053c1798721195d09fe4928199217621ec7b88191218228fc2998123029e256c13f893511b612e4477427f9d0205142978fd50fc2048c7b8834502de24f4393827e927b17946de487b8a6621847de887b1279430637f870512ba230c7de895aa177249485bc1971151427e2f2804289730ca425c4e6b866609343d94e1f805203ea693cf0501f9048e29788030246026c0478117216d048e2978803024639aa22dc33102b609c422d49c98c9210ba3ddc5390c221eea091c341024605ba4e1c1ed049a1f0a49ec52f0d6a35142878d4b1efe01f4693909e90f714bc0af87211c3e143c1a48d4b187e3dfc84f811d12a6349c49e807d13f506b64e185d5139105de6668ceb076632fa01ac1ad006a00c40bb486d90f6030c43641e99e8607a260dc1e118353f865d1800083d33fa47f081e8a123184474e4c6983ce07346344c4383ce07646214fb392ba1bec4aa460b92b61bdc4ae427f8c1609fc2e84bc587060f7a4eec9dd0c2a28ca4c2c0bf017a26125d8cdf7042d2e8e5e28fb2973f2554380895a83932e7c5d881c917453ece62381c919053ec629686e5092d2bfe57981b515fd3a460da8af297572eac10b4abb8d462aea2cac6b70b2939e62648e7898273a446094fa58a5a3ec21f0c3e107ba15e46ea4f6188560b1a646cf7118af0bd41b54c539f4a42ea0f4cfe91f6643220f2c1e503d22d2a624c02d0052115a609cf610c511a76215869d04f5122629781610d6e1c345cd851109112626875895a8bfb17f46098c490392323234cc0bd017e26220e5c6992122078c0e54b5b98a232540e48c1a8b1b00042c68b57038e314a2c6c1dd218107460e8858d16b6075462b48678aae219a70ece1d21fa33a431c8cf2a1fb18d431e8cea8ec3058c3b04e6f9cde010a6c4c4ed09d624da317c6571b1218ba0e5c1cb167943ee5a58b3d039e2d921dec3c3077a2d7287cc8830e0e222a87bd0f70e0e1c1451850f794061c0450250f5940e1bec5014981817a02fc4c04f5b8a5a3d6a10fc33f043d2be62658af89f5f07cc7d750f38b5216741f04d6f824235ba878c1b1189143be7bd8e80969b142c5a64997932e267a876c1ef18a941562428e809a6702ac6994fff82c63ffa26fc4df10b13d860f9821c9ab71adc6dd469996ae314c0e68c6a84ff1a6435b8d5b04fe3e7c5284e9d8a2e3b4a6dec21d008600d46fb4d5b8aae156c2ac827f1b7918ce5b28b690c662d9a4fdcd5b0441053e74e8912828f053c0a3801493bf277c502866b13f517962f285ef14a22a743258b9a910b2214446866b10f9347613982e48bd317e42f485628b1b34740e8431f9ec2163418f8cb69ddf245c174890685130a24272493d802610b449e479f8a5e34640c081451e191d2677787490f3d029e43080a71eaf14cc70443f387ce3d5c1f94997932e19ac4c54e63911a1c04445412b86ae030c87140a78a5e37e41a2812b03de34640c080d11ef6029c82a816e9ac7085c02185751cc5303660689590e02257a606c6f70df6255a095cdf9181a14bc0c081451b5204ac6b18db8a1d719ac4a0412b9faa0d1406c8f91001604ac8634d638a5e06040a28fd502c23f4c6fb8f911ac6431c2678740981b385c4304b47968e30326fcce0b10c1158614e8df90442156c2b04d6b802200240984109802604246b550538c361952820c1b705c93e161bf84ad07b93a7e69a81b71d3d3a16742823c8f771eec76946019f0a1802807c6111c7927fe3088ed293e71f7c11f49bb93fe3be44f9484184d2096c4dd42c5858a2102374c55b0dd10afe15f882c9f6b34ec3674f37866a13ec2ea8f3715dd0fd61bb83f493b30d444ec4e438706102a3b3c7670e591ea672187a89b9b183c5ba4d959a762b2a262c7111eb50c2e262830a9a3b07a48074ad581524392402c073164d1ae635c8d94812b140c04a4767900a1d9a17fc0bf0c220bfa25bc6f5096d153619c81ef0a9a34da323c60d0a420f9c7698ec50f7a0bec82042ff8baa095c3d9864705fe0bec68e481b82c217d419f81ef15ce307c71d87fd0156186c7cc8ad48f63175427b86f51e3a1ec43c58d11106a206c76f44bb8aea16ea142cd150d62414c6e684bb050927661a789d89d3307bc1a2816115ce38ec7da861b04822b5406980d11f32133c59d47c19d321f042174dfd866637f2874c0d31541439e6aa879b12a6025c80090309db3345476c509986fe12cc84c4a258e0228925c6cd3b171906e67a181b900b205fa859c6152165439674180790fad3a1e7438f76a1c7185475c470b868e1c2a870c4ff15293a160868e84a1bf1c3409a50dd826e40c2171c2f905c53a1602c81569b2706947428d92a1b7))) (q (q (ReplayFast.packedGroup 6 0x3d6c4ae851b0e961bfc492474b8a36001c54b86f31eb6182a28dc435014e07cc28d876b0e9620f458d88571f7a180c4ab82630bb2321242bc53309421fec882483d886a21823a5c1f3086a146c29780071a3202e43b58f710f3e0f9c41e81951636215c7bf8957122a1d2c4af4857915a229c3a58898907b214c42f874b10c91dae05388da8e970d54762451b83e614bc21a80a70a351d260cc88608a37346446d851b1546218458d895a8a3714cc2508a97220a3c7c41a878b0bb62c6c7bb808b109110d60f9852f13aa001a0f9c8c3032207cc21a8925173e10de3fd8fb2886b064421b8435098b1fec492443587e6063c4308007086e07cc83d84390a36255483b84c511b61d241f3851b02ba13ac4ad89410d6215a441688350ea21e2c21a8ef48e931e944ad4437886e07cc0c78749014e443c339885f2216352c2ec808510f51d2621b907b12ba352c04281f30e9241d44aa47499dae236a21bc1f303221d2483f874b1252248c493876b124e248c83e843712391dae3b588ce8e9307cc2998a5320f50d5e12e819b182d07ce0c788610316064400381f30de63d6c1ab8a9712490d5e37983571ace2de21abd0ff0dee22aa0f9c00706ae07cc1f9435786ae2a5c1f9c19112490d5e0c889250e9241ec41e83570a360574275895d12b6236c4a086b3151a176c3d2882d106a1e2c1f9483d8676396472a88db0f5742b448147498322001c492818b087222a236dc1b705e91b0630f8f388c6f0324066801486ef0ddc77a45958a6643d45158707146513165848db902be109428490bf096a16540478f33019a367c121443983de10e455644b5867642fc4a987e0887302845d543579b7209fe58482f483e714b4262412b81fa03fc01380b4800f001c49a40918c2209346bc400791de09fc09580071bf240fc41e80a7173e1eaa003c8ef04fe04ac00387fb0db609fc09580071ee207cc6d480b90a6602445cf843912ae24541ab88dc887310e436090911125122636088da8873236484f90bd0bb63a1a1abc3530a2e0f9c30889c283e71c4468740919b5214b40c08145022e0ce42a48599012232340cf82171cde010c18a81f30aae15f415a8c1302521222003c8ef025609fc00386370a1e438a003c8c304fe04ac871903f0d6e12d41ab8749000e146c46d8e6b12a9001e7e98db902be02848638741023a37dc19d82a31ac62c2429989550872094c5948067000d0d5e13f812b21c612d41ab815d207e256c5cf895510ae1ac446d910d03da0ccc6e9856890af13ac050907d1b72431c1738113120644348758eb0896b40fc3518fa515762e7c4ad860912aa17542758903065e094c68b443996120cec0af80a11fa636e48638741054604746b18df704a617f45948067096907a61a981e8845f215c0c788ba825704ac49a41e9836208ba095c12b11e604ac0f48439014e38ac7b888ed11c2213c46486fb06aa17641318f169c5738ac4274439825607a447686fb08723dc46d480b911c20d5475b443983d204ac47688b10316225421c8d4b1dae021446490758bb221ea79dcfff002921ee37d8f090f1a3dda21cc12b116207a447686fb11e210e4464876b8ad220b46888f08887304ac47888b1031622540f488ed20fa23a421bc5d502ba1bec28c86b309d60f9c367883f0ed6345421b412b83d209fc860812b20ea36a460680b91b5625644af8439014e441a21cc52f1f82251483a895f0246241c308887b1d3904ae0f48fb303d204ac4ac88c70a36442c86084391dae237c735c24d03da0d5c1f386111e7510e60f4812b12b2257c21c87eb91be1b063088e6a887304ac4af81e912b2231c88590c120fa25142ea851b09d6030c6fe87bd0e6a1dac68a87eb1dea1b0421c8538825707a47d9812aa23314cc4a7885e825704ac4615115987e1ad419d815f16f61d8482250c192ba07a48608fb32229430687f90c10df615ae2b588c0a22f062c46150919be220b46b09090a22b36a405c8daa83d307a44775113912e06544285111912e062c459510f909a063c4575109831622aa881c19510c143be704886083d309fc54b827f03d243bc8848da90172182c6b39102a2132574461860b025543be0f4827f0de6442487786db0f57256c43087ab11b5443648982711205442e432818f118d184e30988c48db70cec36d4dc183da091c0cd8dc0a2131bcc0f490e31b5202e4881510791be1eac43251059156065443151039b56237c4af88ad1e3e44062ed808b1d0d43fe456818b118d43f644888c5116620e445e41e984fe1524053827f067207a436d90ef91862574379812aa1c7230c83dc18b115107a687180a704fe0ce483d852f1faa06046d4836b028a045c78282f503d2067c021864f1fc141ee46186f320f5438e3798f712183230c83dc18b025622b236dc1231919192628c86490db528d62ed8a349beb271438089c09a1f0dc410d8372845708ac32c4aad86760284556907b218d2e9e1ac86b320e520f628786368bdf20f43a0422b951618ba114c5ef1be9089e113822b175a08a45d34abb85de2aec68785a7037942a685480f8a13f236478f8956a0ef17542ec88dc92ff17542ec897e9e7316dc32b4ed386b222c26feced31b97183430888f2844f321c62e8227177d001e003892c90db1bd483b46998d3221b26d5c35921c535e63808dfc898f) (ReplayFast.packedGroup 6 0x13c44a881d3126a3ce418486bd217e3e8c263809510c22c6c46d4309a17e14ac723895a83a7074c49a423183da09247b441d392a213c40e990d31d2e14ac76e8ec908821bcc1af8365098e151c2a28c3d10423a0405b83770932139c27e8687017204dc30482310d6225244a088a90846056c2cb4231915623c44a1894b02b6108c1f3851d08ea1f243e686ef0eee0c24118444192a213c40e990d31d2e14ac22084fd0da21a1415d88ef12922574496851f07320f9c21786151d7911064a884f103a6434c74b900708823dc41bb8baf11de25741f386151d5d110627b86b11d2e3b7422088ef12922504454851f0846056c3a7842e888313dc3588edd12922504454895d0846056c61e8ef31d020f9c28e87650d0e126409b8ffa86ef30f482a8ef283a713c44a881d31d2e23bc0e98377168614ac23686f306ca151c2a284fd0882131e3e7895a88831264379834f187a208474080b70d0e121405c81370c12110446d8949128222a471e851d0846056c3bd84c688db0ddc5a1846d0e1e236c2ed8f1f105a20d46888771085e302404588ac8e1f257c46e85210c2a07b41248f0116e911b61a78b430e1e30f415d8ef310423a0405b868709fa126405c8137090a182422088db03da09244178f1e88830d3c46e894b0ef2250a1bbce9711de2d0c6328ecd0de62574217883f1a2a42f44ad41d39eaa140c54581d309ee1be485e882d106a1e2c22086d10d9624b446d89410bb60dda220cd110eba1be427b86b311b6230c4a485db02ba149454f83e70ea211b468480b91e9a03f20e9ca8b12b61acc38a8e4703a63b8461f8ab90a4e12640898669118625244a0815d088142f678f88da9f9f07b41248f078a4a42f2731cfcf1e3d1d8e87e88ae89e313c449a470b87ce14743b144f1924a2554278895121fe1c2c731895d07ce18341a88eaf9d5e3c0605c87d68e172544278870b21fe20847408f011eb51c2e4aa895109e243fc74b8f070e16256a87fc9251186063443090d3124943d645881891129434e76e8f559eaa230a783cf0711dd430649290bf9186063443044f1926a255427889249e3b22bc448808b1e393d560c488a889e313c435e860320ee236c1308c8489e324d47aa895487eb13c41f383f49eab254449288db1eaa256c7a8895c8bcb42fc2f28922a17f095412688cea1230f9c84850bd8c2a030c5ba42bd857a342272bc7110c42395c180509f86aa1eda848c0c31d5d275e4eb88e0a10b226434688a29583174c56050378da6256a545cc6512b929a66b38f450d523cb445784fd21f908ae1158a690caa166c81b85be94d32a2c534507591be257c48388ad10722512821c2ed112d40b61758912a00f3b244ad4e67861e07d47334ef59dea0e927f3cc3112b93f4e1a08aeb023a1f840ba4fa38e1e3b323e7c6f912b91de6124851d084638f423a87cf0ef1259609189648ccb19947f34c559d0a31527becb1f0de13dd6174889884d70984135884c9ecb147c4a44f5b924a3ce6454819310c13c5e65d8ce1077e2d9277cc3a9056e421277ac7c51cd53b9630688f29d63226c48e811511ed39ae2d28e6d0485393672689249cc7249437e895c9cb709544924dfd9d2625726cfcd9f0112021c4494d9f9092022c4264d2583622432323c8910fae02e43234d1b867239ec4ae493d91621f5c05c85211bf91a7e1f38ee48be7256c492870312a907e62f98a8080ff01fc0fc447f9a360fb2107c709160611fc2ab820e8d371a6c58f8f751279083e30e869e80f7143c6a58ed701364084235808f222a083c03d8b3b13f5178635a8ed70bc11c5e38b904286f715241bd46198aee19622f9c6ad016e18647d18a8102c21adc32f86650be60c840fc8d251b3d395e1b88373061e0b4c11f409ba04240b40638aa11f8e35d4186809b0fc240047734c1783ea04aa4fac9770dee25e24b2c3450142305c4fa47ef868a02844b240f18a62033c31080f10fde040c1214df5867e3f326e9c2631361367e6e187ee9af314c47be8820958737a40f88da71b8501fe03f8d1a8f13001c4fe437b8a623f54740882102c21adc19e8ac306f601fc3c44d638c3e26a24b2ce81104235744b2816e9a37401c5cd49f59fa62b1c0b784c9023a045c4fa4d17819e27548108aab099213540a188251675305e05083451fa6396c0b79021099e04746fb8fcc96f3434c7e64abb9cb221fa529c53314a52ab60508ac7218e13247ea8d8d030111ae0678170860b1acc1f3860d1a723b7c20b846b060a1bba551c1ef10ad28ae35a85e19a963dfc2f0808f20022aaa4fac18514e603e24e8cef913e9270e7f68c3e82e334640bf84c902e1269e3468bfa90f7033c4ea8aab099205c47f6880688271a342094857819e3d945554171a04240b40a187e10f5a03e40148170907b3dfc7128c3e8bc3352c0478c3f0692143c0af90210fc235d459d81090bc227ea3b5c0a1158e431c2648d190302031c68d861f805204022a6ce3b0c3506fe55589d509ae033c0b08af31ae2153402c861f037d1d2e68889d1085e281a28dc327064a269a21ac19b04ba175c60b4007800e24d2102c19b040907ce492870712a9001e3a584350a6607cc28d800718721bcc2ca81350941001e3a5800703e614bc4ea80a70a361bcc6b286f31bea398c0448d670c0602cc5c885d91cad1d2e28d86f3000e)) (q (ReplayFast.packedGroup 6 0x3a022e2c68d15323a242c542eb849e0bac16145258b8a1d9a164c0a50bea34b4630407f8d6e0584166807f06410a0e29281390d1a0b2209fc4fb0d620cac04586511e3e20b441b813f0e6e0a0a208c27106a6412c208469b814603f2349c6210cad199638886a88ca3176c04590051e3d191e19d8e548c5b2e145e64295959619ac08a82948bef000479587288b2f3d2c6d444f9877a2d8a27bc30d05c90ef61de8f1689eb014c6c78a64876f2d9484583b716c113c601b839289a3016c0a944cf80162a6a248c06900ce0052242c1071bdd11d604e8d04857b07bc0b08e8d019e43b43ce8aab1a7a28f481142a59aba39220fcc2a5086505661ad86b303da185406186ed057a08ca05dc70902b20d0c05b80bb0c3a07e2107c32b03da083a16dc5f10e122c0c16d861d0dd61674328445b9cd60ea2220cfff1031106640c8308872f40841cb817e81f3392c3c280f887eb20c40608bea872f050c40c80fc86ef2e9c41f43318662176404589ff0eda3c8a1b2c1f71a850ca66d890d08613102c206838b07d6005217dc5f716990256287809b20423f4c04a42d985b20b9201ac3490a1e3c9c01a420f8c2a1e42103c1ed04921e0c3bf87710f2e081c739872681771c2431680ba82b32c0c384820f02b21a8434d428586520ba4142909a85870d443cc41fb8e4a02520a0c60f04aa326a099cd57058502566a28dbf1571021e4a88095026624d40a08a4d05f63b4405980870e363a3c7b88309152e0d943598d9f1156245446e894309f20d541b88337025e241408a84f508b62df43ab81fb1e690c2652690c51da20c2438d8e8f152e383c83a43098e360dda17dc935010e050418484f107ea0bec37a895485f7021c0a0830909e229347b887d701720e5c1fa817905f625521fbced9107d0fd63eb80b91ee2255c48a83e706aa11b4762439790be212442988630baa0cd484f4309949a13c44308309218a25741bbc48513c50c263798713115a256479b895e8283074c04381410e363e2a0a0c1d3126a391404280871bfa3e2c379871910c20f9c3e0814116361ec446088d911da0d6c05e81ef1d72182480d414192ae23141ad8140810f021c1bb84fd152a0c221bbc935010e0b5c86c8ed106cb1c6c70783648613021c86c81d285fb0d6c76942d79e8a256a0a0c0bd1d89021e49a8955010e3d140a082d712b61bd40e9817910c20bee79b864685af3d14043814112b6391404287b0828305044ae408792aa3d1416b894912b61ac427b85d510c2250445480870846056c38542d79c8a02147498f4512ba25543d8895a84571a3448941d39c322182099c09512a204cc0e989351da21c6c29385450a063a3c72382d683a724d44a8809502663b444a88133012a1c6c0e98f4505f613f42a284d30a8e12b449686d705fa08ac1b88ef506462524454895b11b613e41f383990bb6022c3648b8f19960fdc334854b0f721d6c22e42fd8266254486c809485f71c6c86c82d79c1e0dda0e9c951026602540e98a9509fa293438d8371066e05e45a18ed106e624d438d907514d20bd20e9c09502660b5c0e9893485af16644ae41d392a204cc7f38951012a04cc16b82fb03a6231c15d813b09fa0cdc3b141d385ae256c38d854703a62574184813a83a713dc27e84ad1e5a1514496894d11be23cc456851307320f9c2ed808b0186074c1fb42fb92a237f404a42d78da62572099c955088202544a88133126a1f5c05c8f451d2e05e4236852105f504ce09989348597044c75441338882254417e8095083213c476e846d08ea0ce436b86d1026624b416585d30baa34c44628943010a3c243c683f485973b74306895b09ee11b42cb88c282671b440f78d370672149c25586cb0996133c26883210596350441d8d3d072e04cc69885eb043202740d542cb85960b5c33284908b2f273419a88a8883313c423690770c061b444ad84f70832165c2818ea10d96368c544892c8b2f13dc2548aef105a20d4688878b1e123c7220cc8bd0832234a278c52709cf140438c854489530cd4199889288830bf404a844112a112264f18713090b12142a3444f849a325a220cd1b126a3d144ae87131d2639ec747833706ef0d944ad4309866e0d9217ec09512a20c241bb82fd02f21f5c74b85491e8a02e437989551eca24d417dc60d0882113c17d8eb8889f1b5c577886d105a358449e42fd92aa3d1469b82e7126a230c2368edd05fa252c451833509110bf62368edd12b6122417e8335089e417c72c88988913175427b860d139911d623a88c5112222c419a852110d911d6306835b1e8220fc68a9091095111b637a895a889f0cbc19a889686ef0c2404a895106ee3a5c7a2893512aa256c47786f509111106306869f11e10dde184809512a224d41bb8f4512aa236c46188a912b641dc19984f90c1a1bd44e6437786ee256c27b895511b6230c83b86f5083318344e943778e32113c38c901d18ed0d9646d88a9128220e44814309812a254468d809512a20c244ae835f9d2e36bc4f187130b4636c435486ac861302544a8893506120d7c35886bd09ee25544a4895d11b6230c454907701162c1c211814112810d7e81b8f4512bd0c26722833b1d26021449c895911be17641b88f450de6257c78f84f70d25074e7168418812b0254492416b867e044c090816b010a04046f28dbc812b) (ReplayFast.packedGroup 6 0x1de67ed8c6920b6325232fc65f12511bfe37f895c8a9b1184355822b0ed90cfe0b081ef15ce0cfc2a68af48edb14cc25790811a0108ae115895c8ed71b047c3850720a51d9e5f8846f198d179e027806a81e3033c2f380f10e411d96517908883a307445eb8c268ec736340914677862a3a12338c23b1f5239c22f3c3430be23fd433b86710c36179c12186530b423dca3afc0cf0e562fac11e8d3d1076169445c475b819e05840f7833f15ea029471d89ea8df707bc19f8f8c80f7016c03d436f900628bc786900b2191010602088ef00920dba37bc5c510a50dbe1b786c90df6230c0c588ad1cb21bda37dc36f0d9211842998b09095e4204461895d1cb2055435589130272269a37bcb5311310dbe364833702761b2472c88c3031611840aa88a908c22c244aa89130272094c1b746c987e6230a2f7c091115d15464c28e308a5b13b427788aa8877246c364892886df14cc84084af17c105764ce8707131d056645f818b114501064a485d10aa201040c580071e4a22a2020c0070aa20cdc47780490a66029c0ae90b1031e01046aa843b109a218c286833302e60dbc43286f702b22aea0aec0a702ba063c42f884d10ca09340f686fb1e0d057605380070a6614b4400818f0082217c42688631aaa02140ae45d18092230a1b7c3370d6e1c4429685d10bde0dba0aec1ed049a1ea42b4415982ba10bc41f8843108a1ddc3af81588eaf0d0c54147518202300c07e474f81fa3b2c08047299ca241fa2a8c0490e5215440c889990aa2065c0c8873712c115464fe85510e6f39440034729809241fa387c13917f5173e2e78dec8e17394486b470984c22322382c3430d991bbe7638df08093012447746a1849a403a1bdc70d06f519be19c8c8c8ca3157c81241238a621adc28281231921161604d8f4b023e05fc119c78701f50126024890283e327bc37b89ec833f0ccc4d540bb9c4a35ac7114095a15604f44b1407f838a1e1459c407b8cde1a5c5cd4049809214c435b809502c201ec4108e811faa031c03f833f017624942c285490de61c3472c8d7f0fde357484381eb033e22a428b8821017214c435b895b1226255419a861106a6094c3d987c3126a0f942828c90833f14cc84084af1226255412990f0817720840638531000e02ec0f88f211afe067c23a85f91f923f8203fc23300fe2492119c531000e24942c2880112b625540f4c09111b506e644988a7012222aa03fc3371cb2208406385311faa3a046ae807f13523c0c7fc412389b606e203dc07b009214c40b08123014e19420dcc50521321172091c1230ff6383c3888e0b02d7217c43180911099048e19b85310d6e058441081751d023f546bc877516f6055a03dc0490a62058456b88211d023f546bc83411ffa1dd4595800702ad012604a80490dde249403d823302d501ee454892512ba048c584853303d201ec2878a97095e42040dc8fd301ba032c5d441e98d423c943b581e88d93233c1ac89230bca1b22377c0490dde1bcc382860b203a22a2382c09512491bbe4ae88a908c62184375c7c11269118e68388610496236a0bac175000d105e17788711ecd0b2e346887e82eb1434403906f02e9012604a804902d62494119c3430de60dc20b5c6f30a66383c5004049a20613bc04a804902d507e61f382328093249428b8a9712ba10bc422878f03f2001c29c89552102405c2e9804883f32a5c4ae842f108a1e3c30a85170a6607e429c82cb2102236c6d481ed048e0e6a165ca97202e174c46d8ae512a907e600285fb03f242e20b5d103012a05aa119cf7908c6105a0b5c16b124906c62828d2906fe3cc426d82cb08b905ae4ae81b112b6001c19b836b1cb210bc422878f107e34543aa84ef02c20cd436386c50ba619a40f485eb03d608cc05c8d1909a61324369816b21011b4e28b853882d713bc24c816b08b108ce21788430eee18541ac8dab1a4a08ca0f4c42f107e345446d8a8d126906c64ae8615085e210c3bb86d31cb20d6419b8913036207a446d8ec3014a07ac6e780fc8da70cdc341c53314b9197e54c89088a17028c6b1868885b71c24540850b18160b6c2f8865f0d0635ec32c4095812a240a364c5190c1e176440946ad814a17d48498c608d3f0d0c34f4095812a23ba22fc2750242043c22f421d9e0a040204ac749012a08747de90b687e3032c08b88191c85087610e82298e0a256a10ec3f112ca42da0f8c33f1d8607c42fa8475182202941148faf18c214c410e8a512192354c3568117078e29aa354c81902010fc63548007032e24d44ad88db115241b4584908081773fa47d286a3029a24ac68e40958e920fc404a8ed7216d025604a87070dfe02ea04ac95d06ba14cc36481970e4a1e8c4548f53024602544a49081095e244c355868d1a011b2629981970d92001c46d88a9129209245158b0912261aac84084af0d1a324a364cf5311510fc60cb83f10e92259445446ada1923dec24b842d022d0fc63a48ec1032e0fc446f895f115a048c5848e51129a251449c849b20d90fc60cb85190d4213b41f8889302462c2446a88d3093627221f8c4ed0a321aa400383f1161210bc41f88451a2a1e3c78f8931125e126c29c43f1832e227c1f88f1e8d53065c72888a88d431464455812306822c2453a8a111b5a272234fc6790f463fd439240bb92aa02ec4ae46519586))))) (q (q (q (ReplayFast.packedGroup 6 0x12e20ccc11700820c9c47388d11236146c0cc890c864f045c12482850e8e197c69d887e850b237448a8927064e0662124c00711c623c446489d70cc63c7a08bc00711d6247c46a894b0df6276448781ed0bb60924142408f81360d246a58f7f12a6023c08b876d092203fa3b6c041029e1aac1798533096612746368cb1045623ac48f824911a91d7e83e81f991521ee4003895d11de252428b81f912691d5e3dc80070eae065c48d89290f123dbc47181f98c2a27240fc842e8eaf22b444a889b0e8f10bc42387390e8d1bbe27786ee83f320fc421873503f11d1e192824f1e1d1d162ab85591c6d1cde2fa8c610cf6029460f43098a0a0c2220cc50508310a56196829482831bf40a042bd952e0af2394c46113a11bde00786f685570aac6c9434d864a0d32338c6711e851bee00389308a0f17b42834175867605d216dc75705b50ef624c83bc8cf70b2483c45958b2a3052094c67b0251027604e86fa8e1f28fc04347019b12021a020c281008104260b181088def004c412469f8e02374233cc5b31a9119de7258785020119265588acd1e56392c82b46018bb20d5a2fbc18f1315162e08a80c48a9b062c4b3453583b607645b2434d869a42ba279c5d7143913ae1ad8ec489d3176c7438a8c898b066c2fb443f887e2642174c27105d2384222fc08b1729105e2d4855287cf2fd4672846719a10dbe65481ff18d50bbe549816914dd0b0e019810083f314540fc420f82b6083a09dc3250275081e0f68249064a0ba4103872705261e5c334876f1f5a0882111c49b07ce14e43f38d610f8e10747d3858a8333092409dc2e9058503c63068648818b126c2794077893636ca00bc01709de13a427580c500ee03c45848e51117a063c42c40f1802e13bc27484eb018a01dc87140c5913e2c244974077818a2c246fc8281008201dc19b80c51612005c2998e590a5a033c5558aed1612058433c82ef01fe117c3c34077818a2c2400b852d0502010403b879d018a14cc34f40c5802e14d40628e5100ee3bf41408041082e0dbc4a481270a621312062c4e909de2282046c1911bc1005e08e85331c26005c430407795ae2c24140804120fe049c77e836f145e14c400880d31ece2524818813700ee24a44848413123901de0cc88590dee219200bc13b11860a040208017000e275455580cf099201dc1a08d171fda05ca03bc11d2175011600385170fce1fa46888d61008a247c491891b060a24a2022c197115a2cb445340178502010408e85330e1639443ce8aed019e005c1cb86ab01e2153413b876b09661274673401785020104299811d0e16033c5558aed0f3a03241f780e1044604ec3009001002e027c33b84b3093a177c39285c117922e5c66b8cfd00ee011406287470e8a02340cb89230b66246233bc09f00d203ea300c281008214cc08e870b0f3a2bb472887250a9a1a7c4928197112622b44558f19114d1536355876d0c0215344dd4601832e421445642c59172127a0bcc3ed1f0105be0c0878d0f310476140804102f20474576887b0502010408e817915da396455580cf1aba370c07f87871cca04ac0b78499100642020b7c281008205e408e8e590f3a2bb44ea84d502de2aac6ae833706d6033c6e180ff1cca04ac09b895d129208ac1738371098a34a43258243035e244c1628a98898b08ac3558533095e33920b7c2810082047472c817910ae07dc5768aab0f3a275426484d3019e0cdc1b8836b02c214cc3af83f50e3a0bbc26286ab12ba2524115816f12a91316840849d202e1ec430042ef8cee35746e184af096619e480b8d1f056a04845398d8d100242a20b7cc9319f618e4324411d850201040bc8337023a14c44108e810ea603446fc8175024e3cfc0b78e5918e104760bc828100820cdc2998df9161205d48088949023a2a5c84084af05de1aac29982ef04562dcc64980f510c104766fc8179066e05d44a48b090a66047438e82ef0a990476584833702ea14cc257908112920a0402086b5187e3dfc08e903116f21aac1158ce482f703244004179918604ee0bc818b032205ec09d88cf1136249c3948b09000e1c3c48d413b898a05ec0c781790a660cdc83d8b090276218472c8f250c06001c84084af02aa256c46d8737122224cc4a385db02722fe239bc5d704ba323a387cfd920d913161f9817b20f62c240c781790a660bbc4308f25000e4204257870f12910bbe177893d06d905ee0c884c507e605e41408533008241ec2878b0912ca396439b8fd302aa1aac84084af019a25241158bfb02f62f1a4b2c18f10c106b60d689b692c7110c163493d9a1a1c820f2c053181d078e0f28c8303c62d92476c00712911c3e355815504561c3c489487f954e246a438c93112963c7c46a486384562522429c8bd093622fa114c229124920e627684e9128520de0db8d1c905f22ec4628f1f115d200e2148d6e819307d406483eb01263612400c49101fe040406688188fdf3f8c03847cf9f7603fa3e6c81908150bee2ab855905f5189e68186268f93377483547c184d2096c4e041a396b61f0451d41298252068c62547c1989e2d6a3dcc4ef09d6227a3d9c26704ba233a3d8c37f07b51ea669085528cc734ec33147a389963bea3ccc17f030238e47d0478d9f4200cc73c47839396404a3bfc77f188629523bfcc9518362d523bdc02b1801) (q (ReplayFast.packedGroup 6 0x438c0228281059242c4792852d02e2257446d89131152083c4774171865e1ac428a8045072e02e44ae88db115223bc30a815b06b210bc0f68b75107e1bb43aa8d150d8e1b141008286827f023c02290b112b5023e02290bb011e142c364411f924e0644462408fa176023c2998721008a1a24051846112b60424092811f07e6230c04d8f4b046640d208bc8af0322233a084c2810a661a0484084af21d633fa047c0451ea642ea045d0eb1d8e1b12022c8ed011601140478439002e240c0458045011e10e400b8647014342b446d408f926a010448180450142023c4ad88ef1b82236a050c041011e022c83e80a1218e044c481895b018a2502022d07b0089023e04587fb12ba0114047907b1dae24d4022835b12aa236c2ec825d1549023e54b808b87e6011604780450116230c003810913aa2aac23584c91546357440380171c49042608b80070a2e1c3c02085d1021204fc4108e810172032c09b90810a721fa468a8171040e21c20b8cdb91daa2ab408382d5067e2e6a09fc04114a6042619d86b5187e3b5c82287610212172c4fd4117a07e0664477800721021c3c28b89c912b9022e022808f0e1e001c04588bb117e214c4488515022e23043778539118a1f9c3f487fb1a22358418288c6822f022c003808f117e01142cc8891117a17442c58a971189022e022808f000e14cc0b0808b022e01240678aab05de001c09f80171205045e0038533022e0bbc08b8aab019e1e7414080070a660af484084af08660ba416880f907ea17f208bc0070a2e14cc0fc87fb10423a0405c80c7019604dc08b8141040e23ac45189470df60cc446a414182c20ce47cf82cd06d5045e28885310d6e05841f6817919221aec1948430811701140cc85d1011607e2022c8c3011e001c0a0879d13aa033c55584c9026e01140b88ac71aba005c7128c3f0822001c47d88fd120e171447a404593aa144c3ce870f000e197c08b85390fd21fc402287550e720bb400b822503f6247444d8e9b119d07ee00b8197064a410c44988ad06a209641b34141811e174485d81fb0281081e28b870f068a088c103849b087724fc474809111a50d164978077126d0cfe3f08ed5068a304c4338dbc83f7001c4a48007008207ec28b8fbd0e1e420449a8e81026e208405c8285840e088e111894283f73a0476a80a10c3e38920a0c0410ba205040fd4249850a257a103cdb30f4a234a0fdc0070a66420425787210d02262467f4141808214cc76b81fb0082001c2999081095e1784179814f1949045e33185331242126c0cb88a0811f023c08b81411186081c003853305de2aac0678161000e04fc12442ef9556033c3ce871d086615241b8882305d1092612482e99b8604aa124c79d155614cc219800702c2033c09f833d13aa135c60b90708283045c04788c30f3a2aac09b8141217641f4584809b049224044658905120e3c6447b42498c0614cc3918007067e0bbc0f285690bae20b464c8d1104c211fa0f2c9471246256417489f88283275426a84c91556033c3ce8161000e14cc09f90bb0dee30fc6ba81e50e4a3a5208bc8c30ba2023c08b8141040f0c9c25a4141822e24d400381f90ff622a4196815b11de25547408821019602e435b81610082081c19c836b059a0c840f5814112b61ac481c8913221a3fbc41641419042032c06380b90a623a040b083290286050480042078a2e06e419888da82831fec3dc80070a2e010419c8f0506d60b3416a8f9f1cc218a42ab88670cfe39bc6de8b81023612643dd4117800e14cc08b86b7104214c406380cb217614247de809b1f8e32446bb86dc822f42ec83e809b040e045c2998723087603740a0893912b223cc3f5895e828309242f281410e8d092612488e6840f41f421d809b000e352c61f8085022612e447588d5040e243a25cc09b0082001c29984b8887710ec471474782762442371c8cf032e224a331c91f032e228a32fc89f032e246a25cc72505e6053c1158cb4811f023c25c85999186066654b879d037e001c43d88db126a256c4ae8199115112e604784b90f3a230a25cc8c3011e001c0678aab026e42ec83e8b090136270c208890511f2241c47e88cb1cc623d2208c007067e1044498893912360ba4486447f8cbe1e22208c00705de3c7c41a878b0bb603f40428f76867f24544af892705d2252a177c8df11aa233c17488cc85db2aac09b89d50a26033c0f7833f15ea08f430481af00b2349c0a18225000e0bbc0cb89290f12242434682ec85df22b444c908505db09c43714225912e065c47b413f83de28f462a408f8ba2023c176903f0ff616640458891117622bc41791011189022e388837305ce16643fd903f0082001c33288211d0202dc5408d7f054a357405c80c7026e182434380b509720bbc358808b11a2227c486813382b61042045c47f02b604cc0f6808b027e2e0c1128b888267233474e827106a604ca23fc47f11250bbe46e89151156056c17784108973239c47888c908ff3a746c08f1e85db023c85d85d1000e41f4331847f116e22ec45788b1118a0bb425c447f8a121adc740809b104214c46e180cb19223f1c6bb847e8cc73ef4461451b912a065c471408f811e07e425a88c3064f032c0bf804d01fd066604584e8811f1d7c2e887570ba2230c00380410136023c0cc893911be23cc494895f1dde) (ReplayFast.packedGroup 6 0x29e05980a70092056419c81611ab614c47408fd5059a34da0acc0b300921adc0ac81ef014e14cc6868f990ce62eac584815f1496406c57b9081095e17ac0008fe3190220ac29a41598362022a059c1b1011a005c0dc81590e1a3f2c86f80b311f2232c22f889682b306e4298808d002e06c40ac853322260cec0ba8a7902d642042578603051a338a0dcc1b1011a005c04541b1809205e40b085311d023f540d88339014e34dc1668d5a836305e4046882101723a0409b87fb0a6237e419d817514f205ac4a4851710724204142834482f314cc877416b904214348538e8080931fec024408b8bee21f2024c08d011605ac024828102f2026c337894882f305ac02485310116056404680a7129214546fc8d071f821c0484083450a721fa468a89552072256a0b5c8ef0116438c0ca8159011a184c683822f22320bfc430408b811a05ac298804902f205d47e089491072420428a895b065e022a0bcc8ef02b205ac41080b9036207a40bc41b1809202344ab88dd11e2441419581ed049a026c4a58f710a2e1844086891482f305644aa416b82b205e40ca8e2b0a6605ac4a7818f0bde23120cac08d032905e60bc81b0832b3c94022417988e206642b580911b91056681f871102b2199468741598e220234339808f02b20dcc1b88675043504ce7c3840c811b14cc04681330b2a05e43798d6482f304cc5cf415d8596223a09ac0c310f103c60268152811b0234379853302f230e4078815d026a06540dc415d811a05e40ae818f01e106e64ba870712d103c607890f882f302343fd8b9e811b023481f8e0b02f1043613883530f86130c086417981e22182086c30b098103c607881b91f6503c60bc810d0de6383c0dc81f12162001c07841b9821a1bcc1b9810d02f21bcc70780f10cea0bd2078c0f113c905e60bc8f47021905e6140817905ea3ecc0dc87fb021906e63798c0d0cea03c451280f1144d05e6140810d0de606e400382f51e4a42c4164867b1ee219d40bc89f4837303c44a4408d83e606e407886f3045206fc16d86d9011906fe0cb8191000e266409a897083731bcc0df81b904522c0c60585f10c322a720dfc0f10f1106e64fe80f181e204cc7d941b183722252078c10d026603c42308b9f06f6438a0ccd109118904ce0868a97021a04cc0cc8e570c1506663798371061e182c34983010c42167477541338de604342a4810d152e0434099860b0cca0662099c133033303c487141338c16043407886f315023a04024868706e604dc173895b0d6222a446d88ef0266244a0bcc18b000225f40cd898a82e31ca45034141874e177c02b817e821b42ec078c10d028210dc0784141821a1c5c078c0f10de6043409a86c8821b1bcc6b390f7021a182a091c8e311ee41cc467410da07e08a2078c6ff1249033e2fd8c108137026c0248903016f01143ad80168137023c02280f1013614c405b8d071fba27543448113018a10ea05bc09b0f3a03c445480b70b16250205bc09b1d0201140b880f1065e13b4140851508c214cc05b82a50a0a1adc2988c9107ca208405c88ef02461844334841d1b021b1205bc171216e011404d8821018e3a04800838b0a623f540a18819011e0ca4078832f0d7a0a04230892511de07a4308833906d6050416a825317361a7c31485d30aae36f433f9014813703c40478045019e3c9468386890226031405b8923123a233c048809b11c502de07880cf008a1a2408980c51a0e3c940478461016e2aac09b810d0136251478c88d28137118404780cf008a3c9407886891556032429986bd0e46341c051828101363f1c0928a7300b20bc40e840b7819e011479280b6821b24fc04d81e4819f03c435e8533011e1c7485b89250a9204340678aab06e20dcc1878e8d047a169c1688a46821b03c4047895503d223ba078c08f08c201140788531021a3c947a98d071fba2754493882112ae237441c8dad11e202e4369834f0fce1dcc350410d81e204344ad4171811e2552086c0451f9642ea078c08f08c201140788f251ea6341c493895712be23745968261108a04ec3c78915013620e46d686d281e342dc454815b09de0cb4492895d02c2023c230804501e2255424e895b0d6a0cf430681710456244c355879119f207ac06e8321155604340bd41718c1a05c406e88ef04a6321a078c08f0a2a01144aa80f1139208ac4778171819e0e5a08ec68901461612084cf5300890256067869a811f011404781091e4a42c42968095027e444408e80a5175504fe020854d0ba10256022808f02123c94858852d08c201243ce81bf019e2aac00b88cb01fe0e5c6ae8907112e241419988f51532104c41f88fb0eaa345404a86c70cd2174c0d88e648213011429981090e1622cc0c888f68213011402480cf0d3603f411280a5002d03ee051869b0096040205bc04514ea0c3c34481131a0e028c28a8461016e031408487ed02fe03ec53980292001042605c8f4b11a624744748231128902de7a98d070d12028c4af88dd124e23c41248231013602e43038e1f2199023e23080450a66023c79290b1027e1c444ad810921c61c441b983271d02199405b8a810ec618746cb413f808a023c792813f02e2438c0228281059211844ea80cf1556132426a8397026e3574833800112ba236c88689131c222a641458b8c82e304fc022808f1e4a))) (q (q (ReplayFast.packedGroup 6 0x86e37e8ec48433149c38d83a2841f2704103c9c70dea2712100c19b011107f669484d50d0907ee6f581f99f7213920f9c557200507c64ce899f0baa264a0f6cd830c4d06b60d681ed0bb213ca0f6ca35142d07a64bf897b0bae26520dfc71b06e106e600c8afb06360c440dd85d304322b420d8ca4d00ed030e792808680930124061808a83333e1c3e641978af215fc32c4195a106397a0c8c30d1f89063e05285f50815062e1eb8dd882f308841a488e51a9505d6352883682d714841184007800e23fa0afc3591d6d016e02d804d07bd056e610890b183905660ac81db03c229220acca5703b22b7a043c007010d055e66385df17e104fe2558f4e80f7031c03d8143200212441f88bc50aea3f22091c8b90481047e29587d715c226b208bc253049e2202086c57b0b7903ae0038972818b07f40ff820116fd02ee2818aea816f015c34b40b389fe296a058c3991999029e7d286a31de1026e76f88470e7239f204ac4f9077a425c78b40919b2a2a7a047c08f01221c0c37c8a328123280c37a8a06811f28c451b86fd1409023600389be8117001c4cd4089800e279a03fc74b105901de00389508093001c4ed4045800e287a020c007111100d638a86d8802f28b4003c08d000e065c0c8803500820564024889111462bb444a801706321e5200bc007032e01240c88891006a01044518aed112a02dc44b8f711eea2264046804506ba1c9c1a686e304aa005c45340498082023401a8045000e064472880490ba207a44594049811a00d40228049012a001c01a808d008a341c72880a306ba131408b404980ee023401a804500fe022408e808d006a011468381590a32010400388e91276234c29780488113056401a800706ba0234565866b105a20cc6888781085e02ca03fc035011a011468381590a32001c0c8835d022e22c411880b90d3501de0468035008a341c05381590a320104003835d023e252c46e8aed0a5e23c4024cd19017208c2020c08d006a001c0c88088806b1d24003c08d0092001c03b809a802f02942fa80fd1a66031c79040078082023402480450136001c49282c9064e005c7b88da91bbe031c0a28f7b103204040168d9b08160bd41b9864f00fd005e0478948800f026c04781590092005c0038925011600d47b880908137445c003408f800e01240c5808d0113026c4614049a206001a00bc00702ce02348818045002e023c044804915da198c54b894a8093001c0b3808d2206011400b8089011e056c0248041027e02c416490b112be23c44a581b111b902c60038167027e0cb4020808d2206011400b8089011e056c024892711c624a433183590d663dc42178909107e09c4376812303d60d1c76140898a66435c8588198802f02340039103002e445c03bcaed0136252200bc0072206445c00b803500ee0224045c03512aa023404d8167027e056c306808b06aa1b84477837711b5022e28c808d11c2233448781ed049a0e6c6d44089811a026c7b8894880ef001c881808d0136059c09f832d009223cc4ac894d11be184428b8f711b5207b412689170172043201ac08d0082011402485330a9205ac38e4017811a001c881911701360104022816702b60124299892711c624a4392866306b21acc21783ff1ee220fc0918908800f22a401a80bb124a02340038d07002e240c003850d100e044c0468d07002e0cec3cd836b05ce01dc0ba8949018a056404481b9128102260468941122644344a990dd1c2101de2998e090161001e075819500920234003807701123a644814077832a023404580170676057c0f78bab15ce38ec86d4007832a001c4a4833b011a05e403b893510c225047e0895321d22c6c26b817f11b62bfc0ab805915e503ae35e80ea8113005c4658851120e23e404484e881d70cec024868281772494477808d032a02ec23181588177056447780b1011a1baa058c19510c100d60df8035016225dc0df8035016214cc54b88a48163256c38b8e16806b256c0df80e11bf224940df815901763d5c0ba8949016207c47bf8c3f067a012401a895303723c3481886ab045629cc075403582ea023400b8035187e0cf435a8533107a41146b59081095e05fc3b0823501c23f4459740b1817602340f88017006a143c7bf8c3f1a96057c19e86b5031e038400390190162399c19085611fa2230c8188661059a163205dc08d03e2005c6a580e103e6025c0fc8de9017623bc04681fb049623620fdcc3f157e174c11084531cf107e60c7808d1162092c45741f383e2143c19e80e10092388406e88ef1c5225520f8cf7f187e352c0af833d0d6a01240f881ef1a6e1d843a08a7f15ee3ccc41d8fe3035629620f8c04901ba23bc4aa860f04ae321a0dfc8a903e206fc49381f1814e218205bc08d016e01020f4caed11f907463fe81d083cb02946a841d182c207bc19c8d51064202ac04c82791e1a3a4400a41bf832a22320dcc33b21cd06c62178f71107e2e9c48a416b8bf6033c5c090b8823b165c08e40bb8a1a0cec6aa88070f3602ea0acc04912b901de28a808d00ed02fe43580bf130d04d605e81348123251c46a809111d50426135885f04be2362053c08d021101260538049032e064404680451186142c45440b3811a026c022851b11d61a247b8811305262382053c7490093249402480a70f3a02340228f2521c5) (ReplayFast.packedGroup 6 0x214075897712f22a7c41f8d1515961b444b740eb80ee3d144ad808501d6001c343813d107e2a7c4ae413d80ee34543c98a7d0ba61b440458acb02fa07944dc408581d6005c03b8e97000e1a1c4b089a1010a01dc7a28e97133e18c43c98a7d12fa174c0f281f081d701dc29389550e36030e1d1808681230dcc3ec8ebb146626740488a208037194400d408d847a0d941214085905a344469c401780ee39140428ea1022636e417384391e4a43647a28e59002e067c5184017887201dc7a290d91e4a180c19d8e591caa022c74b80070d0e005c0f481ad055e0802022c00705a601dc72c8ed10e36023433b86d1008a151c2d181a30d4e0f642ad880c81173964481400780ee001c16b401793da18c4792833b0872395450c86030c022712003ce59002e030c00384fb066a278c043890312ba022c37985490c920282045c0eb1d2e230c04589cc81d718243068955011b06fc38d8655061e151c32b8575047e12b436d85be8117240c04386d11292174c0fe81e5125a3bd432488db0732066c2eb808b185902262808076808b1de472782a51fae070c59b4007800e396435e80170d02030c0b3812f010e01dc4f1854909fe0e8c1b885470cee081c78d84d3061e12c4075817b1a9e08fc418883b1a8e101c1ea877f041e19b2003ce590d7a005c34080c302ce04bc17386f306d20824003813d10661e040448045052a0454637819b151e2a441378dbb011908264f182058e361bcc72c895512823a5c461895d12063ed45654201a07210d44da41ad8c0627bc0d68357138d07a64c5897d03d20d5a0cfc19f13d228544e085db1e3e0ba441988350f021dc414883070411067e197819e8187030c454417da0722b2c50740eb8ed612b4340827a802f36e4100837306d60c3418782e11d1a090409b80b9002e03ac379871b0e2625d44bc82ed12c1005e00b837300ee022e38d8954802f08ec100836b061e090405c830d05c204dc746833d06460dcc3798d37002e022c17682011a6e0dac191833d061a0b841878e8d048208ec1b981370172005c04586f30a460814389817d138d081669b808d040234dc1b58323067a0c34170830f1d1a090411d8373026e02e400b808b0a461bcc0bec5d70f2620b441a875d0ee208140be408b86e609140458713134109164be83730de6175c3c9882d106a34443b88edf040b0c0c10240178de6005c176899e802f005c3898a36847708041b5830f048202e418682e1026e3a3419e83730de6396411d871b0e2627a4122898d13e20bb66898f08848b3964100836b061e3a344c58e5906e608ec38d89e90e2608041b5830f048202e418682e1026e34dc12289af1a261b3a122ce5906e608ec38d89e90e2608041b5830f048202e418686f30f2620b43ae8d111ca627ba11dce590111080610083728407031410142019b7239641b5830d06720b7c11d808705da03e41cb800104020912176c0f90e361c4c418810485d327a40cd89c0800708dc00142e38b3e3d7a16dc88b11061bf444742cb99a233bc1d98cc2857f1a0409784df110a2f4215ecc9d193e0ed45ab42a5968e3142149c0a5010d0a362c48a7c840b0974102428b8b9a1032143c001213a416459e4285876e422c1e183b919910a061e787f284f3132c5e542719dfe2c52135cb1f1a3a0b8a130c2b504e60bda12bc44d0909093636886cb0729092617b8da705f108ce5f28ca284630f4c2e0422f9cd20012114cf5512490876232846717f9083e35f8b32840f133440841eb899a1fd20c8ce51010d04c6212842d026105de1a08e41017620844258e8082bf183c40740b18fae031c0658f45036243141108e970c6202c40a281770d9612ac24884ff1eba037410e80b90c62180c0af8611040e14841148a1a82ef1f5c06380b11e4243140a280cb01723d140d882211d2e14ac0b08631045e03740c884ff156e30cc40c86f308fa120c0c184e503d618c42e0820f0c2205dc6668ceb07f200b41dd8632841f282c506896b0c8a26ca0f5c1831e42058431883390466040464685c1058e3efc0f58177141a148411841778c2205da0c8c63101621f5c0638f21218a0514065820f0a920ce478286d104661abc1248191191a1dec080424986720dac0b08297191908ce19c84751919083e31885c11e8a18c430180b1045e3a5c31880dd1c39057e318820f138e057c4da422f89124312058c63106be1f5c06380cb017243147a281b104420584058808709fe2adc61986f312ba183c11780a506720dac080849100d20f540a1840908160bd427085d3210e07ac1198a2712e227dc19a8a7d04a60afa119c51f0463094c6e6422f86b208c4117897084633edc42187771876236a117ca270b8e26f2114c5d9089d02c63eb80b91e8a06c411080b1156e15241178a2714521bd4114422f8a3a081e103897914360cc44e3420786b2081c50c896d136a1bd42e3420786b23adc37a8207066225da058c22103623d143eb80b90de608a40a080b08453289c4b88a29066a14841ac886d0f6e3b142e38a130ba60f944de84ff1dd102c63798e970c6203743eb80cb01723d140d882210c2214740588a0b141a25ac60283590b8e20fc75b89b31a2a28240528a7d0202174c61790b8844b36bc22889e2844714ac34242219d2e23ba10dc351043501ee3eb852b03023dc4619807b0961)) (q (ReplayFast.packedGroup 6 0x17429383ac848b0424491423984ca08e211dc00116ae0764635423984d209444e74153809a1f5c0a9422f8c6e090a067c0cf010d08ae006801100e107e67828bb0819f07e403b8add045e033a0afc9dd02be3b92107c5ad0b42022a104c2bd12590806009801101bd07e61498100812b02541f1892c83ef31ac31c8caa83e32d440e38c4c82df15fc6ed4129873224b2057c129074d021638d8016808304f40fe80850a560102042c085015e0ff420285f5027a34640c08c9103d2212c58e4085815e0ff42028085125a0584297816f0b6e0e74100416f8bda07c47c340af80ee05bc0578085125a2784094416f810a24b4057839f027a22740b781f700ee0e74297816109fe12ac535857107c632cc1c083fb090e07e20fbc16f010a24b4057839f079a29ac85a81f703fb438403b41f78a5e04f478584a082df02bc297848a82531a5c7f283ac815f07dc042892d027a0824107816f129206fc03b8c310a5613fc3eb81fd1c8e1aac0c080d11e1a272c4258239015e206c15f822b025108e60c0810f010a24b40b0812702e61a04189827d192214dc1f4808b0b6e16e42b1416f827a06c469b816e841f07dc09e82f705ea06c440d816f83d205ba104c1f7027a02a40558d5d02dd07de042892d03ee1e7c1c183dd040b12ac03b4201810a24b40fb8bc50f3d07de013879e83e33ee482841e99b863574057415d895a01da042c08500ee13fc54a82f682833d847c340d39b8a2182062cc3300ed021604281e501a2034c09e807709fe2a540a78b3b1eb5021604283af027a01ca042c077186214ac27f854500ee0ebc0f280d3010a361c15e864f0c9a1bcc0c180d102c214ac27f8e0503020a640a0830f047e2e840ae80c50faa14dc08790b482bb13fc295881b1a66010c79083fb192105060f28085075e034c6c382bd09fe381414c852b0c9e1bcc0c18173018a206c81740c5857a31ac1d7813d018a25243558ff11b8a057465640c5830204f40b0879f08fa00cc6e280c4810b034c1d781e91bae050404286530a5e0c3c2f8818106d64354785872083d32d5c7cd8c9e83cb1f5c03b41bfa05a2492062c38b1aa60b1c062887283670d0c38a86cc832f065c1ca41af8aaa39fc045c3df011506b623c84bd08ed067e2218af882fb17d432c417b8a521c4c1d141678a4e01da0a5c285036504f674b8076825701ac039805107b504a65b680f5191104864f48a310cd62882020ce130081032e29780cb0295044618a82dc81d739ac1be40c3879e021204ec0071a6e0bd41498baa8037005c3798007003607bc69b80c3075e060c17a8f99013a18dc3e740c3803634dc76e81ef06723d14003892d09fa12b4342827909ae136419080c308ae0a7460c40c3870a0e1c3d3829b08b1006e08884ad0036030c496401b80360c3c1b5800704fd030e08884ad0da2030c3f980170e36006c187836b022212b406185c10a761b4400387130d5607d418e831b024203f409580270d1e090c41d80eb1bc614da090c4ad0b8208e411a86d10d5607dc18a8e970b5e048431b82f504ee04a42b141218da205543558ee7089a03ae07582ca8187044425686d1000e3a5c0aa801b03ee0c5400b80ff020208e477a80c3063e11340198ee70c6d030e389871b1e8a030a088c01b061e07d40fb80170e261c6c7a28007022203fc08080cd154208e409e8121125904f63688f6d070e0dfc05a41218da20ebc77a82850187120436880c2822309e427e86d1000e3a5c00b801b061e0dac0fa871b1892055417a82ab04ea0054248804f0b823f8200dc01b010d00be5198eb313f1006e00380170e261b44355802f0e363d1474b811104ee055413a801b013e206431b8fe301fd006e0bd84fd02023f8c00d841908121fe40f985c88223005c017871b1e8a048456481011fc604440068070824300bc00b871b1e8a027c090817b0c6e044407f41218da2001c74b8155005e3b9c1868c5682233f8c00d8819083235cc3fc40eb8da2218a017c4fd002e1c4c38d86f31e8a3a5c003808701921b4401780291fc600540b18121021603ac0f98d730222115429d84ad03060eac22283e909021aac4968863059504463688e27047e06bc4ae88c312264434141894881d73f8c01481fd00e100be0438101002e00bc07f86f3095a060c06688190ec20da422686d10f521f9404540c38d56218c4aa809199ea33e431a8c88805f021c07f80cd020220640858121005e13f400b871b1e8a07ac83380911c5e35cc22a409183fa1704496890311b619e44aa40859a420ea200dc02d0fdd005e68780079cb2001c03b8f45002e1bcc6b3854906e60dc416982d5059e0c3c11f823d1dc6168c042809109a6132429386e7003601143d487df0a8e030c097844d095a0d842df808a81871bcc0888637018612c40bd8086818712b422e85bf0716181432c40918de6030a045c31f1259021603b80170de6021200bc077002e1c4c042c5290185005e03b8f4512b6001c0428017008b156c8674017810a005c318800700ee022c1b582d313e607bc7a281f70bfe1df4022408b8c62001c03b8f45061e0ce44f981b70d4e156c37485bd008b1f7c70e4017811639640038077010a005c74b8687008a024416a820512aa04bc2a384b10d821a9c043844902f501164aa8077008a1f62042c017011601dc7a280070d0e) (ReplayFast.packedGroup 6 0x30cc11190c521aa088405e80a101e503e611080f3924a252412a82d481d32dbc14d8cd281a301dc0bb80a11eb502f62538c3281430cdc73d401780ee005c38d8e0f017a028448140bd80ee021c00b90e103a5028600b8087059201dc04380170e36081c16b80a0809318246d78dca802f012405e807712aa04e4043817b12ba183400b8f41107e3454148895b0f2622a200bc077002e43144614049817a01dc00b90c512aa04e404384ff009205ec4ae80d1112222bc7d5809d014a231417e874f1dbe0fdc32040d192aa01dc043804902f6257430680bd002e431409c84ff1e8220fc68a80d1114623547d5809d014a252c3a78a7d0ba61902068c077010e01240bd895d12aa183400b90c509fe236c19c809d014a03f43a780b9099e080400786411e5e07e476d8e59122502f603b8955010e05ec4ae8f4508d9012603b8017218a074a00bc94912aa021c00b804900ee1c4c4ae80bd01ba03a406880b1014a13d407e40d186720344306808709fe03cc0b0852b0fae38140a181491e261a146b48df70d7237ac58584e481e7183427a80f281d302f40438955002e01dc024871901d213d438980dd12ba03e426a853b024203fc07e8137103e0f5c70e413783e6100c17640f9817a021c4aa801700ee012438c80d101d213d438980dd12ba13fc2a0812101fe396407c83d91c3a07cc0de8fe082431834079c551177d03a627f8161016214ac70286851e263e442068b350dd207cc0fd40d182aa370c058852b1bd102f64aa804900ee1c4c4ae860d002e04e407480bd01622184068886303d21aac5c980f3191103463eb80d1010e14ac34287190e263a0c72c8121107602dc4188d470f062f12090c681190e048467b40bd81d2255402480770e2625743798155000e02f2074c09d01d205543e490331ae22bcc42e81b5037209ea074c1ef067201dc4aa80490e262574306808702c214ac3a98d3706260b341098321042e2c2c05590e50fbe218c588404980ee021c4aa804902aa03a4003817b1e8a0dc406e8dcb1b6a0ce464d825d11b503a604381d300932adc03b40178a3a021c0948049093203a400b807709fe150a00bc0e90bbe01dc09b801703a504de043813702f6257209bc9550dae0caa074c5df01d2055403b8139118622a40c38861000e0ca2074c6f312aa021c05881b100ee3d143eb8713017221844ad88a912ba12dc30688db050a1ef439a8d15108629f469c8a850ba6218c0e888ee809304a42ef8137035a01240ab84b303621bcc4aa8f450fae1c4c05c895d0c1a333414287dd0f7a31d46648d1512b622a431e8a7c809306b409485df02aa03a400384f5065201242598bb68653255438980dd1b963332074c6df0bbe1f246e38129176a2d840748860835b04dc4aa85df025206b40438077065205ec4ae80170657183406e8ccc865301dc0e9c13903a506b603b851d12aa3d143eb80b9035a257430682850f7e1ccc2398421065211b466f432992ba021c27f852b1e8a25540b0883b1a7a3e0c2a48d470ac6166c194846d19ba18f466d432998fe31e431d8c7a835b36bc4f186090d0e0a147b581ac84ef179413b88e2864b032418ec68901f635d2189cd370ffa0b3413d4301810e341c3e54245898e2492084c2450212374c42a426583de3f8a12dc26504b626c207ac0f500ed0b761f3876708d211945f64171865205c4234846f176d05c653b8b9881eb0c9418082f701ea25240df817081eb03d4189831d03de30c40708fbb05ba3f8c7f989cb0c4a19c48308fbf00860bc441481c4863b038407a876910420c7417b81bf176505c6355817119590ca65dc8bc708ce2e720b8c26502e10c9619280f5837e0bdc07a8b56864b0384039431f8806193c04a431d84ca2602090c26902410c666618cd105362db2189c0e10f8230c4437430b96960a7463a43078dca29b2182c087060704fc03b4301827e021a17fc54700ed036606d80d900a64312177c7f30f8a03fa176c8290eb10ba629090b284672fa41198ca108de32c2119c46704650b862948f0a85bb2e1c7dd412b8256025216bcac5103e08546af42d5825231d2167c11f0fa90b2e16582a5854a222a165c43f054a061c4ba42bd93be265c0c68884857313f42b3407f80fe1b0a138c2710fed045e11c811710e90116022880c855f0f1449642ab877e24b2152c5b31259018e031892c853b0ee4496429b876a24b2131c3b3125909461d8892c843b0f0c49641f7843a098a092c1f7194d047e092811e81370d4404d411784a2045a14cc4e700ed04362d0810c852b391c03b42939dc201da0d9c1b300ed062e2bc818a816302c403b4221844201da148cf4500ed093e12c824f119104d628187d500521eb205fc135017d0a1620f84bf08350a0e5dd80e916c909fe2b6846708ca2f8a10ec21d17ee11bc67d427d97ba15b42348c7c84f707bc19c832084c72fbc66a846919b104e60d88e45010e028c6838dfd04f6140c09c8f1b0de602f605e88da8273098c6fe89490d1a06c415c81551d261aac461813917e9098e749895d04f6021c683850304fa098c379891306da11b482487aa84c709f413d8e45010e028c0d880bd8c1a1484461886106b602f413184b710262b044ad427d810e341c46d427ba1b2255213bc5e50e1109d63298e1d1115093670a824c84df381403b405d8b5a)))) (q (q (ReplayFast.packedGroup 6 0x156470e806504c1018606782ef00922d2c63a84a5010101260148049002e01841298221045101860148049002e08a403b802900c201a40248017010e18c409e82210446184464380dd00f622a2030c077009200a4043863105861fcc03085b1019e2b6463a8bd504c6029c6408c730a5604f409380eb1c3a03747558f5100da0e52075c9631dfd033e00b80cf1cb60882067c0170239018602487f30052018404086350c7e033c0538cc9199a1f8c66940cf84a60882040c6310b82320a030c0490fe600a40308c8518ea320c04080a782520622040c5750c6204f469f8a631736030a030c0770092005c01480870c62018455b813d04421bcc13b8255019e226c4938611051901860dd80490fe6005c014818902523324665806105d6298c3088ccc80c301dc02487f3010e00a40c4812919920b0c03084ff01020dd4093840303160fe415780fd0f5e02e431b8d6108520a14272860d0a522572040c0770aea012400b808709fe18c404080b901ee102426a82070de634fc1f287e3014e1bc44ae4081802e021c07e80a50f65012601480870102027c04980f721920124114409d975a31d464184150139012603b808101ee021c27f86cb009203ac052809f0a4e3c6c3188f2d09ce001c098883b1a7a09346a38e0d15f2399424b41318d1e090a024c077010e020404f809301ee432405284ff1e361bcc29386cb0c620474796895d09ce012406e82fd1dbe210c40b813103e6174c2a5837d0c8632fc1318ccc826318c42e08e1c823b00a4114409d8fc6321a040c087010202741f5811d0e9e08847b881bf05ee094c635411d810200a4058c13d0451027603b86d109fe1b2c6af840d024e3bfa040c077010e03f405c84ff1e361bcc29386311e5a257405884e70102001c04e811d07ca3b1427588b4823b01dc27f8d5f081a2cd4093824c810301dc07e86d109fe1b2c267874f010209b477f8d5e8187372c64340a7843613ac45b402980ee021c27f86311e4a3d4c08e8e5114ea028c344830d061e040407e802900960c4c29386cb1e361b440988f0b0e3e045471285c10186029c7d8814f05e60492189c077010e3d4c79284ff0c6238fc03b80870d12028c08080291ca23d4c7928edd09fe0c4c861840920d20fa4103848105f20412189c3d50bb90c2e03b810101fe052c785809500ae149c20186971c3901ee03b8821135201ec07b82f7037e18b2178c0170451062600b88a3123e062445f42ed80ee13fc2cd8a631a0618a2175d0f511c507b603b84ff0b3607b216ac07702020f641eb87f6859f18c404380a504ed0b362468076858701dc0c186f315d1096e12d884d04b22152155c0770a4e16ac2d6849685373bb403b429192920554355823284ff29045228a5684fb3e1403b427b8202029473f425f838a40a459c425d812a2b14594424b9696320410e830b1a46320a0b9c009102904ee7ca8c5a807f3a2c01f41399fbe049e01682c2807f00fc6cd814a823f04e403b41158146181c3a74113843a2d2a084c7c110e60974445410795fa2c0410e8a4e815312ac00b80871e5225740548109048a252408388a912b6249419a8189118604f406388ef05d6244a084c4ab02122522063d021072e4314063814309221aa2054c0871e5212ac2568499129202a4084c087006a1c5438281088153005c4a4895d010e09144a0895b124a21847ad82131a0e14ac46d825f049623bc09380a91206044c09d87ff15aa244a084c0871e5212b424c81090e2a17c4103881f07a61962084c461002e09144a088a912b6240c08a80a8820f12b424c8e511ea6028c344810102260f546af82070de625044ad80a9884613744814041808201da04bc27f04f90106043850d00821e6c7208173012e26b2020c087023a341c29581b11c6a0d047ea8107015242d4872877505e201040df810918d5041e1a080870ffe14ac0c08107023e0d2471a830f023a09ec683850d03623b3414d8f7105210476051811d0d12040430380291359067e17c819e823f3644223811e8537102c20483e909023c4c3d4808a85230bc40a78b8b10c109ee862804d155e22743ea4117822e099c445426d89fe1902130c4010881061e0c38b68842f102c04341e983d231ca074c0e91989084e0c688c2809301244aa41fb89fe03640408079081d07e60fc8cb916ba0a7465b41f983f20aac14d8cc683f32d841288b6283a7074c65e4187830e32fa0f4cb4b053631d20e9cccb05362d9a0e8c657016e022a079c55701e6003c1d441ad84c20be20cfcc9d16ae0f046534187853633320bbc5031fa505d61bf84ad0fed055e75f86d50bbe34d20a4cbd9164a071c5ed4137999e2dac14d8cc0825f0f045b341218a4e35646c585b48237402415990830b7d00962b7857319790076000801d004a2d7207cceb1025e277c5e840f38ab20e241f640d599ce33141558b6e81a305d406f40bd8b3e3be2050cca7193a098c64f408387d61d3a036c0a10c62021c03b85310d0a01b425d85c30b760e242058e811042020c29886b702c2212c0cf903c8107314c425811a80db01dc04384ff00da14c42a0406d80ee129c00b80bd0a62021c34280d50d6e0584036808b088614dc1678f5a80db14c403b84a7002e1a147ea806d010609b47ad40bd80ee021c0bd90c51866088c86a86d101f1028603b808701a2) (q (ReplayFast.packedGroup 6 0x201207ec0a1094600340808033072a156c6f58d7d01fa03fc16180531f1e14dc0c48033032e09c207ec483214a155c0ab40a18142021c07e8e6500563f847cb810481fb435400680fd03fa12c47b8801a81fb00a46d280a0801b053c00b814f001a03f403f89250082084a07ec00d10c1028686a808a80ff005c7ad406380c62182022c0170f9500766788cd3094a2dba00dc2f7037e0282006c08702ba003407e80ff004e08ac0a78153206a028c178400d851e021c0a7815d001a0c4427181bb1486174c0808feb178602940d7844b0036005c0d6400d829e005c014800d010e057414782890de60b8409f82af03a60a5400e80f700961d441848361024e174c32785f50ff219a4114813d020e093c50284a900fd009612388ce803b0574161808705c204045a2828f02ba021c08080a5035e0b8414a813f055e18c414483ef029e022c32787e300390036147828902ba0b0c04383ef05c2053c09f800d045610a43a884e5014a06bc1a883fd011617043f18631055e0a5400ec045063203bc045800103d200740c3802503fe164c292872d0cb6197440481370e5e15dc0ce867e851f05740a782ee82d303fc07e80511d4d006e170801b00520e2c22684430896057416187510aaa14dc05282b3037639345438ad315e22aa40b4828f03fe269200dc38b05c2110c0ae8f9d00360b0c29b81650e9e040419380708443002c007801300e21aa20e9c13f17fe0fac18e416980020d7417c828918c20414327836f11b5055e0938394825f02a401440ef82ae04bc0e982211b3a02047ef80331f4205a407780ce82d32d9c0978ccb053a338a077c157025e074c1108d9d01023f7c019840d09c200dc5b38b050582088c5c88bd302d203bc424422186862d9c14e822119c50d0e0978cca8583062409c8101024e110c29b88148443053c0944157825e2d9c67484a5199504be1108157025e33a2110ce6d0b3e2d9c62d81c70b7e15ec000415782ae33a465e8d231b0e00241108fde82af2d9c65e821d19c6055c0a7822d9aa6078400041578fa2316c3e290d50e861b545de8bf319ea33cc11682c111de055c489432585f239345e742e183120a22083c107190509c62e0828903f6022c1a6833d096107ee04380c50686005c11482ff06920b844ae8343002e1bcc06281fb005a09b40518271064a0d3c4924129825225221acc2f91a3a0bda1abc0e705fd0d0e1a481fb02ce08841a1435399ce2dbc14e8cd286970d2c59f435182c610a429b434f91b6230c7e788ee869307ec080834d06920bfc01480e7024e052c40a80a304de08a21a6c13f010235f20fdc02903f607ac17f864f067e021a0fdc1fb068e0d2605b816705dd0d1e040808685130a24140801685130bfc140815d05fe0a24103813f010e2ffc114428981d60bfc067813f0961067e726819e82e710a4258410798ea098c63940f381e605cc6c340f384a2199c14086f3030610940b3813f020e1394079839309e2002414442519b3a0e3c24a83910aae299c0a541fb84a207ea1a2c0810816102432784d501610d0e1998494860f260c44542cb8f96095416542c58ac6186c16242b982ce136c2668f630b9a123c18380b084a30ae465d825119910ae60fd8bd5023232da144c13f0572041c005828882cb02040b28d2e84bb21bc12e41fb9972331c1318ce080ef07ec03b4121824201da0bac17500ed05de0bb8076818f031c03b40a9815201da16bc2d700ed0ae615c807681b3036403b42e185c201da02ec05d00ed021604280768433086403b4135826a01da0a9c15300ed0cfe40f807684e309c403b417b82f601da00dc01b00ed0cf678d807686771fdc03b424d849a01da103c20700ed09e613c807683d707ac03b4225844a01da05dc0bb00ed00d601a8076816702cc03b4339a1ca01da19ace8300ed0cce785807686631b2c03b432f962a01da196cc3100ed0cae61280768653235c03b4321961a01da189c3a300ed0c3621e807686173a8403b42fda18a01da023c04700ed0bce4138076859f2a5403b42bb9e5a01da157c2bb00ed0a3672080768517391403b42859e5201da140ce8f00ed09de71f807684db3b7403b42558fb201da111c7d500ed08863688076843736bc03b42019abe01da0c4c53b00ed053e2538076827f13f403b41318e2a01da08ec52900ed03ae295807681cf1c6c03b40cf8a8a01da05bc54100ed02c629f8076814f14f403b409b8a0601da040c4ff00ed00a6014895480fb1bf404d407b850202dc07f406d9c9a0be409240659e2a01da030c0770b4e13fc7c9828b0ac501262cf8e6d056e090a014c077010e18c401480490202018409f801700ca01b4167807b190e184411082ea80f701dc17688d707a63c2a036c02900c204f403b8087027e0bc2032c077010e018409f8017005202c403b808700920404032808b08063874185806104fa04fc00b80ff0c620b3c46b8db115b22b6c29b8c4508624314100406580ee021c030813f009203fc073807700c2021c024813f01fe02dc70e8057002e040405280290c620eb40f98f51016201dc0438061027e005c0248101059e030a030c077010e0124080809f01fe13fc16180610a4e3c2c032805708f61cf47c78d8709ca01f470e4065810e018416180490c62170403b85270202027c07f86310116093420183fb0aae) (ReplayFast.packedGroup 6 0xbe40118691002a318c02b82c701d604043e5405785ee043c08584f70359014602c803b00a202a404a405184020f3c0f5403b80720164055803b079e0ccc000805d174500ee01d8059022602ac028803900ae0814395825b1651015e01d806f022602ac0288059012a0e0420186530c36298412e403b80de02ac02c80810126027c02b809506fe0e041fd803b014d015e02c806f022602ac01c81af05ee0be4139800d078e08140ac872b0d22027c049808101fe01ec19a80570aa6105c0e880df0ca641040c483fd1b3101be055803900b204ac0378059015600e409580d181a20a1a095c3cb079e009c014812a8233053c05780e70b4a1dac317411380b20c0c00b40d38102034a055c0590792167c04080ab01a7158c68185e30b79034602e833281570f341e480998aea0342028c059013201442cf85e9079a0342028c0a50156014444e40d19cf20cca055c0990072016404a806f840a01ba011c27f00462acc0e38ace8133054401c8059079202040558099078e0e041fd803b00df1cac143403b82ce40341cf8fb91e7500e602c80810042034c1c18ac502260fec04c803902ce0e7c79d403981a62b14089820b014a100c02c80d100de00e40028b810b0e0e0c1c083c702a200ec010811900ee154c538814901020bdc13b8df50c3615420a4c14705622bcc11280dc823302942d283a104ea02041378dfb04862614538411381a62b1402c838102320e8408941198102158c2f48df28227034c02c80d100de0e0c1e38f8f065e2b1414b8b8081a70164068806f0226155c1d081190ba606ec06980951bfe0a5c81440d38aae0e8408c8215079e04040694119881600c455e81ab1d6a06a2089c0590166034403780810ac6160473c80b7079e08141d6855302261cac57985810816084408c411380b20204068806f0166158c2c0840b1cf202dc1028553075a0f3c1088a610226046683c82a301fe0a6c85141138b02102c05980a503420be40a381e514e218a470e83068167020405940d18102167c1e4857b0ac602ce1f48d03042a0802037c05900de0f3c102872b167101be19981eb00ba2ce416b8051079602cc83040599cda06e402c90a100de2ce203bc563163206a2037c059214206e4089806f00620404004807720ca0bf486a811880ef39b40f2845b029101be02c90a10372044c73680d100de01dc0f28af30291051e073817c80ef39b415b80571a9a375c2ab8d4103560a5c03b406f80b201bc0688113034a06a479e82a30aae0c2c1d490a3081503468508ef718523be2037c059214200840dc81131cda01bc0fd80fd020a059c23d81651672067c17b8f7101a101be02c81b91cda01bc59c805900de06e40898147020a02520a3c16700b2008417b82f90382121c0a681650f9628bc0a341c180b201bc0dc8113012a39b43a183588293154453840598372052402c8169a1aa1d0c7368359038903460b482b700ae034202cc113037201640b381c10626039c01441c1837239b403982868293044c0dc811983f601cc04a40599cda1fcc75f85df020a252402c8b71029211a408c821d16bd06e62cf85bf0af60d8c7368a5882273a940a88e6d03a6354c0068113037207020e9ce6d02a20a1a08bc239022d070662c81cd21f506e608981e721f5044e0898c8282a301440a8401982c6006440c81b882b305640004151879605420d7c1af166200040ee81df169d06be00081af16b2076c5a441af83b240aa0cec3dd03f1044e0898c80833702047dc83ad0ac600441f48fc282932dc40a4846916ee319c0e38c40830f10c40b241718aa205c205fc699017e1bd418341738856109c258415b82ce3bd209fc42d02e502ee05d87ca81e70254079814a81f30f6419940d7896207ea034c0d71c9a0404034819b033a0be40a7808712ba02a40cb833b1f4217c4164817520f2144c1e582450d0204fc7aa80f8827f021c16480811c9a252453a87b511860c8c0ad823306b604fc3438f11108e1ce41b3825911b5035e0cd87cb051a088c6a5830f010e02a40cb8fa105fe07ac3258db70d020af46b5904701ae09040c3419d82ce065a0cdc0eb032f021c0548332830f15445e0415d882a2eca0a7c285010d04fe47b819b119d04de7c382c480b32dc402c821d029102be0738656814f040407f8c0700ae02ba050c535169607846414063886214da02ccb23164204645924055825e0bfa021c05501ad00ce02c80a1094600340198d530085016607e806280872d94000828703be0b445ab4033820a00cc01bc347067900ce082847d02ce0b0c01980fd0142128c0068d53014e00dc1c8862b1dfe0e540b28f7b00861ed412b82b3027e095402c8d2b05960a0a02cc0fd014200346a982990516053c12b82b28087029c17b80e7057620ec02c4037814e0414161803301fa0284251800d1aa6002c72e81611cea057401b82f703ca0b3c6e2804304ea222c43981c114f500de020803702ce04dc09f829904aa37140a7415d87f2308a0a7c681110a0a94676413f837e0c945c584de826f058401b8d530b060acc156838d07f2087c09b81bf1716080c439413785320cdc5a04105801a12c202ccdc504e900ce07e80a1001a0d340198d7d1e920fec1ca855b1bd60b0c02c81050a6e03ac0aa410582c2055202cc00d1aa639d418b831101da3e3c15a805905ea))) (q (q (ReplayFast.packedGroup 6 0xc5a5401189c6017c19f400b8006001c17c82f70b2209cc39880130116002c2058e7f14b1002e00382f905ee000c2c882730e62004c04582e70aea014400581011b8a222c439885500fa2572005c003002609f40ce800705ee0be4139808b0aea1df41728deb105620a42c8808107fa139407580290071001e00a80070006004c008800b003e06dc0da8019004a00b2005c0030026002c2d381b5003200b40058025821a00940ec8000805b022c39d81ae804b00040ee8c6a803f2ce42c68f59047e15ec2ce88b88023000c0e580070006004c13e801f103a043455a801100120094726823a804b09cc804908f068204b200fc01f000625540f18124803f000c009827d07c2002c7558329040a1f4c2b28dd500c2004404580e500c5005600180150396078c5a5810d14bd00560018b5680172ce46d0858c800f00a40df803b18d5000e0408007001601cc80f80030ed20cc40a9817e801700a4040800704de03ac001801303fa002c11581051ee2032c0388819005a102c03d801a801707f404082af04de031c1ec83d51b360bdc0c781c5016637fc84685571c6d001e0128015003e019c00380030016272c06f804d02ea181c1ea83570451002e0128015000e007c0058003005e1a6c114401f8006009400a800700161da40178949203e03c4009801f00960f541bf81710a9e194c20181350f95012e0038025002a002c00980a907b5007e32b850702fa379c00f402f815e039c6f381470a0e007e6ff8fe0801701bc0154007804a000c009804b000e2554014901f002a0f6c1bf8081016e0ca4022813508063872003c0290006020400380cf023a00940258769002a0f5473c82070402085401385e7002e045c3e5800b034607240e282a7017d001e01780250052003480f84310096001c00b8e1d003e062480f800d01021f2c09a83fd162e1392003c0250052407c078804b000602047558de701ba0aec00381c50f96341c6ff402f804a00a40c4800d203e10c407880030ed2012c009808111160c1c70080270bce28e402b8eab1f06037415d826b005d015e5dd8bad039e185c5d2404d8106080200ac1050029012e2e0806f07b20cec02583d90006009400989cb0efa00a480f894901e205c2025c3d900de0262012c08102ce009405b402b8b6e16e40694025804a16c40b380030026020400683d900e617043568e1b0432033c11087e30c9e1d3c01389cb0d1e02741278227000204ec0ff89a2804b00ac102804b0006003403981150026013414286ad009e041c127802505d5013e0b787451bb501360148072809700ac1028073043200a2015c167066500560fd8072800f153c1ac4003800600ac09e800705f239441144003800600ac0258737158a032409e8007005a004c02b81c5009e01c400a83d50702186c3298f870b5606dc0df804d02aa08cc4a4404d885a0482025c0290057000c016801300e6179c0358ff307aa0e04121804d0c36188c1818949011a0b72003c003005a004c02b8007008601cc2f3806b1fe60f541c0802b15e6090c02681a90c460234249800103b607dc4208886800f001c021c0850051001e001802d002601cc2f3806b1fe60f541c0802b04860134311808d0926025c4a440038026015c00383db040a005c001402b81ce1daa001c02b000e004c02b83db040a02040018e790816009c4e5889d03ca179c121805b005e0b642a780ce805f0bdc0df8c6b01ea216c5f340038056004c02b8003005e012c8308fe0805f004c02b8003047a07bc8468fe080170be412f4003803e00ac027889d04021354005802f05f23934001830f15c617b42fc810918d5000e003801300ae0f6c015804f05f2081444e820109c213547e887cb030a01b4831810300061982017c04f0552418401782b3055a15f4571402f8bce28bc17b82d1030a1f2a005c02b009e227410084d50bce002c1549061003e001c009805707b608140068043125608d4036802f21960bda017c4e1056615f42e4873f0cfa16ac31281bf036604940178cac80db01b403489548057001c0098057025e0f6a003c01300ae01cc11581fb01fa0414003804f1032080426d82ab033200a2003c07303f604140b3813d0026015c07e822b01023f8401580710c6e08bc7518a7504ca0b5c26d8497019e3834003822880af015c037c3d7031601cc02cc00d03f5015e02b806f00b2024c12185a10245024e04089cb0816080426a80f900f7033c32785c080df02042ba8e790816272c037804f048601ec3f180ce80f701342ba833f1cf20f642dc82f300ce0ae43ed89490212025a037c02701f201c202bc05703de01bc2ba8d0b1a6642e482e406f80b22c641bc8d4080b3186c31181ec80af00ac2bd80b30ac6166c2d0824313963fcc02582d500e1014608e8fc8807703d44458267110500e6121823f062a07d469590408027016402b83c702a200ec00980510072034202ecf7d05ed015e02c803b0026014401c805706760f3c143405786061caa028c59f079220a420540138076016400983c9079a0d12009c03b00b201441c08023073a16b400940238102158c1f4813280270164028815100721a441bf83810076004c7d08c2b0335004e02c811900a2054401c8b2700461a441bf838100760f1c190867d07063e1c2d483a100ae004c21882c701d613441ac4057964e) (ReplayFast.packedGroup 6 0x26c1368fd305c6028c034401d860a000200dc001060a005c0008067003600a2004c00100d2393417c80f70011006e3298001000a021c09783db0806002c034401982ee0056002822880270404000814b012a15c4395857f04990046000830501fe040402980011eda100c0434005810e0014062400f825e0d5a005c17704510016097800183f6002c2e0800d0026000470d86ad010d00060fd800b0b820054009800501ee0064000802700e2003c073864f045600340088295032a041400d801d1fee02d408d82f70d3a000a00ec00b0b820054009800501ee064400c401b84da3fdc75640198002039c32682f91c9a0022002c00b0b82004c000864f000a085a009c101010e002c0528e7f14b216840094015817a002e0fd8033020a00140088015001600a404380e700323be400d800302e6413a00cc0870abe000a00ac029000a022c07f8dd7020207ec32980af042a05a2002c08703f600140b98002800b07ec16180150022049c0028059096200a4142804f0ea20fec29b826106363f8a00ac011024e0b0c002810101fe152c01482850ca6005429b81630c6e39dc0014015800a04042a580290ca60a1407f812703f6110c09f81570c6e4132008c1fb02ce0b8406b400583f6003409c4001800a0002004cc9f02ba32aa000c0090052000404382850489002e00480290002196404380810be20abc12240098052015417f82890962086404340058112015419e800480030bfc097800100163312000c0090002120c002400199a6322c004826319e230d40008011195e03040e18c5e80230024669826319e230d400081d71915002600480370009002e002816705020c4c24a400980e600242d8801d00162dbc1e08cc5045a0a041d2400b801216c400e85ad16de075462f40098016060c5898cf1002a021c0048cd30032007c2af8010803f00243d0812902ce0a040a08021092d00662bc880c802b06e407440138006156c2df400b86a603540058ce719e208745b7400b9a46059c14080b101023672004cd871a4600241408fde800f21cc4ae8855109e15440b540058512035a001c0130006002c00a801f003209f40ce814b0af20e0c011800501c20f842de881d000e43cc2c882f700560094562800103e200b401c815e805b0bdc07583592002050c0a68186804b02046a0826f01c2036c07180ad1c050016002801f0051001601180190006002c009819d0706052c2bc801f002a222c012860d07c2207416d8007005631345a88c9b038e1c7c0008ac500ea0012015c1171a820422012c88f0047000c00580130032052c0ce8579003e005408e83e10b7a001c2ae805c8033007c00c4021a12a1e8a00fc00b010202dc0058015003e07ec07587cb0016007c001801502ce092c0fd8d0704b5007e005808104de000c0058013029616dc0ce857900460fec09b85631f0e0e0c195808106620bfc353864d093e01dc18a801f14b2052c060903b01fe05c44a4401f8b1a3e2401f4015802e0c0c00a800b002e059c2e080e705e500662e080158006002c009814a8017004c001800b011600441028017003e0044010800705f2006400a80ba803f0044010800705ee0be413980030016007c00c8015070203b4405803d05420a1c34582d10e9a1a542e780030016007c0328e9f004a1dfc2c7808e804b1c7c0bc87ca804302a4008401f8042056200cc0eb0006002c0098011178a003404080cf0032001c58b82f7066a06046f58164803303ac0b080110702000c0058013178a003400c85f5158a05641638deb0301006600580030102194c30d801916720bdc19c86410669006649585a7037a05fa00ac12f0023002c00680031aa60284000400b80160094082821900160094008816d0b42005400f4011801600940828167002a000c00981e914b2083c7c38af900220bdc16980c1092d004652f8208801700a42e082310032001c17b80150006002c008883112aa007c169820f1052024200fc00314b100462e082310032001c17b82f9002a000c0288575067e0fac52c811d0d6e0b4c06086f105da08dc74081b50eca1f2a005c5c10032001c17c82f704620044343801f023a1bc4176800b036a03047fe81810f95007e2e082050032252400380150006004c00f800114b207640608bdf08de31d200fc8310b82006400382f904620044001801f05f62074005811702be2d4200fc71f011e2dba00cc5c1040a005a00ac01f003215ec0158dd5021a08c400f8003042a00b4080820107d6000c00a8d4101b2038c445825310ed00b610a802b021a007c0168109002900b600181008057007c0018081004a03bc082864f0679007e2e9857b0006004c01582310b8204346ea89550816081400f8e7f0022082c00b800700160924061402b8af6003401281051aa620342df816708160cfc57c859b006239fc1f584970caa3dec356820b161e039c3e5402587a600aa00fc57b0c6218d40868dd516d2073462e4019800603bc1e9802b0816043473f80a5002a25541348860802b25540dd8631002a007c00c8c84803f000c59c85c1040a005c0034019842a16040018591002600f400c81a7158a2b3414f8c37011617044148205040207cc023800b05ee3b3c7e6827b008900662fd8c83105617041028017041a0064047871f1915006610d8248802b00540ea8c46802b)) (q (ReplayFast.packedGroup 4 0x2e00080050072002a004c00100221f2c000800f020a059c006807303023dc401982f7037e08246ce909501022e2c00480ce801f04140b384830302003a005c005065a002a008c041001f38cc003400b85ee06fc1484005800a002c0fe8086801724940038193000a01044544009800204c40398041001a041424180331ee2051417b81bf04120afc6f78d530235001e0008860800b0d1c00280e7067a005a002c0010f96026c1578005006a021a002c005131e00041098868800b00140038001048a2574180825b11c60ba44674007800206341228301000d00162a88001800200140048029010e04bc00582ff0c960cbc051822880130024005c001001e00a2004c00901fe040403c80050016037c04380fb0451002e000812f0086002407f80cd00160064008400b8036002c00480ff062a08d408882df1ada021c00a814a802300440f5800b0086002407f80cd0202000411f81b70052021c32985b9052604dc354873701460d2a008c2ff0036002c00480ff0022044411f80130b42288a00dc04305f2010c00480ff019a0062005c00b0086002407f902705ee021c00ac27b0b19002e0048101000200a43298657010e04bc18f40098052000400a83d100aa019c00280e70016002200ac00100ce015400d801d075a00a409880e7002a) (ReplayFast.packedGroup 3 0x2000c002800702f6021a002c003000a0002001c08900021bcc0014005800a17ca003c0051b69000e00480ce800300040018e19000d000e00380010426047c49240018002010400540018002001400481e5017206c40b0807f12aa021c7b88081060605ec48982c312ba0d5476283e509ca10ac001400b9c0e001a004c167002e000407590c0800b00140738d0f000a039c1b68009010e42c434080030d3a005a004c00501ce003417f4005800200443e580eb032e00040048073000a002c0a580f302b60cca005c00100120bfc13c8073000a1934024819d02da16742d082cd001603ac186833304a1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26020 : (runProg 6 (evenMask 217) (s26020,get4 s26020 0) p26020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h76 h80 h84 h88 h95 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u20 := (R (R (R (R (R Z4949 u12 12) u60 60) u76 76) u84 84) u124 124)
  have u39 := (R (R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103) u124 124)
  have good : Claims4 f s26020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1111,(R (R Z5744 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1968,Z7490,Z1968,Z1968⟩,Z2783⟩,⟨⟨(R u65 Z233 65),Z4855,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,Z6156,Z1307,Z1307⟩,⟨Z2223,(R (R (R Z7660 u40 40) u88 88) u104 104),Z2223,Z2223⟩,(R Z2995 u124 124)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4987 u12 12) u76 76),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1473 29),(R (R Z6606 u40 40) u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),Z7832,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3278⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z5224,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1750,(R (R Z6951 u40 40) u104 104),Z1750,Z1750⟩,(R u113 Z2555 113),Z3566⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1147 u88 88),(R (R Z5847 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,Z7515,Z2083,Z2083⟩,Z2822⟩,⟨⟨Z287,(R (R Z4914 u12 12) u76 76),Z287,Z287⟩,⟨Z1345,Z6278,Z1345,Z1345⟩,⟨(R Z2264 u12 12),Z7698,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3043⟩,⟨⟨Z495,(R (R Z5007 u12 12) u76 76),Z495,Z495⟩,⟨(R (R u93 Z1499 93) u95 95),Z6769,(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,(R u45 (R u39 Z2396 39) 45),(R Z3313 u124 124)⟩,⟨⟨Z927,(R (R Z5311 u60 60) u124 124),Z927,Z927⟩,⟨Z1801,(R (R Z7087 u40 40) u104 104),Z1801,Z1801⟩,(R u113 Z2605 113),Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1198 u88 88) u95 95),Z5976,(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨Z2159,Z7555,Z2159,Z2159⟩,Z2858⟩,⟨⟨(R u39 Z315 39),(R (R Z4933 u12 12) u76 76),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1380,Z6410,Z1380,Z1380⟩,⟨(R u45 Z2305 45),(R (R Z7745 u40 40) u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3179⟩,⟨⟨Z538,(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124),Z538,Z538⟩,⟨(R u93 Z1532 93),Z6812,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R Z2483 u80 80) u104 104),Z3353⟩,⟨⟨(R Z988 u81 81),(R (R Z5503 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1834,(R (R Z7149 u40 40) u104 104),Z1834,Z1834⟩,(R (R Z2679 u84 84) u124 124),Z3684⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4748 u12 12) u60 60) u76 76) u124 124),Z141,Z141⟩,⟨Z1216,Z6030,Z1216,Z1216⟩,⟨Z2189,Z7612,Z2189,Z2189⟩,(R u113 Z2928 113)⟩,⟨⟨Z353,(R (R Z4967 u12 12) u76 76),Z353,Z353⟩,⟨(R Z1409 u95 95),(R Z6478 u88 88),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2325 109),(R (R Z7797 u40 40) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3235⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5070 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u16 Z1623 16),(R (R Z6848 u40 40) u104 104),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u113 Z2515 113),Z3496⟩,⟨⟨(R u20 Z1005 20),Z5621,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1869 u104 104),(R Z7336 u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2762,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1120,(R (R Z5758 u60 60) u124 124),Z1120,Z1120⟩,⟨(R Z1972 u104 104),Z7496,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2787⟩,⟨⟨Z263,(R (R Z4895 u60 60) u124 124),Z263,Z263⟩,⟨Z1321,Z6192,Z1321,Z1321⟩,⟨Z2231,(R (R (R Z7665 u40 40) u88 88) u104 104),Z2231,Z2231⟩,Z3011⟩,⟨⟨(R u65 Z440 65),(R (R Z4991 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1481 29),(R (R Z6614 u40 40) u104 104),(R u29 Z1481 29),(R u29 Z1481 29)⟩,(R u109 Z2362 109),Z3292⟩,⟨⟨(R u16 Z780 16),Z5234,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1755,(R Z6981 u88 88),Z1755,Z1755⟩,Z2575,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1155,(R (R Z5861 u60 60) u124 124),Z1155,Z1155⟩,⟨(R u109 Z2116 109),(R (R Z7523 u40 40) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2836 u103 103)⟩,⟨⟨Z291,(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124),Z291,Z291⟩,⟨Z1352,Z6358,Z1352,Z1352⟩,⟨Z2270,(R (R Z7707 u40 40) u104 104),Z2270,Z2270⟩,(R Z3047 u124 124)⟩,⟨⟨Z505,(R (R Z5011 u12 12) u76 76),Z505,Z505⟩,⟨(R u29 Z1504 29),(R Z6794 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u109 Z2411 109),Z3318⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5439,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7100,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u113 Z2615 113),Z3647⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4733 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1203,(R Z5984 u88 88),Z1203,Z1203⟩,⟨Z2175,(R Z7571 u88 88),Z2175,Z2175⟩,Z2867⟩,⟨⟨Z329,(R (R Z4952 u12 12) u76 76),Z329,Z329⟩,⟨Z1386,(R (R Z6420 u40 40) u104 104),Z1386,Z1386⟩,⟨(R u109 Z2313 109),(R (R Z7770 u40 40) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3183⟩,⟨⟨Z555,(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124),Z555,Z555⟩,⟨(R u93 Z1536 93),(R Z6818 u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R (R Z2487 u80 80) u104 104),Z3385⟩,⟨⟨(R u20 Z993 20),Z5508,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1847,Z7157,Z1847,Z1847⟩,(R u113 Z2713 113),Z3718⟩⟩,⟨⟨⟨Z180,(R (R Z4781 u60 60) u124 124),Z180,Z180⟩,⟨(R u20 Z1220 20),(R (R Z6070 u40 40) u104 104),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2199,Z7622,Z2199,Z2199⟩,Z2946⟩,⟨⟨(R u16 Z358 16),(R (R Z4972 u12 12) u76 76),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1414,(R (R Z6504 u40 40) u104 104),Z1414,Z1414⟩,⟨(R u45 Z2330 45),(R (R Z7803 u40 40) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3258⟩,⟨⟨(R u16 Z682 16),(R (R Z5145 u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1645,(R (R Z6859 u40 40) u104 104),Z1645,Z1645⟩,(R u49 Z2524 49),Z3505⟩,⟨⟨(R u20 Z1009 20),(R (R Z5647 u60 60) u124 124),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 Z1905 109),Z7346,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2770,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1138,Z5800,Z1138,Z1138⟩,⟨(R Z1976 u104 104),(R (R (R Z7504 u40 40) u88 88) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u39 Z2797 39)⟩,⟨⟨Z276,(R (R Z4904 u12 12) u76 76),Z276,Z276⟩,⟨Z1328,Z6224,Z1328,Z1328⟩,⟨Z2238,(R Z7669 u88 88),Z2238,Z2238⟩,(R Z3022 u60 60)⟩,⟨⟨Z455,(R (R Z4998 u12 12) u76 76),Z455,Z455⟩,⟨(R u93 Z1487 93),(R (R Z6624 u40 40) u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2381,Z3299⟩,⟨⟨(R u16 Z787 16),(R (R Z5274 u60 60) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1760 u97 97),(R (R Z7011 u40 40) u104 104),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2579 49),Z3596⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1172,(R (R Z5869 u60 60) u124 124),Z1172,Z1172⟩,⟨(R Z2133 u97 97),(R (R Z7540 u40 40) u104 104),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2840⟩,⟨⟨Z296,(R (R Z4923 u12 12) u76 76),Z296,Z296⟩,⟨Z1356,Z6378,Z1356,Z1356⟩,⟨(R (R Z2292 u76 76) u124 124),Z7716,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z509 u76 76),(R (R Z5023 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1508 29),Z6800,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2424 109),Z3331⟩,⟨⟨(R u20 Z941 20),(R (R Z5461 u60 60) u124 124),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1820,(R Z7112 u88 88),Z1820,Z1820⟩,Z2628,Z3671⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4738 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1207 20),(R (R Z6000 u40 40) u104 104),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2181,(R Z7577 u88 88),Z2181,Z2181⟩,(R Z2887 u104 104)⟩,⟨⟨Z340,(R (R Z4957 u12 12) u76 76),Z340,Z340⟩,⟨Z1394,Z6434,Z1394,Z1394⟩,⟨(R u109 Z2317 109),(R (R Z7774 u40 40) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3207⟩,⟨⟨(R Z559 u76 76),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1557 29),(R Z6825 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2496 49),Z3427⟩,⟨⟨(R u20 Z997 20),(R (R Z5539 u60 60) u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1854,Z7245,Z1854,Z1854⟩,Z2731,Z3725⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4802,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u29 Z1255 29),Z6106,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2210,(R Z7638 u88 88),Z2210,Z2210⟩,Z2979⟩,⟨⟨Z365,(R (R Z4977 u12 12) u76 76),Z365,Z365⟩,⟨(R (R Z1460 u76 76) u84 84),Z6522,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2334 45),(R (R Z7807 u40 40) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3263 u95 95)⟩,⟨⟨(R Z719 u80 80),(R (R Z5180 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u95 95),Z6863,(R (R (R Z1656 u80 80) u88 88) u95 95),(R (R (R Z1656 u80 80) u88 88) u95 95)⟩,(R u49 Z2530 49),Z3531⟩,⟨⟨(R u93 Z1076 93),Z5652,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R (R Z7370 u40 40) u104 104),Z1943,Z1943⟩,Z2774,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1143 u88 88),(R (R Z5814 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u39 Z1999 39) u40 40),(R Z7509 u88 88),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,Z2815⟩,⟨⟨Z283,(R (R Z4909 u12 12) u76 76),Z283,Z283⟩,⟨Z1336,Z6258,Z1336,Z1336⟩,⟨Z2242,(R Z7681 u88 88),Z2242,Z2242⟩,Z3037⟩,⟨⟨(R Z483 u12 12),(R (R Z5002 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1495 93),Z6735,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 Z2385 45),Z3306⟩,⟨⟨(R u16 Z797 16),(R (R Z5300 u60 60) u124 124),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u39 Z1770 39),Z7059,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2591 49),Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1190,Z5954,Z1190,Z1190⟩,⟨Z2150,(R (R Z7544 u40 40) u104 104),Z2150,Z2150⟩,Z2847⟩,⟨⟨Z300,(R (R Z4927 u12 12) u76 76),Z300,Z300⟩,⟨Z1360,(R Z6402 u88 88),Z1360,Z1360⟩,⟨(R u45 Z2299 45),(R (R Z7741 u40 40) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z531,(R (R Z5028 u12 12) u76 76),Z531,Z531⟩,⟨(R u93 Z1528 93),(R Z6806 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2456 u40 40),Z3339⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5491 u60 60) u124 124),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1827,Z7143,Z1827,Z1827⟩,Z2666,Z3679⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4744 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1212 20),Z6012,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2185,(R (R Z7606 u40 40) u104 104),Z2185,Z2185⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R Z349 u103 103),(R (R Z4962 u12 12) u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1401,(R (R (R Z6462 u40 40) u88 88) u104 104),Z1401,Z1401⟩,⟨(R u109 Z2321 109),Z7785,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3216⟩,⟨⟨(R Z563 u76 76),(R (R Z5053 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1568 29),Z6833,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2507 113),Z3456⟩,⟨⟨(R u20 Z1001 20),Z5576,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1864,Z7314,Z1864,Z1864⟩,Z2750,Z3733⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4824,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R (R Z6138 u40 40) u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2214,(R Z7654 u88 88),Z2214,Z2214⟩,Z2991⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4982 u12 12) u76 76),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z6570 u40 40) u104 104),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2338 45),(R (R Z7813 u40 40) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3268⟩,⟨⟨Z724,(R (R Z5191 u60 60) u124 124),Z724,Z724⟩,⟨(R Z1735 u33 33),Z6873,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2551 113),Z3542⟩,⟨⟨(R Z1091 u81 81),(R (R Z5702 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1956,Z7378,Z1956,Z1956⟩,Z2779,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,(R (R Z5747 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1969,(R (R Z7493 u40 40) u104 104),Z1969,Z1969⟩,Z2784⟩,⟨⟨Z244,(R (R Z4856 u60 60) u124 124),Z244,Z244⟩,⟨Z1315,Z6180,Z1315,Z1315⟩,⟨Z2224,(R (R (R Z7661 u40 40) u88 88) u104 104),Z2224,Z2224⟩,(R Z2996 u124 124)⟩,⟨⟨Z406,(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124),Z406,Z406⟩,⟨(R u29 Z1474 29),(R (R Z6608 u40 40) u104 104),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2359 109),Z3279⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z5231,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1751,Z6970,Z1751,Z1751⟩,(R u113 Z2556 113),Z3568⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3856,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,(R (R Z5851 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u45 Z2084 45),Z7516,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2828⟩,⟨⟨Z288,(R (R Z4915 u12 12) u76 76),Z288,Z288⟩,⟨Z1347,Z6350,Z1347,Z1347⟩,⟨(R (R Z2266 u12 12) u60 60),Z7703,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3044⟩,⟨⟨Z502,(R (R Z5008 u12 12) u76 76),Z502,Z502⟩,⟨Z1500,Z6772,Z1500,Z1500⟩,(R u45 (R u39 Z2397 39) 45),Z3314⟩,⟨⟨Z929,Z5420,Z929,Z929⟩,⟨Z1811,(R Z7095 u88 88),Z1811,Z1811⟩,(R u113 Z2612 113),Z3642⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3884,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1199 u88 88) u95 95),Z5978,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2164,Z7556,Z2164,Z2164⟩,(R Z2861 u40 40)⟩,⟨⟨(R u39 Z320 39),(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1383,Z6412,Z1383,Z1383⟩,⟨(R u45 Z2309 45),(R (R Z7746 u40 40) u104 104),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3180⟩,⟨⟨Z550,(R (R Z5040 u12 12) u76 76),Z550,Z550⟩,⟨(R u93 Z1533 93),Z6813,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R Z2484 u80 80),Z3359⟩,⟨⟨(R u20 Z990 20),Z5505,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1838,(R (R Z7150 u40 40) u104 104),Z1838,Z1838⟩,(R (R Z2680 u84 84) u124 124),Z3688⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4749 u12 12) u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1217,Z6046,Z1217,Z1217⟩,⟨Z2191,Z7614,Z2191,Z2191⟩,(R u113 Z2933 113)⟩,⟨⟨Z354,(R (R Z4968 u12 12) u76 76),Z354,Z354⟩,⟨(R Z1411 u95 95),(R Z6484 u88 88),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2326 109),(R (R Z7798 u40 40) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3237⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5089,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1624,(R (R Z6856 u40 40) u104 104),Z1624,Z1624⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3500⟩,⟨⟨(R u20 Z1006 20),Z5623,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1870 u104 104),(R Z7341 u88 88),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2763,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3821,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1127,(R (R Z5786 u60 60) u124 124),Z1127,Z1127⟩,⟨(R Z1973 u104 104),Z7498,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2789⟩,⟨⟨Z267,(R (R Z4898 u60 60) u124 124),Z267,Z267⟩,⟨Z1322,Z6194,Z1322,Z1322⟩,⟨Z2235,(R (R (R Z7666 u40 40) u88 88) u104 104),Z2235,Z2235⟩,Z3012⟩,⟨⟨(R u65 Z441 65),(R (R Z4992 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1483 29),(R (R Z6616 u40 40) u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2363 109),Z3293⟩,⟨⟨(R u16 Z781 16),(R (R Z5244 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1756,(R (R Z6984 u40 40) u104 104),Z1756,Z1756⟩,(R u49 Z2576 49),Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1158,(R (R Z5863 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u109 Z2121 109),(R (R Z7531 u40 40) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2837 u103 103)⟩,⟨⟨Z292,(R (R Z4919 u12 12) u76 76),Z292,Z292⟩,⟨Z1353,Z6360,Z1353,Z1353⟩,⟨Z2273,(R (R Z7708 u40 40) u104 104),Z2273,Z2273⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z506 u76 76),(R (R Z5014 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1505 29),Z6795,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2412 109),Z3319⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5440 u60 60) u124 124),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1815 u97 97),Z7101,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2616 113),Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4734 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1204,Z5986,Z1204,Z1204⟩,⟨Z2176,(R Z7572 u88 88),Z2176,Z2176⟩,Z2868⟩,⟨⟨Z331,(R (R Z4953 u12 12) u76 76),Z331,Z331⟩,⟨Z1388,Z6422,Z1388,Z1388⟩,⟨(R u109 Z2314 109),(R (R Z7771 u40 40) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3195⟩,⟨⟨Z556,(R (R Z5045 u12 12) u76 76),Z556,Z556⟩,⟨Z1552,(R (R (R Z6821 u40 40) u88 88) u104 104),Z1552,Z1552⟩,(R u49 Z2490 49),Z3413⟩,⟨⟨(R u20 Z994 20),Z5526,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1848,(R (R Z7207 u40 40) u104 104),Z1848,Z1848⟩,(R u113 Z2714 113),Z3719⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4782,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1221,(R (R Z6072 u40 40) u104 104),Z1221,Z1221⟩,⟨Z2203,(R (R (R Z7635 u40 40) u88 88) u104 104),Z2203,Z2203⟩,Z2965⟩,⟨⟨Z359,(R (R Z4973 u12 12) u76 76),Z359,Z359⟩,⟨(R u20 Z1418 20),Z6510,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2331 45),(R (R Z7804 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3259 u95 95)⟩,⟨⟨Z696,(R (R Z5154 u60 60) u124 124),Z696,Z696⟩,⟨(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R Z6860 u40 40) u104 104),(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R (R Z1653 u80 80) u88 88) u95 95)⟩,(R u49 Z2525 49),Z3506⟩,⟨⟨Z1042,Z5648,Z1042,Z1042⟩,⟨(R u109 Z1906 109),Z7351,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2771,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1139,(R (R Z5804 u60 60) u124 124),Z1139,Z1139⟩,⟨(R u39 Z1989 39),(R Z7505 u88 88),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u39 Z2801 39)⟩,⟨⟨Z277,(R (R Z4906 u12 12) u76 76),Z277,Z277⟩,⟨Z1330,Z6231,Z1330,Z1330⟩,⟨Z2239,(R Z7671 u88 88),Z2239,Z2239⟩,(R Z3023 u60 60)⟩,⟨⟨Z459,(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124),Z459,Z459⟩,⟨(R u93 Z1488 93),(R (R Z6626 u40 40) u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2382,Z3300⟩,⟨⟨(R u16 Z791 16),(R (R Z5282 u60 60) u124 124),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1761 u97 97),(R (R Z7014 u40 40) u104 104),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2586 49),Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1174,(R (R Z5870 u60 60) u124 124),Z1174,Z1174⟩,⟨Z2136,(R (R Z7541 u40 40) u104 104),Z2136,Z2136⟩,Z2841⟩,⟨⟨Z297,(R (R Z4924 u12 12) u76 76),Z297,Z297⟩,⟨Z1357,Z6380,Z1357,Z1357⟩,⟨(R (R Z2293 u76 76) u124 124),Z7722,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z510,(R (R Z5025 u12 12) u76 76),Z510,Z510⟩,⟨(R u29 Z1509 29),Z6801,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2435,Z3333⟩,⟨⟨(R Z962 u17 17),(R (R Z5470 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1821,(R (R Z7120 u40 40) u104 104),Z1821,Z1821⟩,(R u20 Z2647 20),Z3672⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4739 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1208 20),Z6004,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2182,(R (R Z7580 u40 40) u104 104),Z2182,Z2182⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z343,(R (R Z4959 u12 12) u76 76),Z343,Z343⟩,⟨Z1395,(R Z6450 u88 88),Z1395,Z1395⟩,⟨(R u109 Z2318 109),(R (R Z7775 u40 40) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3208⟩,⟨⟨(R Z560 u76 76),(R (R Z5049 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1564 29),(R Z6826 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2499 49),Z3430⟩,⟨⟨(R u20 Z998 20),Z5544,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1858,(R (R Z7267 u40 40) u104 104),Z1858,Z1858⟩,Z2734,Z3726⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4810 u60 60) u124 124),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u93 Z1281 93),Z6118,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2211,(R (R (R Z7644 u40 40) u88 88) u104 104),Z2211,Z2211⟩,Z2982⟩,⟨⟨(R u16 Z367 16),(R (R Z4978 u12 12) u76 76),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6524,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2335 45),(R (R Z7808 u40 40) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3264⟩,⟨⟨(R Z720 u80 80),(R (R Z5184 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u95 95),Z6867,(R (R (R Z1657 u80 80) u88 88) u95 95),(R (R (R Z1657 u80 80) u88 88) u95 95)⟩,(R u49 Z2532 49),Z3536⟩,⟨⟨(R u93 Z1077 93),Z5657,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1945 u40 40),(R (R Z7372 u40 40) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2775,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3843,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1144 u88 88),(R (R Z5815 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u39 Z2000 39) u40 40),(R Z7511 u88 88),(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,Z2817⟩,⟨⟨Z284,(R (R Z4910 u12 12) u76 76),Z284,Z284⟩,⟨Z1337,(R (R Z6262 u40 40) u104 104),Z1337,Z1337⟩,⟨Z2243,(R Z7684 u88 88),Z2243,Z2243⟩,Z3038⟩,⟨⟨(R Z485 u12 12),(R (R Z5003 u12 12) u76 76),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1496 93),(R Z6736 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2386 45),Z3310⟩,⟨⟨(R u20 Z894 20),(R (R Z5304 u60 60) u124 124),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1789 u33 33),Z7061,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2602 113),Z3620⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨Z1193,Z5960,Z1193,Z1193⟩,⟨Z2151,(R (R Z7545 u40 40) u104 104),Z2151,Z2151⟩,Z2851⟩,⟨⟨Z308,(R (R Z4928 u12 12) u76 76),Z308,Z308⟩,⟨Z1368,(R Z6404 u88 88),Z1368,Z1368⟩,⟨(R u45 Z2301 45),(R (R Z7742 u40 40) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z534 u12 12),(R (R Z5036 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1529 93),Z6807,(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2467,Z3341⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5495,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1828,(R (R Z7146 u40 40) u104 104),Z1828,Z1828⟩,(R Z2675 u124 124),Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4745 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1213 20),Z6016,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2186,(R (R Z7607 u40 40) u104 104),Z2186,Z2186⟩,Z2893⟩,⟨⟨(R Z350 u103 103),(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1406,(R (R (R Z6464 u40 40) u88 88) u104 104),Z1406,Z1406⟩,⟨(R u109 Z2322 109),Z7786,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3232⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1569 29),Z6838,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2508 113),Z3458⟩,⟨⟨(R u20 Z1002 20),(R (R Z5578 u60 60) u124 124),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1865 u104 104),Z7326,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2754,Z3735⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4825,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),(R (R Z6140 u40 40) u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2217,(R Z7655 u88 88),Z2217,Z2217⟩,Z2992⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4984 u12 12) u76 76),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u29 Z1468 29),(R (R Z6572 u40 40) u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2339 45),Z7821,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3272⟩,⟨⟨(R u16 Z729 16),Z5213,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1736 u33 33),(R (R Z6893 u40 40) u104 104),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2552 113),Z3543⟩,⟨⟨Z1099,(R (R Z5735 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1957,Z7381,Z1957,Z1957⟩,Z2780,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1117,(R (R Z5750 u60 60) u124 124),Z1117,Z1117⟩,⟨Z1970,Z7494,Z1970,Z1970⟩,Z2785⟩,⟨⟨Z247,(R (R Z4886 u60 60) u124 124),Z247,Z247⟩,⟨Z1316,Z6182,Z1316,Z1316⟩,⟨Z2225,(R (R (R Z7662 u40 40) u88 88) u104 104),Z2225,Z2225⟩,(R Z2998 u124 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z4989 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1475 29),(R (R Z6610 u40 40) u104 104),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 Z2360 109),Z3280⟩,⟨⟨(R Z776 u95 95),(R (R Z5232 u60 60) u124 124),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1752,(R Z6971 u88 88),Z1752,Z1752⟩,(R u113 Z2557 113),Z3574⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3857,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1153,(R (R Z5857 u60 60) u124 124),Z1153,Z1153⟩,⟨(R u109 Z2110 109),Z7517,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2831⟩,⟨⟨Z289,(R (R Z4916 u12 12) u76 76),Z289,Z289⟩,⟨Z1348,(R Z6354 u88 88),Z1348,Z1348⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z7705 u40 40) u104 104),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3045⟩,⟨⟨Z503,(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124),Z503,Z503⟩,⟨(R u29 Z1501 29),Z6773,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2398 45),(R Z3315 u124 124)⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5432,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7098,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2613 113),Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3885,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1200 u95 95),Z5980,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2166,(R Z7567 u88 88),Z2166,Z2166⟩,Z2862⟩,⟨⟨Z321,(R (R Z4935 u12 12) u76 76),Z321,Z321⟩,⟨Z1384,Z6414,Z1384,Z1384⟩,⟨(R u45 Z2310 45),(R (R Z7747 u40 40) u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3181⟩,⟨⟨Z551,(R (R Z5041 u12 12) u76 76),Z551,Z551⟩,⟨(R u93 Z1534 93),Z6815,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R Z2485 u80 80) u104 104),Z3373⟩,⟨⟨(R u20 Z991 20),(R (R Z5506 u60 60) u124 124),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1841 u40 40),Z7154,(R Z1841 u40 40),(R Z1841 u40 40)⟩,(R u49 Z2682 49),Z3710⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4750 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z1218 20),(R Z6054 u88 88),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2197,Z7618,Z2197,Z2197⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 Z355 16),(R (R Z4969 u12 12) u76 76),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1412 u95 95),Z6498,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2328 109),(R (R Z7801 u40 40) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3242⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5112 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u16 Z1626 16),(R (R Z6857 u40 40) u104 104),(R u16 Z1626 16),(R u16 Z1626 16)⟩,Z2522,Z3501⟩,⟨⟨(R u20 Z1007 20),(R (R Z5640 u60 60) u124 124),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1871,Z7344,Z1871,Z1871⟩,Z2764,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,(R (R Z5787 u60 60) u124 124),Z1128,Z1128⟩,⟨(R Z1974 u104 104),Z7500,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u39 Z2795 39)⟩,⟨⟨Z269,(R (R Z4901 u60 60) u124 124),Z269,Z269⟩,⟨Z1323,(R (R Z6204 u40 40) u104 104),Z1323,Z1323⟩,⟨Z2236,(R Z7667 u88 88),Z2236,Z2236⟩,Z3018⟩,⟨⟨(R u65 Z446 65),(R (R Z4993 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1485 93),(R (R Z6620 u40 40) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2364 109),Z3294⟩,⟨⟨(R u16 Z785 16),Z5245,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1757,Z6987,Z1757,Z1757⟩,(R u49 Z2577 49),Z3594⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,(R (R Z5866 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u109 Z2122 109),Z7538,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2838 u103 103)⟩,⟨⟨Z293,(R (R Z4920 u12 12) u76 76),Z293,Z293⟩,⟨Z1354,(R (R Z6370 u40 40) u104 104),Z1354,Z1354⟩,⟨Z2279,(R (R Z7710 u40 40) u104 104),Z2279,Z2279⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z507 u76 76),(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1506 29),(R (R Z6798 u40 40) u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2420 109),Z3326⟩,⟨⟨(R Z934 u81 81),Z5441,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R (R Z7110 u40 40) u88 88) u104 104),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2617 113),Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4736 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1205,Z5988,Z1205,Z1205⟩,⟨Z2177,(R Z7574 u88 88),Z2177,Z2177⟩,Z2871⟩,⟨⟨Z332,(R (R Z4954 u12 12) u76 76),Z332,Z332⟩,⟨Z1389,Z6426,Z1389,Z1389⟩,⟨(R u109 Z2315 109),(R (R Z7772 u40 40) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3205⟩,⟨⟨Z557,(R (R Z5046 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1554 29),(R Z6822 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2491 49),Z3417⟩,⟨⟨(R u20 Z995 20),Z5531,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1852,(R Z7227 u88 88),Z1852,Z1852⟩,(R u113 Z2719 113),Z3721⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4783,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1225,Z6082,Z1225,Z1225⟩,⟨Z2205,(R Z7636 u88 88),Z2205,Z2205⟩,(R Z2970 u60 60)⟩,⟨⟨(R u16 Z361 16),(R (R Z4975 u12 12) u76 76),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u20 Z1424 20),Z6512,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2332 45),(R (R Z7805 u40 40) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3260 u95 95)⟩,⟨⟨Z714,(R (R Z5162 u60 60) u124 124),Z714,Z714⟩,⟨(R (R Z1654 u88 88) u95 95),(R (R Z6861 u40 40) u104 104),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,(R u49 Z2528 49),Z3527⟩,⟨⟨(R u29 Z1044 29),(R (R Z5650 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7362 u40 40) u104 104),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2772,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3827,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1140,(R (R Z5811 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u39 Z1996 39),(R Z7506 u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u39 Z2807 39)⟩,⟨⟨Z281,(R (R Z4907 u12 12) u76 76),Z281,Z281⟩,⟨Z1333,Z6242,Z1333,Z1333⟩,⟨Z2240,(R Z7677 u88 88),Z2240,Z2240⟩,(R Z3024 u60 60)⟩,⟨⟨Z478,(R (R Z5000 u12 12) u76 76),Z478,Z478⟩,⟨(R u93 Z1493 93),(R (R Z6628 u40 40) u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2383 45),Z3304⟩,⟨⟨(R u16 Z792 16),Z5283,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R Z1762 u97 97),(R (R Z7015 u40 40) u104 104),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2587 49),Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1186,Z5871,Z1186,Z1186⟩,⟨Z2138,(R (R Z7542 u40 40) u104 104),Z2138,Z2138⟩,Z2844⟩,⟨⟨Z298,(R (R Z4925 u12 12) u76 76),Z298,Z298⟩,⟨Z1358,Z6382,Z1358,Z1358⟩,⟨(R (R Z2294 u76 76) u124 124),Z7732,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z511 u76 76),(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1510 29),Z6803,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u16 Z2448 16),Z3335⟩,⟨⟨Z979,(R (R Z5478 u60 60) u124 124),Z979,Z979⟩,⟨Z1822,(R (R Z7137 u40 40) u104 104),Z1822,Z1822⟩,(R Z2649 u60 60),Z3675⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4740 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1210,Z6006,Z1210,Z1210⟩,⟨Z2183,Z7582,Z2183,Z2183⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z347,(R (R Z4960 u12 12) u76 76),Z347,Z347⟩,⟨Z1396,(R Z6452 u88 88),Z1396,Z1396⟩,⟨(R u109 Z2319 109),Z7776,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3209⟩,⟨⟨(R Z561 u76 76),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1566 29),(R Z6828 u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3452⟩,⟨⟨(R u20 Z999 20),Z5571,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1859,Z7309,Z1859,Z1859⟩,Z2748,Z3730⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4815,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u93 Z1286 93),(R Z6122 u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2212,(R (R (R Z7652 u40 40) u88 88) u104 104),Z2212,Z2212⟩,Z2989⟩,⟨⟨(R u16 Z370 16),(R (R Z4979 u12 12) u76 76),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z6538 u40 40) u104 104),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2336 45),(R (R Z7810 u40 40) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3266⟩,⟨⟨(R Z721 u80 80),(R (R Z5187 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1712,Z6869,Z1712,Z1712⟩,(R u113 Z2549 113),Z3538⟩,⟨⟨(R u93 Z1082 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1946 u40 40),(R (R Z7375 u40 40) u104 104),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2776,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3848,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1145 u88 88),Z5816,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u39 Z2001 39) u40 40),Z7513,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,Z2818⟩,⟨⟨Z285,(R (R Z4911 u12 12) u76 76),Z285,Z285⟩,⟨Z1343,(R (R Z6264 u40 40) u104 104),Z1343,Z1343⟩,⟨Z2247,(R (R Z7689 u40 40) u104 104),Z2247,Z2247⟩,Z3041⟩,⟨⟨Z491,(R (R Z5005 u12 12) u76 76),Z491,Z491⟩,⟨(R u93 Z1497 93),(R (R Z6740 u40 40) u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 (R u39 Z2393 39) 45),(R Z3311 u124 124)⟩,⟨⟨(R Z908 u17 17),(R (R Z5307 u60 60) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1799,Z7066,Z1799,Z1799⟩,(R u113 Z2603 113),Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1195 u88 88) u95 95),Z5968,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨Z2152,Z7546,Z2152,Z2152⟩,Z2853⟩,⟨⟨(R u39 Z309 39),(R (R Z4930 u12 12) u76 76),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1374,Z6406,Z1374,Z1374⟩,⟨(R u45 Z2302 45),(R (R Z7743 u40 40) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3158⟩,⟨⟨(R Z536 u12 12),(R (R Z5037 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1530 93),(R (R Z6810 u40 40) u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2473,Z3351⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z5496 u60 60) u124 124),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1832,(R (R Z7147 u40 40) u104 104),Z1832,Z1832⟩,(R (R Z2676 u84 84) u124 124),Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4746 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1214 20),Z6020,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2187,(R (R Z7608 u40 40) u104 104),Z2187,Z2187⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z351 u103 103),(R (R Z4964 u12 12) u76 76),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1407 u95 95),(R Z6470 u88 88),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2323 109),Z7790,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3233⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1606,(R (R Z6840 u40 40) u104 104),Z1606,Z1606⟩,(R u113 Z2511 113),Z3460⟩,⟨⟨(R u20 Z1003 20),(R (R Z5581 u60 60) u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1866 u104 104),(R Z7334 u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2757,Z3737⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4835 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),Z6146,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2219,(R Z7658 u88 88),Z2219,Z2219⟩,(R Z2993 u124 124)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4985 u12 12) u76 76),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1469 29),(R (R Z6602 u40 40) u104 104),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2356 109),Z7822,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3273⟩,⟨⟨Z750,(R (R Z5219 u60 60) u124 124),Z750,Z750⟩,⟨(R Z1737 u33 33),(R Z6905 u88 88),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2553 113),Z3550⟩,⟨⟨Z1107,(R (R Z5740 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1960,Z7386,Z1960,Z1960⟩,Z2781,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3816,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1119,(R (R Z5751 u60 60) u124 124),Z1119,Z1119⟩,⟨(R Z1971 u104 104),Z7495,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2786⟩,⟨⟨Z262,(R (R Z4891 u60 60) u124 124),Z262,Z262⟩,⟨Z1317,Z6190,Z1317,Z1317⟩,⟨Z2230,(R (R (R Z7663 u40 40) u88 88) u104 104),Z2230,Z2230⟩,Z2999⟩,⟨⟨(R u65 Z434 65),(R (R Z4990 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1477 29),(R (R Z6612 u40 40) u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2361 109),Z3284⟩,⟨⟨(R u16 Z779 16),Z5233,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1753,(R (R (R Z6974 u40 40) u88 88) u104 104),Z1753,Z1753⟩,(R u113 Z2558 113),Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1154,(R (R Z5860 u60 60) u124 124),Z1154,Z1154⟩,⟨(R u109 Z2115 109),Z7521,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2834 u103 103)⟩,⟨⟨Z290,(R (R Z4917 u12 12) u76 76),Z290,Z290⟩,⟨Z1349,(R Z6356 u88 88),Z1349,Z1349⟩,⟨Z2269,(R (R Z7706 u40 40) u104 104),Z2269,Z2269⟩,(R Z3046 u124 124)⟩,⟨⟨Z504,(R (R Z5010 u12 12) u76 76),Z504,Z504⟩,⟨(R u29 Z1502 29),Z6793,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2409 109),(R Z3316 u124 124)⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5434,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7099 u40 40) u104 104),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2614 113),Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1202 20),(R Z5982 u88 88),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2171,(R (R (R Z7570 u40 40) u88 88) u104 104),Z2171,Z2171⟩,(R Z2864 u40 40)⟩,⟨⟨Z328,(R (R Z4936 u12 12) u76 76),Z328,Z328⟩,⟨Z1385,(R (R Z6418 u40 40) u104 104),Z1385,Z1385⟩,⟨(R u45 Z2312 45),(R (R Z7769 u40 40) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3182⟩,⟨⟨Z554,(R (R Z5043 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1535 93),Z6817,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R (R Z2486 u80 80) u104 104),Z3384⟩,⟨⟨(R u20 Z992 20),(R (R Z5507 u60 60) u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1846,Z7156,Z1846,Z1846⟩,(R u113 Z2708 113),Z3716⟩⟩,⟨⟨⟨Z174,(R (R Z4765 u60 60) u124 124),Z174,Z174⟩,⟨(R u20 Z1219 20),Z6062,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2198,Z7621,Z2198,Z2198⟩,Z2942⟩,⟨⟨Z356,(R (R Z4970 u12 12) u76 76),Z356,Z356⟩,⟨Z1413,(R (R Z6502 u40 40) u104 104),Z1413,Z1413⟩,⟨Z2329,(R (R Z7802 u40 40) u104 104),Z2329,Z2329⟩,Z3254⟩,⟨⟨Z671,(R (R Z5124 u60 60) u124 124),Z671,Z671⟩,⟨Z1628,(R (R Z6858 u40 40) u104 104),Z1628,Z1628⟩,(R u49 Z2523 49),Z3503⟩,⟨⟨(R u20 Z1008 20),(R (R Z5644 u60 60) u124 124),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7345 u40 40) u104 104),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2768,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3824,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1131,(R (R Z5799 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1975,(R Z7501 u88 88),Z1975,Z1975⟩,Z2796⟩,⟨⟨Z275,(R (R Z4902 u60 60) u124 124),Z275,Z275⟩,⟨Z1327,Z6222,Z1327,Z1327⟩,⟨Z2237,(R Z7668 u88 88),Z2237,Z2237⟩,(R Z3020 u60 60)⟩,⟨⟨(R u65 Z447 65),(R (R Z4996 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1486 93),(R (R Z6622 u40 40) u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2365 109),Z3298⟩,⟨⟨(R u16 Z786 16),(R (R Z5265 u60 60) u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1759 u97 97),(R (R Z7001 u40 40) u104 104),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2578 49),Z3595⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1170,(R (R Z5867 u60 60) u124 124),Z1170,Z1170⟩,⟨(R u109 Z2128 109),(R (R Z7539 u40 40) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2839 u103 103)⟩,⟨⟨Z294,(R (R Z4922 u12 12) u76 76),Z294,Z294⟩,⟨Z1355,(R (R Z6372 u40 40) u104 104),Z1355,Z1355⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z7711 u40 40) u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R Z3050 u124 124)⟩,⟨⟨(R Z508 u76 76),(R (R Z5022 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1507 29),Z6799,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2421 109),Z3328⟩,⟨⟨Z936,Z5442,Z936,Z936⟩,⟨Z1818,(R Z7111 u88 88),Z1818,Z1818⟩,Z2626,Z3652⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4737 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1206 20),(R (R Z5998 u40 40) u104 104),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2178,(R Z7575 u88 88),Z2178,Z2178⟩,Z2877⟩,⟨⟨Z334,(R (R Z4955 u12 12) u76 76),Z334,Z334⟩,⟨Z1390,Z6428,Z1390,Z1390⟩,⟨(R u109 Z2316 109),(R (R Z7773 u40 40) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3206⟩,⟨⟨Z558,(R (R Z5047 u12 12) u76 76),Z558,Z558⟩,⟨(R u29 Z1555 29),(R Z6823 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2492 49),Z3422⟩,⟨⟨(R u20 Z996 20),Z5538,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1853,(R (R Z7240 u40 40) u104 104),Z1853,Z1853⟩,(R u113 Z2720 113),Z3722⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4799,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1254,Z6099,Z1254,Z1254⟩,⟨Z2209,(R Z7637 u88 88),Z2209,Z2209⟩,Z2978⟩,⟨⟨(R u16 Z364 16),(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1440,Z6518,Z1440,Z1440⟩,⟨(R u45 Z2333 45),(R (R Z7806 u40 40) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3261 u95 95)⟩,⟨⟨(R Z718 u80 80),(R (R Z5175 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1655 u80 80) u95 95),(R (R Z6862 u40 40) u104 104),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,(R u49 Z2529 49),Z3528⟩,⟨⟨(R u93 Z1070 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,Z7364,Z1924,Z1924⟩,Z2773,Z3763⟩⟩⟩,⟨⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨(R Z1142 u88 88),Z5813,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z7507 u88 88),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,Z2809⟩,⟨⟨Z282,(R (R Z4908 u12 12) u76 76),Z282,Z282⟩,⟨Z1335,(R Z6246 u88 88),Z1335,Z1335⟩,⟨Z2241,(R Z7678 u88 88),Z2241,Z2241⟩,Z3025⟩,⟨⟨(R Z481 u12 12),(R (R Z5001 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1494 93),(R (R Z6723 u40 40) u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 (R u39 Z2384 39) 45),Z3305⟩,⟨⟨(R u16 Z793 16),(R (R Z5295 u60 60) u124 124),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1763 u97 97),Z7021,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2589 49),Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1187,(R (R Z5872 u60 60) u124 124),Z1187,Z1187⟩,⟨Z2144,(R (R Z7543 u40 40) u104 104),Z2144,Z2144⟩,Z2845⟩,⟨⟨Z299,(R (R Z4926 u12 12) u76 76),Z299,Z299⟩,⟨Z1359,Z6392,Z1359,Z1359⟩,⟨(R u45 Z2297 45),(R (R Z7733 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z512,(R (R Z5027 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1527 93),Z6805,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u16 Z2454 16),Z3337⟩,⟨⟨Z980,Z5480,Z980,Z980⟩,⟨Z1826,Z7138,Z1826,Z1826⟩,Z2660,Z3677⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4742 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1211,Z6008,Z1211,Z1211⟩,⟨Z2184,Z7587,Z2184,Z2184⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R Z348 u103 103),(R (R Z4961 u12 12) u76 76),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1400,(R Z6458 u88 88),Z1400,Z1400⟩,⟨(R u109 Z2320 109),Z7781,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3211⟩,⟨⟨(R Z562 u76 76),(R (R Z5052 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1567 29),(R (R Z6831 u40 40) u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2506 113),Z3455⟩,⟨⟨(R u20 Z1000 20),(R (R Z5574 u60 60) u124 124),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1860,(R (R Z7312 u40 40) u104 104),Z1860,Z1860⟩,Z2749,Z3732⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4823 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),Z6126,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2213,(R Z7653 u88 88),Z2213,Z2213⟩,Z2990⟩,⟨⟨Z380,(R (R Z4980 u12 12) u76 76),Z380,Z380⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z6540 u40 40) u104 104),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2337 45),(R (R Z7812 u40 40) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3267⟩,⟨⟨Z722,(R (R Z5190 u60 60) u124 124),Z722,Z722⟩,⟨Z1723,Z6872,Z1723,Z1723⟩,(R u113 Z2550 113),Z3540⟩,⟨⟨(R u93 Z1083 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1948 u40 40),Z7377,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2777,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3850,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,(R (R Z5844 u60 60) u124 124),Z1146,Z1146⟩,⟨(R (R u39 Z2002 39) u40 40),(R (R Z7514 u40 40) u104 104),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,Z2820⟩,⟨⟨Z286,(R (R Z4912 u12 12) u76 76),Z286,Z286⟩,⟨Z1344,Z6270,Z1344,Z1344⟩,⟨Z2253,(R (R Z7697 u40 40) u104 104),Z2253,Z2253⟩,Z3042⟩,⟨⟨Z492,(R (R Z5006 u12 12) u76 76),Z492,Z492⟩,⟨(R u93 Z1498 93),Z6742,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2394 45),(R Z3312 u124 124)⟩,⟨⟨Z926,(R (R Z5310 u60 60) u124 124),Z926,Z926⟩,⟨Z1800,(R Z7083 u88 88),Z1800,Z1800⟩,(R u113 Z2604 113),Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1196 u88 88) u95 95),Z5974,(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨Z2156,Z7552,Z2156,Z2156⟩,Z2855⟩,⟨⟨(R u39 Z310 39),(R (R Z4931 u12 12) u76 76),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1375,Z6408,Z1375,Z1375⟩,⟨(R u45 Z2303 45),(R (R Z7744 u40 40) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3169⟩,⟨⟨(R Z537 u12 12),(R (R Z5038 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1531 93),Z6811,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2482 u104 104),Z3352⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5500 u60 60) u124 124),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1833,(R (R Z7148 u40 40) u104 104),Z1833,Z1833⟩,(R (R Z2678 u84 84) u124 124),Z3683⟩⟩,⟨⟨⟨Z139,(R (R Z4747 u12 12) u76 76),Z139,Z139⟩,⟨Z1215,Z6024,Z1215,Z1215⟩,⟨Z2188,(R (R Z7611 u40 40) u104 104),Z2188,Z2188⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z352 u103 103),(R (R Z4965 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1408 u95 95),(R Z6472 u88 88),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2324 109),Z7793,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3234⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5056 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u16 Z1616 16),Z6846,(R u16 Z1616 16),(R u16 Z1616 16)⟩,(R u113 Z2512 113),Z3465⟩,⟨⟨(R u20 Z1004 20),(R (R Z5605 u60 60) u124 124),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1867 u104 104),(R (R (R Z7335 u40 40) u88 88) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2760,Z3738⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4846 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1304 u81 81),Z6154,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2222,(R Z7659 u88 88),Z2222,Z2222⟩,(R Z2994 u124 124)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4986 u12 12) u76 76),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1470 29),(R (R Z6604 u40 40) u104 104),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),Z7831,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3274⟩,⟨⟨(R (R Z771 u80 80) u95 95),Z5220,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨Z1749,Z6948,Z1749,Z1749⟩,(R u113 Z2554 113),Z3564⟩,⟨⟨Z1108,Z5742,Z1108,Z1108⟩,⟨Z1967,(R Z7489 u88 88),Z1967,Z1967⟩,Z2782,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26020 ok26020)
