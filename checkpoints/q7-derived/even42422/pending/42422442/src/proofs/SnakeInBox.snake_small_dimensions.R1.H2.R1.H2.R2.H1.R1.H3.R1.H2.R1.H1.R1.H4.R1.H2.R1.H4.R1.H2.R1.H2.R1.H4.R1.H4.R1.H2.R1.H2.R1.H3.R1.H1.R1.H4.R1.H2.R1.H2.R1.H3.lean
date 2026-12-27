import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s37733 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3285391) (lf 1130538760896692312) (lf 155653)) (node (lf 167133284016172) (lf 92369446354972) (lf 167133284016172) (lf 167133284016172)) (node (lf 119311441649815) (lf 1144046258022760560) (lf 119311441649815) (lf 119311441649815)) (node (lf 1974385) (lf 8265096220299510841420) (lf 1974385) (lf 1974385))) (node (node (lf 43433863536647) (lf 86866653634590) (lf 972886377069330440) (lf 43433863536647)) (node (lf 16980091061) (lf 7896125283639350624284) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 9298239971626505338924) (lf 8389369941) (lf 8389369941)) (node (lf 1144050110474928310) (lf 138004279394312) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1286299) (lf 900815587817930787) (lf 8781397859094644441110) (lf 1286299)) (node (lf 1646665) (lf 918833290633904158) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 12215287886) (lf 1925315) (lf 1925315)) (node (lf 9482770506746634698944) (lf 1130531059751780372) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 127004935774343) (lf 918844288233209928) (lf 9002902928456405270596) (lf 127004935774343)) (node (lf 1843401) (lf 94569274916908) (lf 1843401) (lf 1843401)) (node (lf 7449976939) (lf 138550679928910) (lf 7449976939) (lf 7449976939)) (node (lf 3391803) (lf 138001863180336) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 1130537662727225452) (lf 7158066364012550996100)) (node (lf 1098981675319574692) (lf 9297933718055750565916) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510288983) (lf 954862088592457772) (lf 6510288983) (lf 6510288983)) (node (lf 17248952557) (lf 1080981565829988430) (lf 17248952557) (lf 17248952557))) (node (node (lf 1946329093) (lf 12080971939) (lf 140753461166088) (lf 1946329093)) (node (lf 17114325151) (lf 8855446047466539712540) (lf 17114325151) (lf 17114325151)) (node (lf 6510338135) (lf 918834391219273774) (lf 6510338135) (lf 6510338135)) (node (lf 2072827) (lf 90170355646476) (lf 2072827) (lf 2072827))) (node (node (lf 86441664369572064459407374) (lf 109964250480712) (lf 891802890870849572) (lf 86441664369572064459407374)) (node (lf 128106595147973) (lf 1135007172259708958) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 112162266267724) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 1044920335768289302) (lf 3178761) (lf 3178761))) (node (node (lf 1400875) (lf 1135019269370642508) (lf 9002983994349209714758) (lf 1400875)) (node (lf 8929188018558074372242) (lf 1080959579355742254) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68726792429645) (lf 954873085050912840) (lf 68726792429645) (lf 68726792429645)) (node (lf 3375433) (lf 891820488761327684) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1105927) (lf 878297595318222876) (lf 140754334695542) (lf 1105927)) (node (lf 516157) (lf 918833290499686428) (lf 516157) (lf 516157)) (node (lf 123709622493385) (lf 918839888643194924) (lf 123709622493385) (lf 123709622493385)) (node (lf 8389566565) (lf 9372081014206750490710) (lf 8389566565) (lf 8389566565))) (node (node (lf 2080563207) (lf 139649252048931) (lf 972859988789870606) (lf 2080563207)) (node (lf 55531042086981) (lf 1008898686111711262) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 1144019870146347054) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 138004682096652) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 352291) (lf 109964250497096) (lf 972868784883105830) (lf 352291)) (node (lf 1679437) (lf 918821190637289502) (lf 1679437) (lf 1679437)) (node (lf 7449927751) (lf 1008923976355545174) (lf 7449927751) (lf 7449927751)) (node (lf 3490077) (lf 972867689868099620) (lf 3490077) (lf 3490077))) (node (node (lf 90673421238059478307651596) (lf 1135024766928781398) (lf 1153055659521900632) (lf 90673421238059478307651596)) (node (lf 134704470319253) (lf 12886278222) (lf 134704470319253) (lf 134704470319253)) (node (lf 130307497500845) (lf 131954281152590) (lf 130307497500845) (lf 130307497500845)) (node (lf 3539285) (lf 1107993268728021060) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1006739467) (lf 1080949679992627228) (lf 1062939679260966920) (lf 1006739467)) (node (lf 2056383) (lf 1144014371380248604) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 9298077842039919706156) (lf 1827027) (lf 1827027)) (node (lf 8523800679) (lf 137998641561608) (lf 8523800679) (lf 8523800679))) (node (node (lf 963870386419851398) (lf 954870334929666092) (lf 1153003977911222292) (lf 963870386419851398)) (node (lf 1630279) (lf 9371720695450234617886) (lf 1630279) (lf 1630279)) (node (lf 17248821465) (lf 1144009971320078382) (lf 17248821465) (lf 17248821465)) (node (lf 9445881521099734106334) (lf 138004279394318) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517413499013) (lf 12885540899) (lf 140750776483888) (lf 99517413499013)) (node (lf 1062970472097464516) (lf 9371900839435329765406) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584161895) (lf 131954281726064) (lf 7584161895) (lf 7584161895)) (node (lf 3326247) (lf 891803996086911014) (lf 3326247) (lf 3326247))) (node (node (lf 91277957943850287122169894) (lf 819742004069253148) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48934106488855) (lf 1144026466813460556) (lf 48934106488855) (lf 48934106488855)) (node (lf 61029808201775) (lf 1144046259633373296) (lf 61029808201775) (lf 61029808201775)) (node (lf 3490145) (lf 1130537660177088582) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1062977065811017832) (lf 1138821)) (node (lf 12148170899) (lf 1080956280015552540) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 7527055302971760164908) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129722695729) (lf 9298122895628379537484) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 81605370723245044522893318) (lf 963877533244899358) (lf 140750776483848) (lf 81605370723245044522893318)) (node (lf 1564735) (lf 954848888547295260) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 105565197287470) (lf 8389369885) (lf 8389369885)) (node (lf 974965) (lf 138004682096648) (lf 974965) (lf 974965))) (node (node (lf 1286173) (lf 107214061289518) (lf 7305793441184017317910) (lf 1286173)) (node (lf 57730333745223) (lf 1008905283181477918) (lf 57730333745223) (lf 57730333745223)) (node (lf 8929278100447367282850) (lf 139650192015486) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 1130534358286712852) (lf 3187075) (lf 3187075))) (node (node (lf 127005875298439) (lf 1008916274136809539) (lf 9002983993249698086980) (lf 127005875298439)) (node (lf 1728595) (lf 1080958479844114476) (lf 1728595) (lf 1728595)) (node (lf 15906726091) (lf 1135023666544738388) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 138003205521456) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 140754334613612) (lf 2483101701)) (node (lf 1098981675319459988) (lf 864786796436111388) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 729175) (lf 1135006073687605292) (lf 729175) (lf 729175)) (node (lf 7986913395) (lf 1135030259721961550) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283283) (lf 13087801512) (lf 118753161773068) (lf 117110136283283)) (node (lf 140750441922748) (lf 9372026939125384740892) (lf 140750441922748) (lf 140750441922748)) (node (lf 6376054863) (lf 1008906383766847534) (lf 6376054863) (lf 6376054863)) (node (lf 2072701) (lf 10402267148) (lf 2072701) (lf 2072701))) (node (node (lf 1302685) (lf 116561320247380) (lf 8707745998485074772004) (lf 1302685)) (node (lf 14564270277) (lf 105563720106014) (lf 14564270277) (lf 14564270277)) (node (lf 16443613413) (lf 1080976072835465292) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 1071941933532561430) (lf 3326217) (lf 3326217))) (node (node (lf 11611234443) (lf 117660831105102) (lf 1153049061244076102) (lf 11611234443)) (node (lf 64327403610181) (lf 12886376616) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104396091627) (lf 1135017070146060360) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391821) (lf 972885279906660420) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764803079) (lf 105563585798172) (lf 1062930883167813640) (lf 4764803079)) (node (lf 516123) (lf 1080962877085319196) (lf 516123) (lf 516123)) (node (lf 123159866687688) (lf 1008911881190768684) (lf 123159866687688) (lf 123159866687688)) (node (lf 134706483601589) (lf 10402881544) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47830836371463) (lf 98967589773356) (lf 118753161773070) (lf 47830836371463)) (node (lf 97926681115941660810297348) (lf 6420241643651337650206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556818524) (lf 8855337970971087274030) (lf 193520556818524) (lf 193520556818524)) (node (lf 9335178535360133824700) (lf 138005219033100) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400995) (lf 117660831891542) (lf 8781623047872106397734) (lf 1400995)) (node (lf 59928551661581) (lf 8855355976573503766558) (lf 59928551661581) (lf 59928551661581)) (node (lf 6912794663) (lf 1080987067951743072) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 1062939682415673380) (lf 3440927) (lf 3440927))) (node (node (lf 1062952877763674276) (lf 1080987068958376032) (lf 1153052362060709992) (lf 1062952877763674276)) (node (lf 119311307415701) (lf 131954281611376) (lf 119311307415701) (lf 119311307415701)) (node (lf 8855504637150434525356) (lf 1008922877649223764) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3473751) (lf 140754334285892) (lf 3473751) (lf 3473751)))) (node (node (node (lf 42333143932939) (lf 1144000075715338268) (lf 107756703318024) (lf 42333143932939)) (node (lf 1400987) (lf 954868684588482588) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 1008900880974069804) (lf 1728715) (lf 1728715)) (node (lf 13798732086116386390102) (lf 137999715434504) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5972877333) (lf 1008900880973979692) (lf 8781623037976501747732) (lf 5972877333)) (node (lf 98530627489893313900199942) (lf 7379481342685233922078) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843811) (lf 8265105211006091182126) (lf 843811) (lf 843811)) (node (lf 9408965512754617893054) (lf 134150821412878) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412490009117514285188) (lf 116561320345684) (lf 1108004263508508720) (lf 8412490009117514285188)) (node (lf 52232104501263) (lf 8855446048566051340318) (lf 52232104501263) (lf 52232104501263)) (node (lf 132506789404841) (lf 1008916279908368456) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457325) (lf 1044926383417786406) (lf 3457325) (lf 3457325))) (node (node (lf 131404458746023) (lf 7822131141761518780444) (lf 131404458746023) (lf 131404458746023)) (node (lf 103367511432038939215151174) (lf 131952670539854) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192090799) (lf 7896161336625625464904) (lf 132507192090799) (lf 132507192090799)) (node (lf 3228003) (lf 140750776918086) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1099005862830047336) (lf 1138823)) (node (lf 16308920467) (lf 810742501396021276) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571222) (lf 8855220876281263800364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507192107241) (lf 9371954907919625748556) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 1134993975838007326) (lf 1098997064119549960) (lf 10134659219)) (node (lf 12953575607) (lf 1134992876326469660) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 954862088726675502) (lf 14832804045) (lf 14832804045)) (node (lf 958569) (lf 138005219033096) (lf 958569) (lf 958569))) (node (node (lf 85837127663780156267462668) (lf 1080971124630487086) (lf 8707754997987748134934) (lf 85837127663780156267462668)) (node (lf 48933166948361) (lf 105565331374110) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258181) (lf 116561118920788) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 1130494776001740822) (lf 3260675) (lf 3260675))) (node (node (lf 8486322024707295297670) (lf 112155421147171) (lf 9003074065242245660740) (lf 8486322024707295297670)) (node (lf 5839151123) (lf 100067236446254) (lf 5839151123) (lf 5839151123)) (node (lf 15772246187) (lf 1144031965311123542) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 138004547862576) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 1130538762373087342) (lf 4630618117)) (node (lf 135802505322663) (lf 7822203199355556839452) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385289) (lf 100067101491244) (lf 5973385289) (lf 5973385289)) (node (lf 16443662547) (lf 1144052852273938510) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283269) (lf 112161461657676) (lf 1062968266563715084) (lf 117110136283269)) (node (lf 614467) (lf 98967322083358) (lf 614467) (lf 614467)) (node (lf 6375989279) (lf 900825490267897902) (lf 6375989279) (lf 6375989279)) (node (lf 14020088513050675347516) (lf 138001997414412) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15101075615) (lf 123157382692931) (lf 1153029267752779812) (lf 15101075615)) (node (lf 1044953874296258756) (lf 1080969474289303582) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16443547813) (lf 117659824472142) (lf 16443547813) (lf 16443547813)) (node (lf 3162383) (lf 140747891458070) (lf 3162383) (lf 3162383))) (node (node (lf 8633859947400709554314) (lf 138551552344142) (lf 1153052359779008582) (lf 8633859947400709554314)) (node (lf 102762974726248130400632900) (lf 12886393000) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 130307900154029) (lf 963882483328925772) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457359) (lf 1130531062973005892) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617434119) (lf 918841536836894748) (lf 891795194289242120) (lf 2617434119)) (node (lf 1564861) (lf 900819991501799452) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 7527172396562072010796) (lf 761931) (lf 761931)) (node (lf 134705544077493) (lf 129752774959212) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985488007) (lf 107215270019116) (lf 1044953867785797646) (lf 100615985488007)) (node (lf 125907571875973) (lf 7379472335485979164702) (lf 125907571875973) (lf 125907571875973)) (node (lf 17248821471) (lf 7896125293534955274286) (lf 17248821471) (lf 17248821471)) (node (lf 14093884496544902529118) (lf 91269867290638) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10773348923200854310916) (lf 138550680248444) (lf 1153052357631524902) (lf 10773348923200854310916)) (node (lf 12249124504285601103884) (lf 963857187447881758) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15638257831) (lf 1144046258828066928) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 1098968479434702884) (lf 3178789) (lf 3178789))) (node (node (lf 129754989961380) (lf 1144037463741677664) (lf 1153055660864077932) (lf 129754989961380)) (node (lf 9003002018649834406084) (lf 954873083440300104) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1957999) (lf 1008923977160851542) (lf 1957999) (lf 1957999)) (node (lf 3440987) (lf 1044943975603830854) (lf 3440987) (lf 3440987)))) (node (node (node (lf 42334217805837) (lf 878297595452440606) (lf 17180262408) (lf 42334217805837)) (node (lf 4094009373) (lf 1135012669683630108) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 8265096202707324796972) (lf 1663131) (lf 1663131)) (node (lf 140204310323415) (lf 16844718088) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 172041) (lf 1144021519279570988) (lf 9003074038853966594068) (lf 172041)) (node (lf 127008023060679) (lf 7895990176750040891422) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 8855446057362144362542) (lf 1990885) (lf 1990885)) (node (lf 141304358904033) (lf 85222083657748) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1324083581831888902) (lf 123158187999299) (lf 140753058463792) (lf 1324083581831888902)) (node (lf 12322920480632667160590) (lf 9372026940224896368670) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132506789159081) (lf 954875283403079756) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522863) (lf 1130534359494672422) (lf 3522863) (lf 3522863))) (node (node (lf 130854635823274) (lf 9297870667660967264284) (lf 130854635823274) (lf 130854635823274)) (node (lf 103367511432038389123694614) (lf 1135023665605214292) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140203773485231) (lf 8855401035659521736776) (lf 140203773485231) (lf 140203773485231)) (node (lf 3178857) (lf 1062968269717995608) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 140753058881640) (lf 1204363)) (node (lf 134702322573461) (lf 774704903049543708) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777753) (lf 105565197271084) (lf 1777753) (lf 1777753)) (node (lf 16175194345) (lf 1008922871206674510) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161207443) (lf 94569275613228) (lf 140753058463752) (lf 14161207443)) (node (lf 12819292319) (lf 8265105201110486532124) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 1135006073821823022) (lf 14832738461) (lf 14832738461)) (node (lf 2056315) (lf 16844439564) (lf 2056315) (lf 2056315))) (node (node (lf 34636696838159) (lf 12215287971) (lf 1153040261929697302) (lf 34636696838159)) (node (lf 12101460469257547055112) (lf 954863187164561438) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315693605) (lf 138551351476348) (lf 7315693605) (lf 7315693605)) (node (lf 3449251) (lf 1130511268676403222) (lf 3449251) (lf 3449251))) (node (node (lf 127554691580068) (lf 1008918477656555596) (lf 1153055658179723332) (lf 127554691580068)) (node (lf 14295916691) (lf 95668786544686) (lf 14295916691) (lf 14295916691)) (node (lf 68726792478765) (lf 1135039059707527280) (lf 68726792478765) (lf 68726792478765)) (node (lf 3227975) (lf 135250333057072) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 878288799225069596) (lf 140753864188020) (lf 11074183301)) (node (lf 1107989974220161174) (lf 9297942725255005323292) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794713) (lf 1080963977670688812) (lf 794713) (lf 794713)) (node (lf 9224480056519836713138) (lf 9372026969911710318676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087049461892) (lf 123158389915744) (lf 140753461166092) (lf 954862087049461892)) (node (lf 1663171) (lf 918826693564137502) (lf 1663171) (lf 1663171)) (node (lf 17114587351) (lf 963875885051199534) (lf 17114587351) (lf 17114587351)) (node (lf 141304224719085) (lf 138004279394316) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1843393) (lf 139651064430718) (lf 8707836070477622345764) (lf 1843393)) (node (lf 99740291179273090748661770) (lf 8265042151815214858270) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986815079) (lf 139650057355342) (lf 7986815079) (lf 7986815079)) (node (lf 3424537) (lf 137999715532836) (lf 3424537) (lf 3424537))) (node (node (lf 59926672416805) (lf 1080980471888609364) (lf 8781713147352444665944) (lf 59926672416805)) (node (lf 119311307530437) (lf 131953610522736) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104396091565) (lf 1144026468424073292) (lf 139104396091565) (lf 139104396091565)) (node (lf 3277139) (lf 1130534361507938372) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355901063) (lf 963856087936163868) (lf 140747554865160) (lf 13355901063)) (node (lf 2056381) (lf 963870386285101084) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 7822338316140471222316) (lf 1810643) (lf 1810643)) (node (lf 1103514964915290292) (lf 16844423176) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 819742003734659206) (lf 918841537910636588) (lf 1108015258624950286) (lf 819742003734659206)) (node (lf 7822338331541218279556) (lf 7895981169550786134046) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305049) (lf 9371864819434403758126) (lf 15101305049) (lf 15101305049)) (node (lf 141304358953199) (lf 107762541953038) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125905692598437) (lf 109964250579016) (lf 1098986069003108400) (lf 125905692598437)) (node (lf 14832738501) (lf 1144001175227056158) (lf 14832738501) (lf 14832738501)) (node (lf 16577781959) (lf 12886392910) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 91269867372582) (lf 3162407) (lf 3162407))) (node (node (lf 34637904994319) (lf 756691609286066204) (lf 34637904994319) (lf 34637904994319)) (node (lf 9003002017000365523092) (lf 1135017068535447624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438324303) (lf 1080987068757049440) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375457) (lf 1071965573368102982) (lf 3375457) (lf 3375457)))) (node (node (node (lf 25840603750411) (lf 105563720015902) (lf 1062957271447273480) (lf 25840603750411)) (node (lf 12953559213) (lf 8265042150715703230492) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 9371909854331165917228) (lf 6510321741) (lf 6510321741)) (node (lf 1144050111280365782) (lf 138001997414408) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1261056275651919880) (lf 107214598946862) (lf 8781388851895389683734) (lf 1261056275651919880)) (node (lf 963880284776317062) (lf 9371729702649489375262) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990887) (lf 9372026949020989390894) (lf 1990887) (lf 1990887)) (node (lf 141304224686273) (lf 1130512368053829652) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 96218610196615) (lf 138551351017539) (lf 7969885260326791331908) (lf 96218610196615)) (node (lf 16175079629) (lf 100067102228524) (lf 16175079629) (lf 16175079629)) (node (lf 1049465172316979368) (lf 1135019268498227276) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3309873) (lf 1130538757541249062) (lf 3309873) (lf 3309873))) (node (node (lf 167129056133164) (lf 98967322066972) (lf 167129056133164) (lf 167129056133164)) (node (lf 122610110881991) (lf 1080987067146436704) (lf 122610110881991) (lf 122610110881991)) (node (lf 1080995317913796782) (lf 1080976068271784012) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3391851) (lf 1130534362850115672) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 90119) (lf 3375473) (lf 140751985139800) (lf 90119)) (node (lf 1466419) (lf 954855490448949276) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 810743601981407276) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856946281) (lf 9298113888429124780108) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43433863667727) (lf 107212987547678) (lf 1044943972181000200) (lf 43433863667727)) (node (lf 12684992669) (lf 8855355975473992138780) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 9372026947921477763116) (lf 6241820701) (lf 6241820701)) (node (lf 9372058511608756486326) (lf 129752774836232) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302683) (lf 900815593925050414) (lf 972859988790083606) (lf 1302683)) (node (lf 48933166964805) (lf 98966650339358) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925283) (lf 117659959459926) (lf 1925283) (lf 1925283)) (node (lf 1157564758318907584) (lf 1062934734143586324) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 100617059360903) (lf 109964249645128) (lf 1153030369411907652) (lf 100617059360903)) (node (lf 1974473) (lf 954857690277511212) (lf 1974473) (lf 1974473)) (node (lf 7315742795) (lf 139650191573070) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 108862053597232) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3539325) (lf 1108015261108060268) (lf 1089541)) (node (lf 1098981675319574676) (lf 9371720694350722990108) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510288983) (lf 963869287847215148) (lf 6510288983) (lf 6510288983)) (node (lf 17248952553) (lf 1135024762163740750) (lf 17248952553) (lf 17248952553))) (node (node (lf 5704491029) (lf 12215189539) (lf 972859988789870604) (lf 5704491029)) (node (lf 9371810785588483047582) (lf 9298167905236374257692) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510338127) (lf 100067235708974) (lf 6510338127) (lf 6510338127)) (node (lf 2089211) (lf 137999715434508) (lf 2089211) (lf 2089211))) (node (node (lf 14966579351) (lf 112163273736268) (lf 972867685371478052) (lf 14966579351)) (node (lf 14564270279) (lf 1144014371514466334) (lf 14564270279) (lf 14564270279)) (node (lf 16443580645) (lf 954875283268862028) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 1130531059885998102) (lf 3211529) (lf 3211529))) (node (node (lf 3154485291) (lf 1144026468625399884) (lf 1153040265150922822) (lf 3154485291)) (node (lf 1744981) (lf 1135002774884286510) (lf 1744981) (lf 1744981)) (node (lf 68726792429613) (lf 963880284305670216) (lf 68726792429613) (lf 68726792429613)) (node (lf 3424585) (lf 891820486613844036) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1006706695) (lf 107214464581660) (lf 130849265795080) (lf 1006706695)) (node (lf 499739) (lf 98966516121628) (lf 499739) (lf 499739)) (node (lf 1008925627905638600) (lf 105564659630124) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 8389566549) (lf 9298240000213807661152) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838725143) (lf 783720904101576748) (lf 1071939182068416526) (lf 5838725143)) (node (lf 46734412128261) (lf 1080956280149770270) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348696) (lf 900815588220796974) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445872513900345131196) (lf 134150821412876) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 417827) (lf 112162400469027) (lf 140748628820006) (lf 417827)) (node (lf 59928551710789) (lf 7822338308443889827870) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927719) (lf 1080981570393604182) (lf 7449927719) (lf 7449927719)) (node (lf 3522845) (lf 1130522264732368932) (lf 3522845) (lf 3522845))) (node (node (lf 130303739125925) (lf 1144031966183538774) (lf 1153056759033544792) (lf 130303739125925)) (node (lf 134705007239381) (lf 116561118822484) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104127393965) (lf 138551351017550) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359063) (lf 1130538759554515012) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13624500363) (lf 1080971123422527516) (lf 1107975676205760520) (lf 13624500363)) (node (lf 1466539) (lf 900825489059938332) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 9371864818334892130348) (lf 1827019) (lf 1827019)) (node (lf 8523800663) (lf 85222217662472) (lf 8523800663) (lf 8523800663))) (node (node (lf 7896026205551422750854) (lf 963864884028997667) (lf 738671705970737172) (lf 7896026205551422750854)) (node (lf 47834058006599) (lf 810743601041883166) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105569) (lf 7896161322331974303790) (lf 2105569) (lf 2105569)) (node (lf 9445881521099734106302) (lf 129752774836238) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229502117) (lf 12885540931) (lf 1044953867785797680) (lf 125906229502117)) (node (lf 61028197556295) (lf 8855401012569777553438) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584161893) (lf 138551351492732) (lf 7584161893) (lf 7584161893)) (node (lf 3244331) (lf 1130512369261789222) (lf 3244331) (lf 3244331))) (node (node (lf 91277957943850287122169870) (lf 864778000342958108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426781003847) (lf 116559507521614) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826438094895) (lf 1144052856703139964) (lf 69826438094895) (lf 69826438094895)) (node (lf 3514795) (lf 1107994370387132486) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1130533264412213352) (lf 1204357)) (node (lf 16308936883) (lf 1134999475544096796) (lf 16308936883) (lf 16308936883)) (node (lf 135804116066455) (lf 783720898397323308) (lf 135804116066455) (lf 135804116066455)) (node (lf 1657386792662171752) (lf 9371909871923351961676) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1543675923) (lf 1008893184392585246) (lf 1044953867785797640) (lf 1543675923)) (node (lf 4228243487) (lf 963856087936253980) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 900818893198131246) (lf 15101305045) (lf 15101305045)) (node (lf 974953) (lf 134150821412872) (lf 974953) (lf 974953))) (node (node (lf 10478164980977407000588) (lf 963877534318641198) (lf 7969876227838769135638) (lf 10478164980977407000588)) (node (lf 48933166964745) (lf 1080962877219536926) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 109964049154120) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 1130538756333289492) (lf 3195139) (lf 3195139))) (node (node (lf 8486322024707362447522) (lf 1008916280780783688) (lf 1153040265016705092) (lf 8486322024707362447522)) (node (lf 5839167571) (lf 1135001675372658732) (lf 5839167571) (lf 5839167571)) (node (lf 15906726059) (lf 1008923976489762902) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 127553751547952) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 1099009161364930670) (lf 4630585349)) (node (lf 100617327796375) (lf 7379481341585722294300) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332425) (lf 1144013272942362668) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852679251) (lf 1144037459110920270) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516339626117) (lf 109962437656611) (lf 17180262412) (lf 99516339626117)) (node (lf 1597507) (lf 9372080982320913285148) (lf 1597507) (lf 1597507)) (node (lf 8523604055) (lf 1080963977804906542) (lf 8523604055) (lf 8523604055)) (node (lf 68727329366109) (lf 16844718092) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12953313437) (lf 117659824472099) (lf 8781532974780047196196) (lf 12953313437)) (node (lf 15638012101) (lf 954868684722700318) (lf 15638012101) (lf 15638012101)) (node (lf 15906676933) (lf 1135019268364009548) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 1130534358420930582) (lf 3178765) (lf 3178765))) (node (node (lf 15772000427) (lf 123151745400899) (lf 9003074066341757288518) (lf 15772000427)) (node (lf 48933972254741) (lf 123157383282784) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057873069) (lf 1144024269400817736) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457357) (lf 1130522266879852612) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1543626759) (lf 107215269888028) (lf 1071938082556772360) (lf 1543626759)) (node (lf 1007679) (lf 1135006072613863452) (lf 1007679) (lf 1007679)) (node (lf 123159866671304) (lf 1080969475228827692) (lf 123159866671304) (lf 123159866671304)) (node (lf 139104664461525) (lf 10402881548) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100615985488019) (lf 107214464712748) (lf 17180262414) (lf 100615985488019)) (node (lf 97926681115943859833552900) (lf 810742501530239006) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 193520556818520) (lf 9298059828740921819182) (lf 193520556818520) (lf 193520556818520)) (node (lf 2089087) (lf 85222083428366) (lf 2089087) (lf 2089087))) (node (node (lf 1466531) (lf 123157516910659) (lf 9002983976757023670310) (lf 1466531)) (node (lf 12249124504285601153092) (lf 9298077834343338311710) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040927463) (lf 1135030263480287328) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 1130533259848810532) (lf 3473695) (lf 3473695))) (node (node (lf 129753983303844) (lf 1135030259721961539) (lf 9076870070726705397868) (lf 129753983303844)) (node (lf 134704738771093) (lf 138551351378044) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298240007368015970476) (lf 1080980471687282772) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3539287) (lf 972886381565771846) (lf 3539287) (lf 3539287)))) (node (node (node (lf 24740957888517) (lf 1144021518205829148) (lf 108856349163528) (lf 24740957888517)) (node (lf 2056363) (lf 963875883843239964) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 1080958476085739564) (lf 2056403) (lf 2056403)) (node (lf 140204310421719) (lf 91269867290632) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 188425) (lf 1008913530458210348) (lf 9002983966861419020308) (lf 188425)) (node (lf 98531217785703672605851654) (lf 7527055295275178770462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 8855401021365870575662) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304359002353) (lf 135250333057038) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8412526037914533249156) (lf 117660629778467) (lf 140751984590896) (lf 8412526037914533249156)) (node (lf 61028197523471) (lf 9298167906335885885470) (lf 61028197523471) (lf 61028197523471)) (node (lf 128108608430249) (lf 1080973873946427464) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359023) (lf 1130531060959739942) (lf 3359023) (lf 3359023))) (node (node (lf 104465350082726) (lf 7895918118056491204636) (lf 104465350082726) (lf 104465350082726)) (node (lf 103366625961301253300994070) (lf 139649252048974) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140203907735783) (lf 8265096218100487585864) (lf 140203907735783) (lf 140203907735783)) (node (lf 3260771) (lf 140754334302278) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1130537662458789992) (lf 1204359)) (node (lf 8929043885775664726162) (lf 819749700650762268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076770979996205891734) (lf 9297942734051098345516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419363565) (lf 9298239989218691383372) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013707411) (lf 1135014319085289502) (lf 140751984590856) (lf 12013707411)) (node (lf 12953575599) (lf 1144000075715428380) (lf 12953575599) (lf 12953575599)) (node (lf 16980353237) (lf 963869287981432878) (lf 16980353237) (lf 16980353237)) (node (lf 958553) (lf 17181138952) (lf 958553) (lf 958553))) (node (node (lf 14832345237) (lf 1135002771930857507) (lf 8707836062781040951318) (lf 14832345237)) (node (lf 57729259970569) (lf 900819991636017182) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 117660630548566) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 85222217875478) (lf 3293443) (lf 3293443))) (node (node (lf 128104447402149) (lf 112163272900684) (lf 9076861041537218084932) (lf 128104447402149)) (node (lf 102158438002440724053245970) (lf 105564794585134) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224444023324234301610) (lf 1080987068085960800) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 130852286480432) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 112163272884259) (lf 140753461534830) (lf 2483200005)) (node (lf 135801968320663) (lf 7895990175650529263644) (lf 135801968320663) (lf 135801968320663)) (node (lf 729173) (lf 954863188104085548) (lf 729173) (lf 729173)) (node (lf 16577880275) (lf 8265105231896812109908) (lf 16577880275) (lf 16577880275))) (node (node (lf 810733704834072708) (lf 112163273637964) (lf 140751984590860) (lf 810733704834072708)) (node (lf 680003) (lf 100066833711134) (lf 680003) (lf 680003)) (node (lf 8523603999) (lf 918839888777412654) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050675216444) (lf 118757658394636) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1581213) (lf 123158390014048) (lf 7969885242734605287460) (lf 1581213)) (node (lf 1663051) (lf 1135012669817847838) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 123157382692942) (lf 15369543845) (lf 15369543845)) (node (lf 3211535) (lf 140754333909014) (lf 3211535) (lf 3211535))) (node (node (lf 1417261) (lf 139651063988302) (lf 8707908156658962727000) (lf 1417261)) (node (lf 102762089264516544363790356) (lf 109963377967176) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104396091621) (lf 1008918479602712652) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539279) (lf 1062957274601717828) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4764917767) (lf 85767142006812) (lf 972859988789870600) (lf 4764917767)) (node (lf 1548467) (lf 918834390011314204) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 900814488709169196) (lf 778315) (lf 778315)) (node (lf 1135041812513980628) (lf 138005084799003) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118208171532423) (lf 900827139401121836) (lf 1071975465952673806) (lf 118208171532423)) (node (lf 125908377247941) (lf 7527046288075924013086) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843423) (lf 8265060175009817395246) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529086) (lf 137999849668622) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1315106069256880132) (lf 138551552819324) (lf 891820483057057840) (lf 1315106069256880132)) (node (lf 13758980293) (lf 1008893184392675358) (lf 13758980293) (lf 13758980293)) (node (lf 16577847527) (lf 1144052855897833596) (lf 16577847527) (lf 16577847527)) (node (lf 3195173) (lf 1107975678689460260) (lf 3195173) (lf 3195173))) (node (node (lf 1433647) (lf 1135039060579942512) (lf 1153056760375722092) (lf 1433647)) (node (lf 8117540287063797563540) (lf 963880282695057480) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826572574799) (lf 1080981571198910550) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473755) (lf 1130531063107223622) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9887652997285959254020) (lf 98966986539038) (lf 891820483057057800) (lf 9887652997285959254020)) (node (lf 8389107757) (lf 1144019868938387484) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 9371900847131911159852) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310323383) (lf 107762541953032) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5972860937) (lf 98967723819043) (lf 9076861015148939018260) (lf 5972860937)) (node (lf 118210990497927) (lf 8264925058224903012382) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 9298167915131978907694) (lf 1876163) (lf 1876163)) (node (lf 141304358904001) (lf 882790749048438804) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10847144907794593103878) (lf 123158390112352) (lf 1108015258624950320) (lf 10847144907794593103878)) (node (lf 12322920488879339945998) (lf 9372080983420424912926) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1080992019110461640) (lf 963882482657837132) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178801) (lf 1098969578946330662) (lf 3178801) (lf 3178801))) (node (node (lf 130854635823270) (lf 9371657643955939688476) (lf 130854635823270) (lf 130854635823270)) (node (lf 119311441748167) (lf 1008923975550238806) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203773452463) (lf 9298167929425630068808) (lf 140203773452463) (lf 140203773452463)) (node (lf 3211625) (lf 1062968267570511960) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597579) (lf 3391869) (lf 140754334580840) (lf 1597579)) (node (lf 103915996881045) (lf 7895981168451274506268) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 900818893063913516) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248952559) (lf 1080980466318344270) (lf 17248952559) (lf 17248952559))) (node (node (lf 7748434236364146507923) (lf 95668786282531) (lf 1099008059235991560) (lf 7748434236364146507923)) (node (lf 17114325175) (lf 8855401011470265925660) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 1144013273076580398) (lf 16980353181) (lf 16980353181)) (node (lf 1024123) (lf 85222083428364) (lf 1024123) (lf 1024123))) (node (node (lf 10551960965571011592206) (lf 12886376483) (lf 9076861016248450646038) (lf 10551960965571011592206)) (node (lf 12101532535098123517960) (lf 963870386419318814) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7852564549) (lf 139650863104126) (lf 7852564549) (lf 7852564549)) (node (lf 3482023) (lf 891797948437413910) (lf 3482023) (lf 3482023))) (node (node (lf 127554691580068) (lf 1008918473160097859) (lf 1153056757691367492) (lf 127554691580068)) (node (lf 16309215443) (lf 954858789789138990) (lf 16309215443) (lf 16309215443)) (node (lf 68727060930637) (lf 1144052856032051324) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260743) (lf 138005219033136) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 92369916755996) (lf 140753863925876) (lf 13221666949)) (node (lf 1107986125593821334) (lf 9371729701549977747484) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729161) (lf 1135007173199233068) (lf 729161) (lf 729161)) (node (lf 2007157) (lf 9371954913417183887446) (lf 2007157) (lf 2007157))) (node (node (lf 954862087519248516) (lf 131954482937968) (lf 1071938082556772366) (lf 954862087519248516)) (node (lf 1728707) (lf 92369580572702) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 1008911881324986414) (lf 14967038111) (lf 14967038111)) (node (lf 141304224719069) (lf 129752774836236) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123158188507292) (lf 12886392867) (lf 1153040262869221412) (lf 123158188507292)) (node (lf 15772262603) (lf 8855337962174994251806) (lf 15772262603) (lf 15772262603)) (node (lf 7047274567) (lf 963886880570130516) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 882795697320525860) (lf 3375389) (lf 3375389))) (node (node (lf 59926672416781) (lf 1008923970718318659) (lf 9076861052532334362712) (lf 59926672416781)) (node (lf 134704738771155) (lf 138550680289404) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507057627309) (lf 116561118134350) (lf 132507057627309) (lf 132507057627309)) (node (lf 3293523) (lf 1098986069473263684) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13356032135) (lf 963877533110681628) (lf 90163174998024) (lf 13356032135)) (node (lf 1564851) (lf 1008906382558887964) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 7896125292435443646508) (lf 1810635) (lf 1810635)) (node (lf 1135041811574325428) (lf 10401988616) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 963857191810515078) (lf 94563234840611) (lf 140753461166094) (lf 963857191810515078)) (node (lf 8412634141899923931268) (lf 8264916051025648255006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843421) (lf 963865983540903982) (lf 1843421) (lf 1843421)) (node (lf 141304358953183) (lf 108862053597198) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 99517145063557) (lf 112163071557667) (lf 140750642249776) (lf 99517145063557)) (node (lf 15906480325) (lf 8265096195010743402526) (lf 15906480325) (lf 15906480325)) (node (lf 16577781927) (lf 116561118937172) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 137999849750566) (lf 3211559) (lf 3211559))) (node (node (lf 61026184060943) (lf 6346391615862070296604) (lf 61026184060943) (lf 61026184060943)) (node (lf 9003002018649834291348) (lf 1144024267790205000) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826438324271) (lf 1135030264285593696) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408225) (lf 1130534361642156102) (lf 3408225) (lf 3408225)))) (node (node (node (lf 43432789794827) (lf 107215269904414) (lf 1071964470836232200) (lf 43432789794827)) (node (lf 16980123837) (lf 8855337961075482624028) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 8855446056262632734764) (lf 8389402717) (lf 8389402717)) (node (lf 1144050111280365750) (lf 118757658394632) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1269787) (lf 105564793585699) (lf 9076536757075279380502) (lf 1269787)) (node (lf 1035937878814244998) (lf 100067639017502) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892547) (lf 9372080992216517935150) (lf 1892547) (lf 1892547)) (node (lf 1157564759124345056) (lf 972862741596012564) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 127005338443943) (lf 138551552901244) (lf 8560181070686570725444) (lf 127005338443943)) (node (lf 1843405) (lf 105564660367404) (lf 1843405) (lf 1843405)) (node (lf 1080992019110232232) (lf 1144026467752984652) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3277107) (lf 140748629696550) (lf 3277107) (lf 3277107))) (node (node (lf 1369155862660497452) (lf 100066833694748) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 135804653084887) (lf 1135030262674980960) (lf 135804653084887) (lf 135804653084887)) (node (lf 1144046262788374702) (lf 1135019264605536332) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3244397) (lf 1098997064589541464) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 140751984877656) (lf 77978150488493595035746308)) (node (lf 1378164161560985618) (lf 963862689703706652) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 135804116164807) (lf 819750801236148268) (lf 135804116164807) (lf 135804116164807)) (node (lf 62129856946225) (lf 9371900864724097204300) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9961448981879698046982) (lf 954849988058832926) (lf 1062958370958917640) (lf 9961448981879698046982)) (node (lf 16980091053) (lf 9298077833243826683932) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 9372080991117006307372) (lf 8389369933) (lf 8389369933)) (node (lf 7986913385) (lf 138004547862536) (lf 7986913385) (lf 7986913385))) (node (node (lf 1269907) (lf 900827139535339566) (lf 1071939182068629526) (lf 1269907)) (node (lf 57729259987013) (lf 954862087652933662) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 123157517598816) (lf 1990851) (lf 1990851)) (node (lf 1157563658807279808) (lf 1130533258775068692) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 127005875364007) (lf 954873085252239432) (lf 8560262135479863541828) (lf 127005875364007)) (node (lf 1974497) (lf 963864889532268588) (lf 1974497) (lf 1974497)) (node (lf 109412288176133265261412394) (lf 1008922876978135124) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3522875) (lf 138001997414448) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3359103) (lf 1130538762238869612) (lf 872488965)) (node (lf 1098977826827436180) (lf 810743600907665436) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973401673) (lf 1008905284121002028) (lf 5973401673) (lf 5973401673)) (node (lf 1153054011731837160) (lf 1144031961552699470) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 99516339626131) (lf 12886278307) (lf 972867685371379724) (lf 99516339626131)) (node (lf 17248559295) (lf 9371954881531346681884) (lf 17248559295) (lf 17248559295)) (node (lf 8523620447) (lf 954863188238303278) (lf 8523620447) (lf 8523620447)) (node (lf 2056435) (lf 91269867290636) (lf 2056435) (lf 2056435))) (node (node (lf 14966841503) (lf 12080234531) (lf 1044925280483147812) (lf 14966841503)) (node (lf 15638012103) (lf 900825489194156062) (lf 15638012103) (lf 15638012103)) (node (lf 15638241477) (lf 963882482523619404) (lf 15638241477) (lf 15638241477)) (node (lf 3227913) (lf 1062934734277804054) (lf 3227913) (lf 3227913))) (node (node (lf 90068884478223274941366282) (lf 116561319460942) (lf 8707908146763358076998) (lf 90068884478223274941366282)) (node (lf 64327135158341) (lf 1144009974139043886) (lf 64327135158341) (lf 64327135158341)) (node (lf 68726792233005) (lf 1008916280579457096) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457353) (lf 1130512371275055172) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1543577607) (lf 100066498150428) (lf 675621309442588680) (lf 1543577607)) (node (lf 1007677) (lf 963869286773473308) (lf 1007677) (lf 1007677)) (node (lf 1008925627905638600) (lf 954868685662224428) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104664576213) (lf 9372026976508780085344) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5838659591) (lf 878297596391964716) (lf 972868784883023886) (lf 5838659591)) (node (lf 97926090784102505085681668) (lf 1134999475678314526) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348696) (lf 7896107279136445759534) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445872513900345000124) (lf 138005084798988) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351843) (lf 12214452259) (lf 7969876236634862157862) (lf 1351843)) (node (lf 42336231399437) (lf 7896125284738862252062) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798663) (lf 1135024765922148438) (lf 7986798663) (lf 7986798663)) (node (lf 3359007) (lf 1044925283906158628) (lf 3359007) (lf 3359007))) (node (node (lf 130304812884133) (lf 1080987066810892384) (lf 9076861061328427384936) (lf 130304812884133)) (node (lf 121510599237781) (lf 117660630450262) (lf 121510599237781) (lf 121510599237781)) (node (lf 9298240007368016167116) (lf 139650862661710) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3408215) (lf 140750642962500) (lf 3408215) (lf 3408215)))) (node (node (node (lf 111062084173963) (lf 1134992876326379548) (lf 140748494503944) (lf 111062084173963)) (node (lf 1466523) (lf 918839887569453084) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 954857684640317484) (lf 2056415) (lf 2056415)) (node (lf 7986798679) (lf 137998775795720) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675913) (lf 1008900880973791267) (lf 1098959680723877908) (lf 1543675913)) (node (lf 56630687948871) (lf 819750800296624158) (lf 56630687948871) (lf 56630687948871)) (node (lf 843877) (lf 8265096203806836424750) (lf 843877) (lf 843877)) (node (lf 9445881521099733975230) (lf 130852286480398) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125906229436549) (lf 13087801422) (lf 1062968266563715120) (lf 125906229436549)) (node (lf 43435743043599) (lf 9298122870339612098590) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584161865) (lf 139650863120510) (lf 7584161865) (lf 7584161865)) (node (lf 3375405) (lf 972868789379727398) (lf 3375405) (lf 3375405))) (node (node (lf 91277957943849737030778894) (lf 7526983236581629083676) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 65426781003799) (lf 117659019165774) (lf 65426781003799) (lf 65426781003799)) (node (lf 110620845065368920025317422) (lf 8265060189303468556360) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3162467) (lf 1130538759688732742) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3309943) (lf 1071984265065775208) (lf 1335429)) (node (lf 12282388627) (lf 1144006674798854172) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 7895990184446622285868) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1657386792662171696) (lf 8855446073854818779212) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5570207763) (lf 1008913529518686238) (lf 1062968266563715080) (lf 5570207763)) (node (lf 8523341871) (lf 1008892084881047580) (lf 8523341871) (lf 8523341871)) (node (lf 16980386013) (lf 918833291707645998) (lf 16980386013) (lf 16980386013)) (node (lf 974937) (lf 138005084798984) (lf 974937) (lf 974937))) (node (node (lf 10478164998020038606868) (lf 1008901980485607470) (lf 8707745990788493377558) (lf 10478164998020038606868)) (node (lf 57729259986953) (lf 1135006072748081182) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 112163072409676) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 140754333892628) (lf 3219847) (lf 3219847))) (node (node (lf 8486285992611741450374) (lf 1135017070347386952) (lf 8707908145663846449220) (lf 8486285992611741450374)) (node (lf 5704933395) (lf 1144008874627416108) (lf 5704933395) (lf 5704933395)) (node (lf 16040943819) (lf 1080981570527821910) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 138004279394352) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1130537662861443182) (lf 1409392645)) (node (lf 135801968418983) (lf 7527055294175667142684) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 105565331488812) (lf 6510288981) (lf 6510288981)) (node (lf 7986896979) (lf 1135039055815114830) (lf 7986896979) (lf 7986896979))) (node (node (lf 117108525670533) (lf 109962438402120) (lf 140750642249740) (lf 117108525670533)) (node (lf 565315) (lf 774711505488019486) (lf 565315) (lf 565315)) (node (lf 6376054815) (lf 1135007173333450798) (lf 6376054815) (lf 6376054815)) (node (lf 68727329366077) (lf 107762541953036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1581215) (lf 123157382692899) (lf 9002893903664964468772) (lf 1581215)) (node (lf 128107668906181) (lf 963875883977457694) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 1144026467618766924) (lf 15906676901) (lf 15906676901)) (node (lf 3195149) (lf 1130537656955863062) (lf 3195149) (lf 3195149))) (node (node (lf 11745452171) (lf 123158389325902) (lf 9076861042636729712710) (lf 11745452171)) (node (lf 64327403610133) (lf 138550546071676) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104127639757) (lf 112163071574092) (lf 139104127639757) (lf 139104127639757)) (node (lf 3490125) (lf 1044942876092203076) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617368583) (lf 900827138327379996) (lf 140747420631048) (lf 2617368583)) (node (lf 417835) (lf 1144013271868620828) (lf 417835) (lf 417835)) (node (lf 778333) (lf 1135012670757371948) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 10402881550) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118208171532435) (lf 105564659351587) (lf 1062957271447273486) (lf 118208171532435)) (node (lf 117111747322053) (lf 819749700784979998) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556802136) (lf 9371846805035894243374) (lf 193520556802136) (lf 193520556802136)) (node (lf 69826975227999) (lf 85222217662478) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1351717) (lf 123158390030432) (lf 1153040263003439142) (lf 1351717)) (node (lf 12249124496039062568972) (lf 9371864810638310735902) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577798375) (lf 1144037462735044704) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 1071946881670430756) (lf 3490079) (lf 3490079))) (node (node (lf 129754989961386) (lf 1135030264486920288) (lf 1153052362329145452) (lf 129754989961386)) (node (lf 134705007206597) (lf 139650863005822) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298226494919463764140) (lf 1135023667215827028) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3359067) (lf 972886379418288198) (lf 3359067) (lf 3359067)))) (node (node (node (lf 42333143932933) (lf 774708756708950046) (lf 118753161773064) (lf 42333143932933)) (node (lf 2056347) (lf 1008911880117026844) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 1135001672419491884) (lf 1728667) (lf 1728667)) (node (lf 140204310421687) (lf 137999849668616) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5972877321) (lf 1080971124496269356) (lf 1153040261795479572) (lf 5972877321)) (node (lf 98531217821732469624815622) (lf 783713201815928862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 9298122879135705120814) (lf 1892581) (lf 1892581)) (node (lf 141304359002337) (lf 1130485979774369812) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8412526040113556504708) (lf 117660629778499) (lf 1062977062656868400) (lf 8412526040113556504708)) (node (lf 12322920488879339946054) (lf 9371954882630858309662) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132506789388457) (lf 1144024268729729096) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457327) (lf 1062940781927301158) (lf 3457327) (lf 3457327))) (node (node (lf 1071961176664260774) (lf 8264852999531353325596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151126) (lf 1008922876038611028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192058031) (lf 8855392028460266979400) (lf 132507192058031) (lf 132507192058031)) (node (lf 3309923) (lf 1044953871208480856) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1108013062084804712) (lf 1335431)) (node (lf 99517816152213) (lf 864785696924467228) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 9371729710346070769708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175194349) (lf 9372026965513663807564) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161191059) (lf 1144001175226966046) (lf 1062977062656868360) (lf 14161191059)) (node (lf 17114341567) (lf 9298113862040845713436) (lf 17114341567) (lf 17114341567)) (node (lf 14832803997) (lf 1008905284255219758) (lf 14832803997) (lf 14832803997)) (node (lf 860249) (lf 17181925384) (lf 860249) (lf 860249))) (node (node (lf 990895282651873428) (lf 1135014320159031342) (lf 8781623039076013375510) (lf 990895282651873428)) (node (lf 57730333745161) (lf 918834390145531934) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852630117) (lf 123158188687456) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 137998776008726) (lf 3326211) (lf 3326211))) (node (node (lf 11342758052) (lf 954875284275494988) (lf 1153051260133146692) (lf 11342758052)) (node (lf 14430150867) (lf 900815594260594734) (lf 14430150867) (lf 14430150867)) (node (lf 1941613) (lf 1135030263614505056) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 138004682096688) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 117660831105059) (lf 1108019659154571380) (lf 4630683653)) (node (lf 855784546461073558) (lf 8264925057125391384604) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288969) (lf 963870387358842924) (lf 6510288969) (lf 6510288969)) (node (lf 16577880243) (lf 8855446078252865290324) (lf 16577880243) (lf 16577880243))) (node (node (lf 954848892909928580) (lf 13087604814) (lf 1108015258624950284) (lf 954848892909928580)) (node (lf 1614019) (lf 105564391850014) (lf 1614019) (lf 1614019)) (node (lf 15101321431) (lf 105564793847854) (lf 15101321431) (lf 15101321431)) (node (lf 14020088513050138345532) (lf 138003205521420) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1843357) (lf 138550546030716) (lf 8707755005684329529380) (lf 1843357)) (node (lf 5302231115) (lf 1144019869072605214) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 131953475846222) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 747687708499165220) (lf 3244303) (lf 3244303))) (node (node (lf 26941055131661) (lf 1008922871206674499) (lf 8781695132953935151192) (lf 26941055131661)) (node (lf 102762974726248130400632852) (lf 116560447733844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057823917) (lf 1080976073640771660) (lf 132507057823917) (lf 132507057823917)) (node (lf 3162451) (lf 1130533261996294212) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4765048839) (lf 107212853329948) (lf 1062931982679457800) (lf 4765048839)) (node (lf 1548459) (lf 100066027749404) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 7896107278036934131756) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135041812513980596) (lf 17181139067) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782210711) (lf 918828887084204067) (lf 140751984590862) (lf 118209782210711)) (node (lf 117111747289221) (lf 774706002561171486) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305049) (lf 8855355985369596788782) (lf 15101305049) (lf 15101305049)) (node (lf 14093884496544902398014) (lf 10402267150) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517413531813) (lf 139651064447102) (lf 972885277557686320) (lf 99517413531813)) (node (lf 15906480331) (lf 1080950779504345118) (lf 15906480331) (lf 15906480331)) (node (lf 16040911047) (lf 109964049170504) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 140748495478820) (lf 3227941) (lf 3227941))) (node (node (lf 26941189316623) (lf 1144046259834699888) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834406036) (lf 1008916278968844360) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826572574767) (lf 1135024766727454806) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539291) (lf 1062958374113345606) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9887797112474035109892) (lf 107214464598046) (lf 972885277557686280) (lf 9887797112474035109892)) (node (lf 8389107741) (lf 7822320292945868685340) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 8855401020266358947884) (lf 1810525) (lf 1810525)) (node (lf 140204310192311) (lf 138001863180296) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 729109) (lf 107214464729134) (lf 1153051256911921172) (lf 729109)) (node (lf 127008023044231) (lf 8855220868584682405918) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876131) (lf 9371954891426951331886) (lf 1876131) (lf 1876131)) (node (lf 141304358772929) (lf 1130511268542185492) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1324114368157466630) (lf 131954281152579) (lf 140753326932016) (lf 1324114368157466630)) (node (lf 12322920488879339913230) (lf 783720904437121068) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1080992019110461608) (lf 1008918478931624012) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3211569) (lf 1130537658029604902) (lf 3211569) (lf 3211569))) (node (node (lf 1071961176664260774) (lf 774711505353801756) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415315) (lf 1135024765116842070) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144046262788374758) (lf 9298239987019668127816) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3309929) (lf 1130533263338471512) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1071986464089030764) (lf 1335443)) (node (lf 134702322458773) (lf 8264916049926136627228) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401685) (lf 918833291573428268) (lf 5973401685) (lf 5973401685)) (node (lf 141303419347177) (lf 1144030862041055310) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 95668786454574) (lf 1108015258624950280) (lf 1220629)) (node (lf 12819226783) (lf 9298122869240100470812) (lf 12819226783) (lf 12819226783)) (node (lf 9298167940976408625308) (lf 105565331505198) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1040507) (lf 85222217662476) (lf 1040507) (lf 1040507))) (node (node (lf 10551960982613777399830) (lf 12886376515) (lf 1153052356557783062) (lf 10551960982613777399830)) (node (lf 13490512069) (lf 1008906382693105694) (lf 13490512069) (lf 13490512069)) (node (lf 7852564517) (lf 109963243012168) (lf 7852564517) (lf 7852564517)) (node (lf 3514795) (lf 1130512368188047382) (lf 3514795) (lf 3514795))) (node (node (lf 15570641062) (lf 1008918479804039244) (lf 8560262136579375169606) (lf 15570641062)) (node (lf 14430134419) (lf 963865989043896366) (lf 14430134419) (lf 14430134419)) (node (lf 68727060930605) (lf 918844288031883336) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293511) (lf 17181138992) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 107213659275292) (lf 140754334679156) (lf 13221798021)) (node (lf 1107989974220062870) (lf 100067639001116) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509781) (lf 1144014372453990444) (lf 123709622509781) (lf 123709622509781)) (node (lf 8389566579) (lf 9298239994716249522262) (lf 8389566579) (lf 8389566579))) (node (node (lf 1237015) (lf 138549740404771) (lf 747680004065902606) (lf 1237015)) (node (lf 1613893) (lf 954855490583167006) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 1080969475363045422) (lf 17114587295) (lf 17114587295)) (node (lf 141304224719037) (lf 138004547862540) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 303139) (lf 12886392899) (lf 9076861023945032040484) (lf 303139)) (node (lf 13758980235) (lf 9298059819944828796958) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 1008922876843917396) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 891802896575283236) (lf 3391773) (lf 3391773))) (node (node (lf 59926403915789) (lf 1008923977362178134) (lf 1153051261475323992) (lf 59926403915789)) (node (lf 119311307530389) (lf 139650191917182) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104127590605) (lf 117660629778510) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342675) (lf 1130537660042870852) (lf 3342675) (lf 3342675)))) (node (node (node (lf 108862792450183) (lf 1008892084880957468) (lf 891802890870751240) (lf 108862792450183)) (node (lf 1564843) (lf 1080963976596946972) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 8265060173910305767468) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 16844439560) (lf 2023543) (lf 2023543))) (node (node (lf 963870386419851410) (lf 94568939372588) (lf 7969669061156398088212) (lf 963870386419851410)) (node (lf 8412670170696942895236) (lf 8855211861385427648542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17248821465) (lf 1008901980485697582) (lf 17248821465) (lf 17248821465)) (node (lf 141304358887647) (lf 118757658394638) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229469349) (lf 112163071557699) (lf 972886377069330480) (lf 125906229469349)) (node (lf 15906611405) (lf 8855392005370522796062) (lf 15906611405) (lf 15906611405)) (node (lf 15503777959) (lf 117660630564950) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 882796796832153638) (lf 3227943) (lf 3227943))) (node (node (lf 61026049810447) (lf 6420178592157042720796) (lf 61026049810447) (lf 61026049810447)) (node (lf 1761367) (lf 1008918477992099916) (lf 1761367) (lf 1761367)) (node (lf 69826438291535) (lf 1144037463540351072) (lf 69826438291535) (lf 69826438291535)) (node (lf 3440993) (lf 1098987171132375110) (lf 3440993) (lf 3440993)))) (node (node (node (lf 25840603750407) (lf 900827138461597726) (lf 1098986069003108360) (lf 25840603750407)) (node (lf 12685058221) (lf 918820091125661724) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 9298167914032467279916) (lf 6510321693) (lf 6510321693)) (node (lf 1144050111280234678) (lf 138003205521416) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 237595) (lf 105564793757742) (lf 747680004737122326) (lf 237595)) (node (lf 8486466154191170060422) (lf 105565197156382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892515) (lf 12886393012) (lf 1892515) (lf 1892515)) (node (lf 1157564759124345024) (lf 1130522263658627092) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 100616656707719) (lf 139650862661699) (lf 8707755023276515573828) (lf 100616656707719)) (node (lf 1974477) (lf 900814494748966956) (lf 1974477) (lf 1974477)) (node (lf 1080992018976014504) (lf 123157516910670) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3326259) (lf 140754334040102) (lf 3326259) (lf 3326259))) (node (node (lf 1369155862660497452) (lf 105564391833628) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 122610110881943) (lf 1144037461929738336) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144046262788341934) (lf 1144026463994495052) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3309933) (lf 1130537661385048152) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 1106053) (lf 3457393) (lf 140754334449752) (lf 1106053)) (node (lf 12282405043) (lf 1008898685977493532) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 864786797509853228) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856913457) (lf 8855401037858544992332) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9961593105863866925062) (lf 954870333990141982) (lf 1098987168514752520) (lf 9961593105863866925062)) (node (lf 16980091037) (lf 9371864809538799108124) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 100067639148590) (lf 6241755165) (lf 6241755165)) (node (lf 7986913369) (lf 130852286480392) (lf 7986913369) (lf 7986913369))) (node (node (lf 1269899) (lf 918841538044854318) (lf 140747555078166) (lf 1269899)) (node (lf 40136939708425) (lf 963869286907691038) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 138550680387708) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 1071941933398343700) (lf 3162371) (lf 3162371))) (node (node (lf 127005338427527) (lf 963880284506996808) (lf 8707836088069808390212) (lf 127005338427527)) (node (lf 131956429390024) (lf 1008900885806055468) (lf 131956429390024) (lf 131956429390024)) (node (lf 16040960235) (lf 1080980471016194132) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 118757658394672) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 140753327317100) (lf 1409359877)) (node (lf 9002857884217955877012) (lf 819750800162406428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401673) (lf 1080962878159061036) (lf 5973401673) (lf 5973401673)) (node (lf 1990771) (lf 1080987063388209230) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670547) (lf 12886278211) (lf 107756703318028) (lf 117108525670547)) (node (lf 17248559293) (lf 9298239962830412316700) (lf 17248559293) (lf 17248559293)) (node (lf 6510338079) (lf 963870387493060654) (lf 6510338079) (lf 6510338079)) (node (lf 2056427) (lf 137999849668620) (lf 2056427) (lf 2056427))) (node (node (lf 999903581552459926) (lf 13087703118) (lf 140748494602276) (lf 999903581552459926)) (node (lf 128107668906183) (lf 918839887703670814) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241445) (lf 1008918478797406284) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 1130533258909286422) (lf 3293449) (lf 3293449))) (node (node (lf 11745468587) (lf 117653516173347) (lf 8781695123058330501190) (lf 11745468587)) (node (lf 64327135158293) (lf 12215287976) (lf 64327135158293) (lf 64327135158293)) (node (lf 110016382146554406048989228) (lf 1080973874617516104) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3162443) (lf 972885282054144068) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617319431) (lf 107214598799388) (lf 972858889278226440) (lf 2617319431)) (node (lf 516147) (lf 1008905283047260188) (lf 516147) (lf 516147)) (node (lf 123159866687700) (lf 963875884916981804) (lf 123159866687700) (lf 123159866687700)) (node (lf 139104664576181) (lf 9372081019704308629600) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836371475) (lf 98967589584931) (lf 140748628738062) (lf 47830836371475)) (node (lf 97926681079912863791333380) (lf 1144006674933071902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 8265042160611307880494) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445872513899808129212) (lf 135250333057036) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368227) (lf 13087719502) (lf 8560181054193896308774) (lf 1368227)) (node (lf 59928551710733) (lf 8265060166213724373022) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986798631) (lf 1144031965176905814) (lf 7986798631) (lf 7986798631)) (node (lf 3408159) (lf 1130531060825522212) (lf 3408159) (lf 3408159))) (node (node (lf 103365704237220) (lf 1080987063388209219) (lf 1153051262549065832) (lf 103365704237220)) (node (lf 134704738771141) (lf 123158188589152) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298240007368016167084) (lf 963886881375436884) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3424599) (lf 140750642700356) (lf 3424599) (lf 3424599)))) (node (node (node (lf 24740957888523) (lf 1135014318951071772) (lf 891803990382395400) (lf 24740957888523)) (node (lf 2056371) (lf 105563585888284) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 963864884029276204) (lf 1826971) (lf 1826971)) (node (lf 69826975260759) (lf 90170355646472) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 188437) (lf 1008900885470511148) (lf 140747420860436) (lf 188437)) (node (lf 47834057990151) (lf 864786796570329118) (lf 47834057990151) (lf 47834057990151)) (node (lf 827427) (lf 9371900848231422787630) (lf 827427) (lf 827427)) (node (lf 9445881521099197104318) (lf 138004682096654) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8412526040113757855906) (lf 116561118134339) (lf 1071975465952673840) (lf 8412526040113757855906)) (node (lf 61028197556239) (lf 9371909846634584522782) (lf 61028197556239) (lf 61028197556239)) (node (lf 13282160193960349040712) (lf 963880283634581576) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391789) (lf 1130522264866586662) (lf 3391789) (lf 3391789))) (node (node (lf 131403384971431) (lf 711654508266242076) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426780905495) (lf 123156577386574) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203907735787) (lf 1008916274136858696) (lf 140203907735787) (lf 140203907735787)) (node (lf 3195235) (lf 140750777180230) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1130534363923857512) (lf 1597573)) (node (lf 16308953267) (lf 6420241642551826022428) (lf 16308953267) (lf 16308953267)) (node (lf 8191327264458147414166) (lf 8264925065921484406828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1657386792662138928) (lf 9298167931624653324364) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3422740499) (lf 1080971123556745246) (lf 1071975465952673800) (lf 3422740499)) (node (lf 8523341855) (lf 1080949679992717340) (lf 8523341855) (lf 8523341855)) (node (lf 15101304989) (lf 98967724081198) (lf 15101304989) (lf 15101304989)) (node (lf 7852597337) (lf 135250333057032) (lf 7852597337) (lf 7852597337))) (node (node (lf 10478164998020038606860) (lf 1008913530592428078) (lf 7969885235038023893014) (lf 10478164998020038606860)) (node (lf 57730333745221) (lf 1144013272002838558) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852597349) (lf 12886376526) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 738675561106538518) (lf 3227907) (lf 3227907))) (node (node (lf 8486322021408760414342) (lf 1144024269602144328) (lf 1153049061109858372) (lf 8486322021408760414342)) (node (lf 7718232147) (lf 98967724818478) (lf 7718232147) (lf 7718232147)) (node (lf 16040943787) (lf 1135024766056366166) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 129752774836272) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 1108016360619688046) (lf 2483134469)) (node (lf 105015642742935) (lf 783712102304301084) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288981) (lf 918834391085056044) (lf 6510288981) (lf 6510288981)) (node (lf 16577896691) (lf 1144046255204073550) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136348821) (lf 109964250382408) (lf 1044953867785797644) (lf 117110136348821)) (node (lf 581699) (lf 783718704742776862) (lf 581699) (lf 581699)) (node (lf 8523604047) (lf 1144014372588208174) (lf 8523604047) (lf 8523604047)) (node (lf 14020088513050675347548) (lf 108862053597196) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1843359) (lf 123157383241824) (lf 9076680879959936892964) (lf 1843359)) (node (lf 15638143177) (lf 1008911880251244574) (lf 15638143177) (lf 15638143177)) (node (lf 16443547845) (lf 116560312827982) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 1130538756467507222) (lf 3244301) (lf 3244301))) (node (node (lf 15772016811) (lf 131954482479182) (lf 1153051260267364422) (lf 15772016811)) (node (lf 64327135043605) (lf 139650057699454) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127639725) (lf 954875284074168396) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359055) (lf 1044942873944719428) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764852231) (lf 918820090991370268) (lf 747680004065902600) (lf 4764852231)) (node (lf 94905178124558540946620442) (lf 105565331357724) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761939) (lf 1144019870012129324) (lf 761939) (lf 761939)) (node (lf 139104664330421) (lf 138004279394331) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782145171) (lf 105564659540012) (lf 140750642249742) (lf 118209782145171)) (node (lf 117111478853765) (lf 864785697058684958) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101321433) (lf 918829986730311726) (lf 15101321433) (lf 15101321433)) (node (lf 69826975227967) (lf 90170355646478) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1315075282931302404) (lf 131954483052656) (lf 9076861025044543668262) (lf 1315075282931302404)) (node (lf 12249124504285601153036) (lf 954849988058923038) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15638257863) (lf 1135039059573309552) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 1130534359360454692) (lf 3522847) (lf 3522847))) (node (node (lf 1062952877763674276) (lf 1144037459110920259) (lf 9076897092324469669996) (lf 1062952877763674276)) (node (lf 134704470204565) (lf 109962437705800) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298240007367613317292) (lf 1144030866470584404) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3391835) (lf 1130522267014070342) (lf 3391835) (lf 3391835)))) (node (node (node (lf 42334217674757) (lf 878296495940796446) (lf 127550328537096) (lf 42334217674757)) (node (lf 9224227824150015983770) (lf 1080969474155085852) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 1144008871808450604) (lf 2056395) (lf 2056395)) (node (lf 135805995245751) (lf 10402267144) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 729111) (lf 1135014320024813612) (lf 9003056024455457079316) (lf 729111)) (node (lf 98531217821735768159698950) (lf 7822203200455068467230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925349) (lf 9371909855430677545006) (lf 1925349) (lf 1925349)) (node (lf 141304359002305) (lf 738675560972320788) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1368103) (lf 117660831973462) (lf 1108013059601662000) (lf 1368103)) (node (lf 12322848423038629232654) (lf 9298239963929923944478) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 128108474212521) (lf 112162400485452) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506479) (lf 1071947981182058534) (lf 3506479) (lf 3506479))) (node (node (lf 130853629149350) (lf 8855148809891132719132) (lf 130853629149350) (lf 130853629149350)) (node (lf 103367511432038939215052822) (lf 1080980470076670036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140203907735727) (lf 8265105225299742343240) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342691) (lf 1130531064315183192) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1130538761970434152) (lf 1597575)) (node (lf 134702322573477) (lf 7527046286976412385308) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 100067639132204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419363561) (lf 9372081008709192351820) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013723795) (lf 1144021518340046878) (lf 1071984262045827080) (lf 12013723795)) (node (lf 12819292335) (lf 9371900838335818137628) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 1080962878293278766) (lf 16980353229) (lf 16980353229)) (node (lf 1693418338862825560) (lf 10401988620) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1302559) (lf 1144021519413788718) (lf 9076770944255903072278) (lf 1302559)) (node (lf 12101532535098123534404) (lf 100066161967134) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7315693637) (lf 131954281709680) (lf 7315693637) (lf 7315693637)) (node (lf 3416479) (lf 882790749182656534) (lf 3416479) (lf 3416479))) (node (node (lf 127554691580068) (lf 963882483530252364) (lf 1153052359644790852) (lf 127554691580068)) (node (lf 16309199059) (lf 918829992770109486) (lf 16309199059) (lf 16309199059)) (node (lf 68726792478797) (lf 1144037462869262432) (lf 68726792478797) (lf 68726792478797)) (node (lf 3211591) (lf 134150821412912) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 711654507528044572) (lf 1130538762775740532) (lf 4630814725)) (node (lf 1107989974220161190) (lf 8855220867485170778140) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288969) (lf 1008906383632629804) (lf 6510288969) (lf 6510288969)) (node (lf 16309182643) (lf 9371954912317672259668) (lf 16309182643) (lf 16309182643))) (node (node (lf 954862087519248530) (lf 123156577386531) (lf 140753326931980) (lf 954862087519248530)) (node (lf 1630403) (lf 900812295054622750) (lf 1630403) (lf 1630403)) (node (lf 17114603743) (lf 954868685796442158) (lf 17114603743) (lf 17114603743)) (node (lf 114852565098911132447113276) (lf 127553751547916) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15101075613) (lf 139650057658494) (lf 1153030367264423972) (lf 15101075613)) (node (lf 5167996939) (lf 900806792127774750) (lf 5167996939) (lf 5167996939)) (node (lf 7449944167) (lf 138550545711182) (lf 7449944167) (lf 7449944167)) (node (lf 3293455) (lf 90170355744804) (lf 3293455) (lf 3293455))) (node (node (lf 26941055082509) (lf 1008922877850550356) (lf 1153049062452035672) (lf 26941055082509)) (node (lf 102762974726248130400518164) (lf 123157517500512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104396091597) (lf 1135019269169315916) (lf 139104396091597) (lf 139104396091597)) (node (lf 3227987) (lf 1071964473856475204) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208417415) (lf 954870333855924252) (lf 1107967979624251400) (lf 11208417415)) (node (lf 1548443) (lf 954863187030343708) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 918828887218683948) (lf 1827037) (lf 1827037)) (node (lf 1135041812513849524) (lf 10401972232) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782145159) (lf 918828892922937388) (lf 140753058463758) (lf 118209782145159)) (node (lf 8412670172896167502018) (lf 7822194193255813709854) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345474265) (lf 9298077843139431333934) (lf 141302345474265) (lf 141302345474265)) (node (lf 14093884496544365527102) (lf 16844718094) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 95119098552453) (lf 109964048269379) (lf 1044942872669356080) (lf 95119098552453)) (node (lf 130305886871749) (lf 1134993975838097438) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911015) (lf 112163072426060) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 140754334023716) (lf 3309861) (lf 3309861))) (node (node (lf 61026184060967) (lf 1144052856904466556) (lf 61026184060967) (lf 61026184060967)) (node (lf 9002984002601856041108) (lf 1080973873006903368) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856700463) (lf 1144031965982212182) (lf 62129856700463) (lf 62129856700463)) (node (lf 3318163) (lf 1130533262130511942) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9887797121270128132100) (lf 107214598815774) (lf 1044942872669356040) (lf 9887797121270128132100)) (node (lf 12953559221) (lf 7896107269240841109532) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 9298122878036193493036) (lf 6510321749) (lf 6510321749)) (node (lf 135805189939383) (lf 108862053597192) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 729097) (lf 100067235446819) (lf 738672805482364950) (lf 729097)) (node (lf 1035945575462789314) (lf 9297942726354516951070) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925351) (lf 9298239972726016966702) (lf 1925351) (lf 1925351)) (node (lf 141304224686305) (lf 891797948303196180) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 100617059377319) (lf 131954483134576) (lf 140753461166128) (lf 100617059377319)) (node (lf 1679561) (lf 98967590600748) (lf 1679561) (lf 1679561)) (node (lf 8855486620552901755048) (lf 1080976072969683020) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3244337) (lf 1107976778201088038) (lf 3244337) (lf 3244337))) (node (node (lf 62125695688749) (lf 783718704608559132) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 1144031964371599446) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372026984762366017710) (lf 1008918473160114252) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3342697) (lf 1071975468972752984) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1130534364192292972) (lf 1597587)) (node (lf 846776247694688404) (lf 8855211860285916020764) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5973401685) (lf 98967589863468) (lf 5973401685) (lf 5973401685)) (node (lf 16175177961) (lf 1008923970718318670) (lf 16175177961) (lf 16175177961))) (node (node (lf 1946329107) (lf 107214062026798) (lf 140753326931976) (lf 1946329107)) (node (lf 17114325167) (lf 9371909845535072895004) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 900819992709759022) (lf 1826911) (lf 1826911)) (node (lf 1007723) (lf 137998775795724) (lf 1007723) (lf 1007723))) (node (node (lf 10551960982613777399822) (lf 13087801524) (lf 882795691481890852) (lf 10551960982613777399822)) (node (lf 119310502125765) (lf 1080963976731164702) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778560549) (lf 1008916279774150728) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 1130522263792844822) (lf 3547567) (lf 3547567))) (node (node (lf 15570641060) (lf 1080976073842098252) (lf 8707836089169320017990) (lf 15570641060)) (node (lf 16309182611) (lf 1008901985317683246) (lf 16309182611) (lf 16309182611)) (node (lf 62129722466349) (lf 109964048318536) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342663) (lf 17181925424) (lf 3342663) (lf 3342663)))) (node (node (node (lf 107763146588293) (lf 878296495806578716) (lf 140753998405750) (lf 107763146588293)) (node (lf 9076653868811560468630) (lf 105565197139996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764553) (lf 900825490133680172) (lf 119311441764553) (lf 119311441764553)) (node (lf 7852679253) (lf 9372026971011221946454) (lf 7852679253) (lf 7852679253))) (node (node (lf 2080563219) (lf 138549740724348) (lf 82466593488910) (lf 2080563219)) (node (lf 46734412161093) (lf 963862689837924382) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144037465621446814) (lf 1135012670891589678) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224653533) (lf 130852286480396) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 319523) (lf 13087801526) (lf 1153051257985663012) (lf 319523)) (node (lf 1053954476615417994) (lf 9371846796239801221150) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986864231) (lf 1080980470881976404) (lf 7986864231) (lf 7986864231)) (node (lf 3473693) (lf 1130512369127571492) (lf 3473693) (lf 3473693))) (node (node (lf 90673421238059478307651620) (lf 1080981565829988387) (lf 1153052360986968152) (lf 90673421238059478307651620)) (node (lf 134704470319301) (lf 112163072311372) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104127590573) (lf 123158187999310) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391829) (lf 1107993270875504708) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1188989884648439812) (lf 1008913529384468508) (lf 972867685371379720) (lf 1188989884648439812)) (node (lf 1564827) (lf 1135007172125491228) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 8855355984270085161004) (lf 1810587) (lf 1810587)) (node (lf 8523800691) (lf 85222083428360) (lf 8523800691) (lf 8523800691))) (node (node (lf 963870385950048390) (lf 107213927071788) (lf 8707538824106122330132) (lf 963870385950048390)) (node (lf 8412670172895966150788) (lf 9297933719155262193694) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843417) (lf 1135002771931119662) (lf 1843417) (lf 1843417)) (node (lf 140204310388959) (lf 127553751547918) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 125905424130181) (lf 112163273834572) (lf 1044943972181000240) (lf 125905424130181)) (node (lf 130306960629957) (lf 9298113863140357341214) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908841) (lf 123158188703840) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 1130511269750145062) (lf 3309863) (lf 3309863))) (node (node (lf 61026049777679) (lf 810734804814512156) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254343) (lf 1135019267558703180) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826438291503) (lf 1135039060378615920) (lf 69826438291503) (lf 69826438291503)) (node (lf 3473761) (lf 1098987168984891462) (lf 3473761) (lf 3473761)))) (node (node (node (lf 43432789794823) (lf 918841536971112478) (lf 140750642249736) (lf 43432789794823)) (node (lf 12685058205) (lf 7822338307344378200092) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 9371954890327439704108) (lf 6241820749) (lf 6241820749)) (node (lf 1112522164304265398) (lf 127553751547912) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 253979) (lf 107215270035502) (lf 7305658333195195957270) (lf 253979)) (node (lf 1035945575395639430) (lf 900818892124389406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990891) (lf 112162401321036) (lf 1990891) (lf 1990891)) (node (lf 1157564759124213952) (lf 1044920335634071572) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 127005875314855) (lf 139651064529022) (lf 8781541999571487998020) (lf 127005875314855)) (node (lf 16175079625) (lf 918828893258481708) (lf 16175079625) (lf 16175079625)) (node (lf 1925227) (lf 131953610063950) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 107762541953072) (lf 3359035) (lf 3359035))) (node (node (lf 167133284016174) (lf 900812294920405020) (lf 167133284016174) (lf 167133284016174)) (node (lf 135804250415303) (lf 1135039058768003184) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144045712696983726) (lf 7896161338824648720460) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3211631) (lf 1108004265991782488) (lf 3211631) (lf 3211631)))))))
set_option maxRecDepth 524288 in
private def p37733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51c91352e7a5ce021a1edc3cb08950f5e1eb845907b54cb602a932c8e6b1e64405873501090b7615a82dca66f4c3c97f82eca66b0bac999c08725ca1e62998c4ef0bf14cbe234846308194ace0b981ff0eb34acc3ac532da6164bfc98b45a78b02169a971c54f056e4b8a995c4d9078a112a971c32725c54ca627d84fd00414c9e15792ed261e4bfe97f879ca64b10142395277856e1534193927684630124985422d845a08c4137480d902e1f9c27546698a8a0abc97683e70f3a19a43eb880c831f051c0c75315827e011c98a53238b0e1722990c2ad00560b2298fc5870bf14be697c86b9034e47dc2e75313856a4c4a98ec62f0d72194a98dc73d0e8d4ade0d7826e8f1b4adc3c6531980564bd298bc13f262b151c0ba531380760cb416e531183aa05ca987c13f0a9205d2986c79d25fe05ca985c2af0a8a0f7c176530989c21122983c007002e14bc1e382dca60b001c0099303879202d2980d2290f2d4bfe3eb875ea5fb13fc2ff43fd87fa0fdc23952fb83ae05ca97cc6b925ef171c27f8652a5eb0ab428d83a90591105633d85f10a11104e209846108294bce02d924ea5e318bc2978508a5df0eac16447e5856a1f92976c54507ce0bb211ec7d70e4d08ee11d825b04794bae2918578806704f401952e98ca6082c2e752dd827e4b72973c75d25cb202c39a52e388020bf2970c00b000e036296fc00701b54b7629e805102e90bde15b82f68453056c05882258452094c112522780b6489a96dc3ff05ed196e19585250ae5038622e845705361b9206ec0e10026037232bc0910165173e32d84f10cad172e2e784ef0b954b6640f876990121da296bc53302d94b563178654a5a718bc2978654a5a30a5c11a52cf8122036a966c7870fed054609e802f037a0542965c09101711a0605782228cfb19f427c86809037093c40d88188323156c0c848318526490a3c2c831049e1e243c252c98cf619e4119840ea2df0e5c31c5169a2d245ba963c14903520082958c04925614b1600a8508a5871524175c2af05d54b06157805505d94afe103826ea57b095c13481c6a577051c2ab8508a28f011c0249146a57317f4390475380be1d4c95bc8170e451dde4058776a56b159c0b985fd0fe14ace40a8772a5630abc175879580be1e5440a8720a55f069c0f551df8d36477a956c5090d4a18cc23952ab865a15ca954c54b0ae9206e413877e9023206c38bc7170fb6131a38cc71910214a9e23d86ae858f0ab416352a5902a1e52951c13d02a11ac634d86b0a54307ac2fc529f8a9615ca318c6a50c614a7639787548c6318c423940338a2600cc0a9529b8c9e1b1294cc09101694a5e25e82a10dcd4a5635184b90cea1b92949c0ff0516020c08f52918c961914284528f8d3a198c368435184e6169435a434d869a11441a8528d852a1b9a945c3ed243e1d22363c4970d8d02ee35086c50d8e18bc2948508816f02dc00580ba8e1b00ec16c470b800a1c3438552898b1a0cfa17fc05905fd4a1e26486d7250b475c3ec473990261ce217fc2b70816156417f516fa2c61a348b751698d2a1a2c8b45283853e1ba2940c52505ad49fe29381930aed49f62898150a4c30adc930527b85361b8a93cc3cb088d49de1ff82fca4eb083c1375273840e08da938c01901b51ba635186e885f30adc17c526f856a051401e8020a4db0e542394ee79dce3b94239526b8a6600f416d47918fae1e42934c8170ea5499e317867e85f3100419182f8a4cb0c94931c54f24b14986200832305f9497e049826ea4bb0244910c039043a02e2032c10700c91d169108744a4b70adc17c5259856e0bea927c2b7249d49169228744a4af17440f852558e361d2a8f1c52d0b911abe34d86ae8f63478c3d852538b0e17d2928c6a30322155c2ad86e8a49f157417d524d8ab6063a925c1470321492604b80d8a48f024406c47af8f5e491641387d8814f02b40538020a487069c0f8524189220f4a91fc2b705fd48f691184c8a4770adc2ae82fea473051c2ae8190a46f069c2dc81cca46b0e541ec52338f1e1cbe405872ea4631bbc3758db4a45f209c3d747fb90161fea916c62f0ca548ae35086c6a453205c3c652278aba063a3e1c8270f85489639e87da8e371c6c3d84767903a1d9a911d1dd0fb548864138818a43f1c643e3521d8f221f5c3ab521b892e0d8290cc27923f91b8e35186e2a42f161c2e34825904a183290ac1a703d9484e2a68572a423069c2e08159039115f6276867a8af715ec276857ca41f13e427f85f4a41b13b427785f4a4171c7441052098b2a47f2412c825104e200a903c28f1625201e38d8806a3db09c48f65205a3ae2062901c69d095e174c3685201847e098c0fa51ff8292052c13751fd834e07328fdc6a1050a170c36451e58d36479239ec81d0e7947e60d391f782aa09f40e351f585720aec23951f3883a0e2c1da51f187160fb28f7c09d0c760f528f6c4890b3a1ad28f5c20723d3069c13e826ea3cf03f4244810ca3cb122435947e58a5e0b723b8c7510bfb20543ac45fb8bf613dc2fe471f8e3e1dc2384c7090fca13aa8f1c80910591db6404876c8ed7209c3b551e1872a0f528efc60d0d6a20148eec81d1035476e4138744a3b320bc3a6c7e30e99475e41388248e8309f40e4471d8e3a1d02266c4a30991132e266844d099547562c9826908e5) (ReplayFast.packedGroup 6 0x46ec88d90f325c64c4c8d6830723254f3684e93cd23954f3e075911aa79b0dac07591ad22364f2e02c9262a77b150c01293bca79314740a953c78676164a9e2c20704714f0e16487930e52017a9e0c32523594efe07890f2a77b077c95cc05f257205ca9ddc05727394ee6075909ca76f15740c65393a72611229dac70727671cac03b53b1805e06dc95153af89da49629d6c4ed02d14eae13e91fca753149c0b453a7a4d24e963f98566a7470eac16453a1809a075429e92b2a64f152c993539f8a3e4a8c90e82c8a73b1544293939b831e06340b591eb02d14e66299816aa72f09740e653958a6605a29c9c4dd23a54e4601b8152a4a31b6492842c5806a0b121dec3c507794d660299358a71f156c1199266a71b1f64263538b85220aa29c4c4c70f4e1f6a999c04f267a076c9995387840e087a9c2c55b03194e0e107916ea70306bc284537f879e0b7a9bec4f70b8949f62a9927ca6f702fc38552338a2e018401881bb00ee48cc16353678e624d9a9bcc4c102754dde2a585210c2215d2162c3ab05894dd614d826e8d83123436053738aaa48fa9b8c48b07a51fa62c387e8a6df02a404d536d8c5e4d6a9b5c51b05914d9e05f8084a6c305d497f82eca6ab2f4c0618ab6a68715248ea470f8e1e021a8eac1d523a94cde06182eea64f185c2b953258a9a4d02986c4e5058d1c3e972870ea6034c0417647e5879e1f9297cc4bd024d4bc619e80649e7f3cf479f8472a4030a5c90052ed813e1c2a973c5fd261d4b260269354a58714f40b952b58a22159a955d2ff261d4a6e2908572a3db47b4961528f8a560b6a93ed20f0cf14946907935aa3db1e7c3b0c76102e54756973817285fb157417e48278a524be204cd1f5013110562a98414903b156c96448178a7a4ad240ac50d2649204e2a0930c8cd3014c334480b80aa4cda404c14724a1200635391d48ff3015c9b047ef80864d523f6c60526851fae02393108fd30ad497847e380aa4c9a3f0c2af25d91f5e09e927c86a31a6c1a847d58d424a6a3e9c4ab251d1f3e29292aa821b03f4086411f81fe047a35bc69b0d6d053e09e814e82a704f40a9410f81fa043a088c0fd0221042e07e810a858b0ab416242cb855a0b2a090c0ff0241047607f811c823703fc08d4171827e05c2176c2af05d905ce09f81728da71a7436946d58d3a1b52368c69d0da11f3634d91ec8d671a6c35942e9855e0ba2177c2af05dd1ad634d86b48daf1a7436b4789861e4d9a3a7c7890e9d1d0e3c487428f5b1f8c3f047878fc61eb2102c78704091c563c387148e531e1c394477d8fae1df2389c7d70e251e763eb879c8e6f1f5c39b47ab90121eaa3d2c8090f491e8e40987a28b0b20742c247a7903a1e9a3b1c81d0ec51ea640e87a88f6b209c3da477b90021dea388c8010e21069640581a48e5b205c3964781902a1e0219cc81506711c1e40a87068b0b1fe42c244eb8fde13aa3dec7ed09d51eee3f584ea8f731fa427544558faa11523dbc7d308a91ed63e684548f4f1f3c22a43938f7a0e4a3c1c7b707251e063da83928efb1eec1c9477b8f720e4a19cc7a70671093e3c1824e8ec71e0412742058efa0812388c77b040906963b181a4800b1c44002470f8e1e0012383c70700091c4e38980048e2b1c5400252f78d7214a497b53698aaa0bda99ec04f26794c3e02a930e84630c2c11852d7828a4b5a8b7c6a522dd054628c8150a5870154961528985724a22363c6a10d8d4a4e25892928e1b0ad4386528d8d464a3217cc05905f14a0615a9280a4c30164930527f8aa249fa04dc105013518e63528638836305240d846e18d461b82372c6a30dc91b9e35186e6831b051c0c6418b828e062a19fc2b9067d0456080811482db05140b6416b828a05aa0b3c14502cd05a60a2816885b30ad416c42df856a0b7a2c9c6a70b251b1635086c48d871a8436146c18d421b0217ec2b705f9084e0a5821287430aec1d041278206049a364c6a10d91479613a91e485b70ad416d42d7856a0b5a926c05724991f9e2ac87e6a52b0a6c94a52978d464a5a91cc05b247149ae15a926aa3f7125c8fd41d184c6097411b41cb839609540e852ef861e4bba9b3c03525dd4d962aa9258a6c7161c2e251eb852e47aa9b0c09126c11d863c38760a6c308cc06f535b8aa64d6a95ac13f03ae181c95a47c788aa1f1c1f6524d828e08cc926535f87ce359a96dc55925b51efe40e87bea6bb1ae432a52ef855a14449775359855e4d6204cc63108e602641d042c9855a0b220bac13f02e94c3609f933d03be4c329adc6d90cf1064602b81470466064298ec52926394d661f082eca5f704fc97d47d188aa1f1e3e388130fa14d5e18f9258a6ab14f498853538a2214dc30385668e2f1c5c3df53518b0e4d3e36c85f4a69b1624239534b8fea1c9e3eb872700bd48ee02d923aa693161c9a3c6b90b894b3639492cd0acd4d169668728a64b18242b3440988124c92971c05925c50ef61de84728fff153c17dc2b705f51f9e15b805908160bf22f2c5e509d61ffc40b87e685f70c0417d5287894a4a1a398c8150e614d0e0dd85170692169a3acc75903f54ace09f92b2a62714941e493128eff209c3bf824ea62304fc98853418c5e19e299bc3e1266d4cfe29085870c22172299ec54106d60baa99dc08325614ce627f85f8a66f0abc2a49336a44f)) (q (ReplayFast.packedGroup 6 0x82a40c4a50d3a03f423e87a6a8ff104c20b8395089551f61ca843f07a551ee0bf8198a8c30874a305479835a07c2a18c479286151de2d985a90a1151d6323864d0a1151ce25084a51bad51c691284c8a8df4914265546d823e51ae92284c6a8d312942538b34a6471854991546782ee07ba2c4c589067d519614386c4a86f126ca1b546384aa09440bc81eaa8c314c40b641f389721b920f7c1f304ba07ba1a8c47910220d429b0c33526c1517e1c587b4a8bb05dc11d545b8de251662f79450a8af0a5c0bb945583a207b2a29c52702d9514614f86e6a89f05340df418b8ab6062aa26c39d0135512e03890b6a89309ec91541e38346020c0f154478baa511614784b30dad510e29681688e3f020c0f1871f06e54fee04e93faa883121435a482583ee20923b7c1e30e9a1dbaa1fc17703d950f623b842d098550ee298852d0d9150e621683b48383068c0fb81c08d6f169424286b6a86f0a1c9155435890a0d42a19c09d076550c619a834e883b0e2c20e83eca85f02f41f6542d83064b42a15c5b50b561422a04c4ab2811502e257940aa727208c9c946f7850a1bdaa14c1a7053e07c2a13c4b1051e502aa12c155043d508e2a88572a843175436b541f82aa0652a0ec2070445506e29582dca833197405e823aa82f166c19a86b50f0f1e1c1a55415866a0d2a37bc48d0ded504e29782daa823155c0c5540fa3ae1b5aa06c18303d51f063a187c08def1bdc9fb540b8ba61b5aa04c6630da9501e258808302415016296816aa80709d424485950d6950060aa93fd27ff1ae40e453fd82aa08829fdc63b04454fe619a8372904b175441253f78b7248aa9f9c5bb0399209641286d6a7e349541b952d98b3a1f3496c81bea7d3476408f53e58ab20bda3d8c7b106d94f662f186d6a7a31b5c3d88372a79f089c9dfc26303914eee12e81c8a773120432186b2a727190c8f25391852607c21ddc3bb08e51ece17183ee8e3f1c7c3d95361869e4d5e3d5873e8f0f1e1c4105339867e11ca973c1c723a706ac2e251cf87aa0f448e2c03b251d46ee05e865d047143fe0bb81eaa0cf149c0b3505197d2020c5d0504f80b2496a028d0ff00a20154029904e80a343fc833805120a143fe0228047009243fa8d6c51f2761464629185252321464e2a48172a2e71e54176514f8ea64ec289ec0930425446e014875327e943ce2a586170ae9436625b86e4a16b18642bb509d875e4daa3f2c3dd26c11c9e393875e8e1b1c6c3db4095812a453c9dc870d0a9214f48d691c500b24992386c7e5213a4364021870d232600ac02f87210bfa02548a7931122e51f963f287210bfa427404a914f21b2010c8b981d502e11f963869193213a0c4c8e2802b21b2010c9e8470da16a43cc01d911b238a4b9c3f291cf0e1a1a3c8dd470da2364714879803b25ce1f948e7850f012a453c29e909d21b20f2416e8533227a1c343ad91d2a5cf0c0497352ef89f24ce2973c095229e427486c911b238a14f49ef87210bfa474e3f59172a23743cc98991bb213a446c8d6830b012a453c86c93df25ce1c8288dd0f306424c4c8dd909d24c60164076911aa1e74efc84e5025804e0c449d147018a664f9235ec6190cb5025684e91730d7a44f40148095238a436402193d10e4649a407b80f1237643cc98991930a3e4ec485a46bda13a02548e290252046064c9dc93d927750fe6299803d273507a601c8531043a05aa04ad09d279e43641fc8557008640948119393235a016c17d9357232600ac02f8723245249a491f9259064646ec97792f521e6473c8e993910122025404984110dba13442fd81e903ce09bc35e82a70e014e46288909d00560b241d19221272244f29ebc7c507d14d5e1fc8557272646b402d869526ad4e4e84e93e923764fc48c993d7213a0c3429d90d90086017c39092a505da0f741949392a7e34fa48dd853b213a0c3486c80430056144402f87230e4248a495282c905da0e8c1ee91d327db137422353cfa13a4364021860127e24f3c9f991ad27da427402193c1227a00f429993f706520b729fbd09d07924efa9f9d3cf27e60c7c9f653f58a264ec29e7c601213a464c189802b00be08f43fa92b50a7646b41fc855700b61a548dd909d247e10049e753f380b60fe42ab9258a7e30fe48e2861723a54fbe391926902a54f6601c93bea78314ec18680290a264f829dcd3b92235472e27f84ef0cb10fe68e593c1238a42d41fc93d9227a45cc9f3c5130a6e181c9d393b0a7bf0094021805ea7b3472c9e091c527be4fbc8dd93d9047a1fd49f353efa7821a548e253d9a13a4f6402190d8a7db4fa48dd53eb88020c7c17e53e981ee42729ecc3f927b242729f3c3f923964f048e285370ace4ad4285850f2326473c19483c727cb00f416e53e3804a017a9f0d2cd00bd1c3693493b122e50fe638683f922351c369e091c5213a0c348d6831505f246ea1fcc3012782471484e830d235a0c548dd83132326409481180e521e60f2426f870d088a0d4c1ac83f387f20fcc23953df8c0e45ca9abd35723754f7628893d2a7b70f2438653d980be4f5e01290b4a7ab00ec3f253d385920b1c23f838b069e1eac3db539d83264e7297dc54325f54f0686c93c121694f362918572a78342748b991cb03b6010c012806127a21c84398808706d64f049e653d1a13a017c07b80eb01e2) (q (ReplayFast.packedGroup 6 0xec0788eee9187230c4648e6704ae09a40e68321291e1814a48924b033e526c3928777292e3b3aa36c4a728d9526e011847108ce117c236927700be012402280f71e7e3c3c9718f40a4ef03c407b80eb1dde3d04787803b25c63cec1838f3ca4972dd40ed8ece9193232412b8269039a0c84461948f292218140a887550eee0802464c25704d2073419088c3291e524422f846708e211b440080231d42395c28c92a30ea217f4a4d88c91d4a011c97d48c98b021814750851900464a8c93487f30ea204f4006800f04ae0994a508eb70aa2492c4648ead055a49dc38486270a12148c2b68221184d49de29f85411d8e3abc93b949891933a8409e800d001e095c132803b0a4a087c28486271192300c384853f0bbe3b1c3368c2aa94314dc2b38313061a0c547568eaf1d6600ec9f58e9b01ca3a72a4dc25704d20734a518b74a92f076c0fd548fa9223d3475f81510eaa1cbca47803b1d0e3c1e0788f06a91f3afc011847108be040c1b08fb706923024569847108ce117c236807700f23b9a461c32104ae09a40e68471020a117c083926f06c2230c7db8ebf069206ec5bf815b18393bce2a8818c9187117c2388107020a49bc1b0832104ae09a40e688c3291e06ec77983491812408c604846704be06342ad86e918c6178c62b4ef38376181473989071eba06342ae85511f423eb41868b7d07062e22483c1d716e9230e01c8107020a49bc0ad948f118639cc46bc0f11de523161ff8238918706ec40bc34918390c8612b8269039a11c4082825f08be041c19088d7028a0534937949f293600841b082b71186241c0dd88c51d7e3ab47578ea5102e07b430281d71d6e24442b88e57060e2412483c2b708be11c41b082690202097c75d901d1f663f54a4b81ed1eda075c48380711081525e2a0803103263a0c80483070092017c30393452569230e12b8269039a235ca4d832104be525c80e94a103e2230aa50c1db1dc5525e12b8269039a117c2388107020a235c9378361028a0084a4d814d0642097c46281ed2951235e190825704d2073412f88d7294207c4a488105020e230ca5294a9203a3d240eb8f6d028e525c01054a9918604140839023028e008415a94a8a94b230c75f94a383b63a5aa48d4a329223aeaa50c8d70642095c13481cd08e2041412f845f020e0d8415a8021028e07b481188c32946528475d54a3836e06ec7a45023a046076c0ea8f6ea04711c4233845f08da3b4446ec1d71dcd235e190825704d20734238810504be117c0838f8f1d523e4c79b88d7037a0d8415a8021028e07b47ac88c310db077c76a432184ae09a40e68471020a117c083810320463e3c754949b1e6e06f446b8361056a00840a384fd10da3d6444c832102a23e0c3a8854900aa17f40b988dd01063b5246bcf37037a041408388d706923dfc15a8021028e13d4a5182daa9373aa47c78105020e051493780211efe0adc1a4851700623e0ca5282c70f2639bc394949aa94b0c1c73754a19d4a3a5c75081d50372230aa4fc105020e5292811d49f04ae09a40e69023020a041ca5081b903763a840a280210376041c08281b91d4249bc22f847106c23a94134825f03d63a5ca5581d50b4a241aa55c50109f63a94134825704be117c0f58e970bf2075430d922b122952960b4814509e60082a50c25704d20734811949f2942117c23883612949235e082810711ae236401054a584d2041412f8107020607ac46194a90042237443694a511ad52a608188df11b221bca52c0831db20d2474b54a38656066444c54a184ae09a40e69023020e041415a8021113249bc0cc850309fa09a412f86192541527e12b8269039a408c08281071d763db4a508021028a13d427e8f49036e2264a518fb306423f54a52949f0eb649a49fa9009294f18642b954a5828a0cac0cc4321a4b20c840cc54a384ae09a40e68f6d028a3d2475d81b7113246b43a885fd293e3f549328198a93f152402a949ea943095c13481cd20463aec7b682b71faa01542a482b51f6600c4741830700be1c842fe949fa6223b8aa4ac55f0339408e0828107028e155c01082b5056e13cc28094951d763ecc7ea8031292e3d240b481931d06402418980490a76144402f823d0fea159c300868b0bea409c36c9022a92f0ad47d9851f00620adc7ea8e83060e525aa4dc04900bd525622f8471056a0d8415b88c50372146446c94951d5a3abc01b949b1d6e182429d8305293b4e9c3eb549b88be11c415a836103722364a4a855704ae1864476859b11de1b249e6832f1cae526607b8eb2a92b06e428c82b7056a155c12b845f005e0d247d094951f5a1864476859b11de1b249e683011ce6525e024914ea92b06e415a860911da186c7e248c589e60adc15a88c5037623641a48f3b1f4205a40c98e731f5a0c34304949391a60e0c47648c5820a04047568eaf1d42145c0b481931cae3adc01583130c1214ec2b387f324520b241d180f1016a3a6a40bcebf1d76143412b8269039a3aa4082825f020e3a940f681d7118606e4750814524de008475682b71d5e015418288169187041408388c511860082a48c1b91d41523e01c8e5701e23a6aa46c0c302351f5624982810fa9522e0bc817b247d5226038810ea6af11e4038810f26ae50c2a43c52b0a520f42a42c6a70b1a11caa41c149028e07aa066c0cd01a6) (ReplayFast.packedGroup 6 0x38c1198c598d163e62456c6bd00463e1c0ba81510a1613b4295852d1efe3e2c73783131e6e22b43ab8152915b08f402f8049008a3e0c9308f128d7b041c0828f870d7a008415b8f8302ea3e2c0a88c511efe0c1473780490a223aa40188c5907464f0a44cc105020202d235ec15118a23dfc0ba8f8b1d5209a412b8145038e1af41898e6e8d7b05140a38101033222b444c86bd1075316608281011cde03c405a8ef098a314ac19483ad86b60b6a0bac1750c3a054419683ac9163187c2b946bd80e20ddc458461d820a041c994458380920c44391872124524a9498c930b1f2e18bc7cc417582ea0eb673780f71f0d05d60ba8f7f1d520eb42a585510a9e3e4c7ac8f831cde015418393bd1da90eb60a8832d8a42187c197857282eb0544290803b0b060cb41d681750ae50eb67788e6f0a6a152c2a8854f1f263d647c1804701ca3c4c19083dd261e1d7c3ce82ef06d63b52190c1050206036a0bac61d1f39054612b8269039a0c841678f8f1d520eb47bf8583007a00ec77880230d7a3e2c79b81510eae08f4737832902ea1ffc7c18049061a017a3ffd2610ffd05d67c58f3702a21d442fe8e6f0a6a31441868f830aba3d64023817498a33cdc0de8e6f020a040c5be80e528f6036478946bd807a3cdc7c78ea902a21d442fe803b1de239bc006800f18a21af47c1855110034c3c7ac46bd8a4a3cdc7c781510ea2146409e8ef118a23e0c35e82af1f1e11c4233845f08da20047c985090b021504a514c51a5c61ffe0728f128b0739bc01d87ff1de10eb61678ea91f1e0c841d681bd0b063cda3ffc0f31f0d0eb61678321075a160e01c8e6f01e23bc21d6c45f08e20af41b082cf1d523e3c190802304ae09a40e68e6f1e6e0d2428b815116fe1d5c0cf8791058e0c0418392631f050b3e1678e83059e0c842c18fb300463aec3ff8f4900720eb246ac3dd088d230e19193648fff46b43ab823d118640243ff8fd500920c1c02f48c3a35a1d5c11e831311851ffe8d68757047a1ffc461d3df1dc5160e01d8e83075b03c4781433981e63fc2167c3390642230c1d68e571cf60b3c9b28e770b060d24a478e730a32318493487f321e639fc304853b0612159a2c1c3ad11860c8412b8269039a395c19c82cf26ca39dc73d81bb0046160ca478c610eaa1cbc72d88c980c201da2c1c47108be0af4181836118a10b3e19083ad1cae11c422f8583057a0d241b082ce8b070c04a478e730a320cac18e8e7f1cee182429d93a702a10b3e1808321075a095c13481cd1cae06ec72d92330202285c739803b1cbe0b3c0518c5886730eb412b8269039a0c844618e490832395c0dd802308e203ec080845f0206232415e82ad0a2e0d241b088d5142e2b4c26f8c5d1cb6129c23e84c500c248cc3ec807706021cac39793650f1e39dc1658ec30e0e0e343da858306ca0ce2464c32111860eb472b81bb0046523c739813d0076318419493651cee0abc7618e5b00c22322761c04f1cb5318628c93b091934b3472f43ad91860c8401183ad11923abc2aa8c6129223a8492c8301063a0c8c7568eb308664e7a630c0391d36155492c832301e63aca464c3ad11860c840118e9727c23adc2a588c9060e0c2c7568eb30c321f3a464c02327c23adc024805f0e461c8491492690bfa232463081931d4a152498848c99d4214644644c6180460414083926f00723ab474d8517204a427475992eb1d852326a4892a31d410eb646183210046095c13481cd075a23246308edf27c30124304850d061a14ec9f04c6180920abc0dd802300c2317c6308fad007a00ec7a28eff027a0544966c7510eaa1c1c397809f00e53186183923298bf1824286830d0a764b349ef48c9919206ec7e8860918be00ec9254c5f88e2117c1b08fa106920c4c62f838318a12326238845f0aaa4964180831d06460d8446481bb1db23b7c1a486090706317a464d2331f5a1a547d343ad919214649d88757047a230c190802324ca0eb48a793df11af012476d43ad8c32095c46b854b037609a40e683ad060e0c2c6308fa7007649de0788efa98c318642a5845f04ae1b240a6847104ca088493b8c1d0f9e0d821d6c45f04ae1b2428c93b10eae1e440dd802304d207347ee83ad08e2117c3e783611f420d24165864318c10eb67ee814d04ae117c132846d1f960c447d0803b044e3bdc1ea83ad1841235e28c93b10eaa1cbc2a581bb0046148c46b80770006453c18094a691af008c46b90f38a961af246bc3490a32152c30c93cd06020c948a780491f4123260dd832104ae09a40e68471020a117c08388c921e60654937803902b60d8460e834911ad49de613859b185143ce0dd88c304ae09a40e692772936148c8798f54a937152c238825708be1b245c58f550c2e2e242cd8b7f06c20ddc2928576a4ef230c12b8269039a11c4082845f020e49bc29383610376526a464c1bb11860c8412b8269039a11c4082845f020e49dc464926f0a4e0d84a4dcb7f21e60d247e248c99d9e018446452778326230c0dd832100463b3c030861924ee1c8c396807706923cec195949aa4ef010c011927700bd526e1a0838709c63d52464c1bb0046526c391872d00ee0d244645233869248ca3fec7fd0f220b1aa51c6270e1152869348774a91f39cc01e8e66918709a412f81f111854bae19792eaa49703c477b48c99e76)))) (q (q (ReplayFast.packedGroup 6 0x28ac76c47558c0e095c132852b18a20d6c01d82d7078e089c3aa8eef1d9628ae0db93f52942525a3aac26904be07c42af81010eaa06dc76781db145601c46464a2ba69627da3aac6070eaa49a49fa8ecf03b6300a3aac77501ca525c0fd8ecd27d6408a0c8c47108ce117c2368f3f1f423f647e581b727ea14ac628835b00760b5c30387551dee0f1c3bb8fdd03f6039434281d303ae3c6c7f181911ec1235e38680331cae3a1c7338607036e4fd43aa8777292e396a386c0e300660544134810504be041c93788d71d0e39cc30383051cee396c0f881db020e04140a282b7004240fc38648d7820e0414937814500660544189830d1f6e3e8430382b70042235c3108fc491af3edc134825f03e23b640ed870d9742056c64b40e38066041408386951d863bac9378f51004a1c340718e4d0a76012402f87230e4208f491492a50fea3e5c72a83dd0fee3edc28882c90746137c22347f7a6a64cf476c40e38e1a3b0c01986951dd63d44083810524de235c5158e550fee1ca40714a2b856e00cc134810108ce097c081832325b64964374855d03da408c26f8cc3199a331c6648ae914561a742e9828f08fa4a1a72acff726a63e9a071c02527be017c76e804501c63b32726c025020e04149378fd91f424d4c28887f324520b241d18ef124951c3634a8107020a3bac937870d115a3b0c0198f51004a054429688d71c9a39544618f170aae3d84023805f1db61c842fe87ee9e2f14442c3802526a23f8c78b872324520b1c1a086850b8a1ae47ee4f17a7be3b6a72ac6951d863bac3868107020a05147e582b7004200e493b4e4d8b0e14b40a2846704be39347e582b70aaa142491f85f50cd61b92726c8c31fcd22b67d388c31f411c3676186951dd63d440128107020a49bc46b853b0092017c39092a51f2e0f74386810502063f149288fbf0fc2036c78b470d9d8600cc34a8eeb1ea2009429d92b10092017c39092a51f2e12a41ee85fd0e4648a417081510ba2041c082926f0a5a235c2af851105920b1c1d1847f07160d041a2870d0fde22b4198900309c60e1a456c5870b8a39342ab85f50b92174413480fb04ae119c12f845f27da1b1472a86e50c5e1ed426f88ad0cb21f648fb84c3117139367bd92510d723ddc3428f728e1b03ec1b98e4d0e193d46083810524de05442ca8eb31d5a00ac9718ebf11863d44757853b009245ca971c0330c0e4b8a7a8c02b11863d447574eeb80663b0c34a81510b2a09a412b81c72652181c7758eb31d423afc01488c31d5e14ec024805f0e424a947cb8f511eab3ab47a9c52b1ea53d46024853b1c9603ec958805f09521c8c9148e9706ca4f72775c0332652181c12b8269038e235c76186950abe05440129335268e14ec024911b00be3d047a68f550e461c8491492a51f2e0f749a483291e76144416483a325ee49447a886851dd54d26082810301b63c3c0cf9354a66b00cc238846708be11b499a88c31e9a446c0218ee6a653235c0198ec30d2a157c0a89329004a4d249a3939f266b4cd47a0539f86462f5c9a5d24f03314d2629d804925d6017c7a0823d0fea159c95a850b0a1e3cec7a8832906b64d161e382d6a6533acc750851300524c744618ebf0a6e159c9a29328a68f11c4233845f08da3cfc88d80431db54cd688d80431db94ca602f804526514b8e97182b7020a041c0a2802100724cce74d80e52653038c74e52e3820a041c757931d0a7601249378ead00564d2c95a48d79d864b8c0a886210c2a1804019847108ce117c23688d7263a4ca479f93e71fb14ca630092eb1ea94c767508eaf25d701249e048d782a218540198105020e49bc46b8ead1d7e3abc015935300924d2a46bc107020a49bc30092eb1f6e3f6429d88d6a5d7041c082926f0c0214dc46b8fa1206a3b6246bc025256a1fd411e93df11ae017a971c1510c2a18040198ec30d2a157c082810725c63acc7fb853727ce3d049378fa7256a1fd411e93df1db94b8e0a8861500660c8c134825f24b218742ae81ed20462e540cc92cd82b6322a761c1511d8640fe3108e929d8740fc7618e870066181c34a8e7b06463a1c134825f1cb607c40ed8cc8a07f00cc7618e871cae39dc81cce5b206b0184812c36b26653b0e0a88e93204a39cc34a8e7b1cae00cc3098587118639dc29d90331d1e40d4761810502061f841768e6307ba036a81ac0310a221e5c9149269058e4fd434283411cce3a2c2969346a067184c2a99350a05f013c99a50259cae00cc0a88269020a095c083926f038e399c9f38e870b0e40943098e92a04b14ac1ad85c89ea70d6c9914eeb9d8e3d4c88d80431dd53e767ce85570aa63dda7ced02f0ab63dba7cbc04905d93bc60828101007202d2724ce8f26a23a4a630cc61205640d49a8903898c314a4456902f269240fa456c5290c5e4c748198f7b02eb161c95d403382ea3e2c34a80328fff0ad415b83308d7b3dfc1d6c52b075900ce0ba8f8b0d7a22b47c3815104d2095c22f8033060239bc189830d1efe3e0c01e803b06b6071c77882d7078e1ffc27b85cd0b92188436240e3820a040c20080da806705d47c586bd00463e1c0a88e6f01c600cc02f4c5982c2071a019c72324d248a401180331efe144416483a318b21a447cb931d1f3900ce01e803b1e6e00cc77840e3820a040c0248047008a3e0c7ac8f130802) (ReplayFast.packedGroup 6 0x49bc0e38f45036e4d2c5ba470d8066038c0fc8e7f02a2059c2818eb71dbe403477f8fad0e1a493c7b4470d855a01840218025027e4ef497d83110eb63fb438582f901163c82281ceff064603cc7f6415181c607e40b3826904be3f440f880e303f239fc0b3900d1d6e00cc281814702a23eb4183889e82a300cc75b815104d2041412b8107056a14ac937835b0042071c01d870d0ee23fb4185889fa06a3b7a3b8c32926891c3677f8f45036e04f402482af004a095c08082652022089c28e93b1183a284404f875100d21c1a281c16701c607e480685411cfe01240198eb7004a09a40828257020e3da40eb81730ebe08f402f83071f5a49bc0e38f45033206dc48341f982ce00cc0a8826904ae148430f8503038e1c3472b8e870ee2235c73b81f920711dc67438107020a49bc134825f0aa2153c2a6861d1cd607b40ab803903ae1dc4413c32f0af51dc672f8e8f1cee39cc233845f08da39ec20683d307560f7c671470d84ae09a428181c702a2187c0b3803304be07c44138771065e1c3493f902317291dc6413803304d2059c12f81f1020e041412b8503038e49bc32d81510c3e11c4233845f08da227c29a85510a9e15348118e4d14561ba43b88ba517422e642e98ee6913f00cc134816704be07c4083810504ae140c0e3814514560634811889f004205845c74e4d9d4a3dbc7b090351da1227e811889e9457059c019826904be07c4083810504ae140c0e3814502ae05540c98021204623d246bc145020a041c15b83250042055c2bb482782a2187c180857b0e1b054430f825704d2140c0e3852102ae18742b9465b804a00ac756450382ce09a412f81f1104e140c0b3815106ee187c29080332846408c0a8865b0e1a140c1bb837b24ca235c30f8905832a15ea46bc105020e051446b88ad120a2e54966802091af095c12f82a9065a187401c861f0a42117c236832d0af6112c27c815b26ba0f62413c5030202040c1bd813a8a07054430f88d7020e041429085c90a02140c010802309ee196c3868167104e00e42b98301065e0c9451587230e4248a49528e551c9a03dc7d34e559fba40ac99e8ee89c9b427498c8efa904f054430f845f04ae235c08381050a42172428085030042196c080826508da00fc1108827065e0f4405b4ccd9e9a3cf42a092b09457017c02480f71f95235e12f882702a2187c2e586b904ae04040818381055204ea413c1510c3e14842e484f70ae51dc602187eb0ebe08f493288ad00bd196e30f852106b6172427b865a8e1b059c7438e5700661c3473585431cb6018402691d506d6499473b470d8066059c0a885210c3e395c38685cb0b8e13dc08381050a06140401087711ce6235c1bb8577020e04140a885210b8e140c280802109fe064c01f8e93104e02c432a48d7868200c40c681931cb6399c03081b70a3e4ec4461d29d00ed1dc6743826904be1dc472d81f103b6095c132818d0326399c11081b718051dc67398e8b0a363a1c134825704be117c132846d1cd607b40eb8e5b009a1dc401c8e5f07b2088c66647719cd6399c9d8877125f51c367398e870c3e1484134825f0e1a235c0f685210c3e235c73581d71d261ae474588c30a9a1a2474748c3828a39cc22f846d1d16230c515803902b6397c1ec8ccd875e3242515c61f0a42041408380210a020b142e448c384ae099483388c3293d235e2a888d6918700e4111470d9d0e1c3474986b91d160cb43498e7a8e1b399c29a85510a9e39ac73b81d700aa46b43b8817283f30c042b9416782a218540fc870d02cd22b6456830b060e3e9a456cfa106223f2a3cac029004a3a82386c5212646152c162c3770ae5059e0a881f91ea6038c0198eb71cfe3eb401281671e8a46b43ab823d058a4f7c76f42c586020c1c9b28fd082cf39fc30a852d0e1a059c29a85550aae451c7b4805f0f2a1c820b3c5870c2a14b42e3932302ce22b416280431dbd0b1629693230682161c30a85c71ea63eb4233825f00be1c8c3909229254a0b1c272851b20221ae45158eff058a3fb44618fd11f2e0f742fa85f90dca05dc9334a2b80725182456cf6906ee011c9b2805f1fa21c842a487958bfa1fac76f4167828a095c22f826508da527c0b3800f28ea1424362934f0c7107e60a880e3006609a412b81c7115a28ac75b81b30c2a14b438681f9004a1e542a9935120311e567f6852d028a18542c3846704be0994236901506423f4415b855526ca14242fa86390dca1ae41bb85c4864301243ca823083f300944618fd1009207e429a861d00723bfc072805f1e421c8419092a507ba3e5a0fcc8c31fa20124012805f19921c940e9877703f1332630a931e95d3152c2fa4a2b8a96054430a825704d2071c2968575032618542c3854b04d2097c95048ad81c6054430a825704d2071c296870d1cfe49942a5852d0c2a22b473588d7832615d2456ce77115a39ec9968e8f20663a4a456c54b06591c36083810524de0c049b2870d253e39fa386c3010e1a0c1c94f8fd08e1b0c0494f8fac81c70544134810504ae041c071870d115a49bc0e38f52915b0c049b28755062a0c4c18688ac8eab39dc1828e728e1b038c180803302a209a412b870d038e235c18a8313061a1d547598ead1d5e0d6c8e293328eab06443aa8fb706b6471478347558c0e2ba43aa8f4114563b72574c6071e76)) (q (ReplayFast.packedGroup 6 0x15c79282bd08e2117c9ac8ff109be2e3c1b08386971f180430c92b5201128ae7c78f6d1d0600ac483803300823b8c0ea805f102f205c39049079d060c1c7ea86698066016433448d780ea1cbc39242eb860e0baa44fc105020e051c02d80208ea71d4c951489da6260394781489981da3c9240bc5fd02e1202e259811e8f3352440de8f368f1f00e4a4f4779891209d435a47759f160c347c1477186260c547d3475980b64eda3aac4890d691cae08281012605053e12b8269039a16ec12f803300b607ac02c86010082040408186150c42053c811802503f62abc4fb889b113a2e5c3ba80690e1602fc798470da63a3ada0a7c03300823a940a78ebe8cd303ac79240018002396a273d3510175053e0eb875925f500067378033000239dc02d805904be09a40f58e6b03aa053c12f8265046a2e420a7ce6f0066000473b805b1cd6075412f826903d6395c12b814f0a9e139c0e68e8303760c943348c110c0a3a1c2fc84ef0ae519a63118e9289cf053c30f80011cee053c192814f0a42000473b854f0ae5053e01980011cee016c0ce4087a4d60d6c0e64001810e202c737800103b63a1c2ab81d30ee239ec1578e5700c200cc003826904ae09940a781931cfe139c2998c5106520b7498381cd0792088c0b644e785c239cc27387550e19053e2ab803300ae398c72b8e6f008211c4134825708be09940e38e67036e053c72f819f262618641978e73279a038c1108e8306c2205a0a7c02f036e04f404587070ea2053a043ce6f0002395c13482570206021c0e38e67036e189e55680831701061e1a287b4810f202c737800103b63a1c0e99411010e39fc2ab803300ae398c3b88e7b05c2395c00b81871ce61d5427392331d06161c29685f725761b2c313866d0cd23a3a043c033000e09a412b93a926ee0732000c0870066202c0bc87711cf6395c0c38e73006200020c3ce571cde00cc003826904ae04041328c5106524c1498381cd1d0606ec9ca822716ed00060198e6f1cae1dc473d880b00ae398c043817904d2097c0f88041030e005400380170e560ddc000472b85c2139c73984df070e0c0419792331cfe3a0c28885870e561d443c593f5113e399c1d1852d113217140b58e5f28ea4274745472ba54a1f8472444e79ce6185430c8e831cfe1d5491940019ce600cc7378e5705c21dc473d880b00ae398c043817904d2097c0f8804100020abc030800708e2117c1a0837d06c21e3c3cc88c90e561c1c273813d058e1de473347998366241a3c7c78b0f1e1c1c397813d00ee399c0d994428003137c0308041000e0404000808b1cbe226498283cb074639cc745851b113e4d9c3c54779a4fe1d5473f47378efe1f62043c0331016015c7318e5700c201040818a2b010e4b943cc87371d0e150499b8aec8e6f00cc0208e5700c2021c39b8779101639bc2ab88d7263e39bc72b826904ae073474181bb181528ae3b88e7b0066202c02b8e6305c2395c737836b1d0e155c51580e71cbd28ae26f80070202226498283cb074639cc74580310a36227c3c7872f0eee235c98f8e8303760d2446448d78c0218540fe81bb1d05227e73982c905960c043aa83411cfe18641c3480b8ee239ec17082af1cae018473780330082001c134810104be39ac0f5805d027e15240ea80bd09be4d0c1b4836b1d0e202c2fd889f02e61d6c91488d705c628ac72f8899260a0f2c1d18e731d1600c49b54a2b8e5a00b4385809f00e601d40d981bb036e0d047418e670a5a4c8a46bca3319d211f426287dd0e7203e401692ec913f119c12f80d708061b945c8819d032a149c19793269017180495947718066227c73580571cc60f8420c846708da0b842078e571cde09a412b81030ee2074c0ed8e871016073474181bb15b2020c633480b8aae33223b8c033113e39ac02b8e630832119c23682e1081e1dc40c1880b07c2395c737826904ae073474181bb1869202e134825f03e200cc0bc80571cae39bc020800711ae202c483c1b72886399a405cf531ce60c0c73183e10832119c23682e1081e3154405933f0661235e134825f03e218542c38033030e05e402b8e6307c2395c0208015000e005c12b845f04ca11b40d981c70a5a4aec0b5880b0b8a51d431c93510d89202e1a0835b1ce600c418188c90e561cbc952878f261a0bb23b8c03300ae398c1f0841908ce11b4170840f0ee23a1c1b58cda8ee300cc02b8e6307c21064233846d05c2103c73785570ee239fc1848cc5070633ac98f86091d051dc62ab803300ae398c1f0841908ce11b4170840f1cae39bc40587711989227e019816f04be09a40f58e6f0a92395c0308041262247543af836b0f3a3a1c40582ed26160f74747889f1cfe1a3c745936d1d25227e30c85fb0db23a4a405c309060639fc8798e728ee30cac30c8e730e1b4c7c9198e828c3b0c2c405450389c61b1217dc50109e60e0c1bb85c883f33adc0db8f4482a30544756416788e2119c22f846d1d5e06dc79f4151836e3cea071c5210c224a7a019c0e30066059c0fc8eb7201a39fc0a885030e1a3da402392fb0eb61d7c934823d1dbe0bec30e803b00723eb48d68f448e1b0adc0828107028e1574010803b00723eb47a291ad0eae08f476f82fb85f64f7a281c15101c607e473f80331d6e059c8068269020a095c12f81070a0607c476f81db0e1a) (q (ReplayFast.packedGroup 6 0x1c99e8801061a0b3c233825f259239342c386150bf217ec1748f9d0dca1a141908f731eca1ae462885c51eba06061a081678a220b1a09ec0330082001c1678f8b1d6e3b7c012870d00be1c842fe813d1e42015c7b485490fd504f61678f8b1dbe3adc01980070e1a40d48068041004a017c39092a5018e053c05e87e100ba40542ab813d03a640642c386d90c2617da09ec2cf000e1c3481a900d0aae161c020852d002a005c09e81b302d218540a8c1790bf104f6167858700c2009412b845f00be1c8c39087250e5a4a943bb80770fc207ec1a090150c0203ee27385c4818f053c0198041059e09a412f8103257a1e540c8805f0e461c8493492a502ce0abc0a881d303d6060c0f8805702f203ec7c58f451d6e3b7c790813d229e06dc030870b09ca2ab406382ec81f70abc01980410f2a017c3908731254a4af429d82ed01f63b3c7508f0f00c2021406388a30e0d03ee019804100be1c84952853b05da0abc3988723027a03ec76a8ea91e26018438580c7010903ee289853b059e03ec88d8e4b1d2e22747aa41679fa23e0c0b387d71e7905460198151033206040208795059e053c0c8805f0e424a94179862710da4bac0fc911b0c0e3afa313ccc9059d0bce01981990302015c0208795059e053c0c8805f0e424a943919269002a3e2c7a28eb71dbe3c848d6914f206a1f847d6851d201a40543f4901083234af401980070eea1c341808fd11d5e0c4c18a8fa11ea606420a8c795257a053c0198007059e040c0a881f905e61c340b38edb0c4e2dd2386c30d06160c1c7f68c511f590bce0a7879502a207e42388467257a00cc020810108be11b402f8721254a0bcc480870d10da3cfa480c9f716ea2e541c0837704e22e7c9ab8b968e1b00cc020879500be1c8c93481f90e1a175c0fb87d720191c3695e80330082040c386911b036e189c76f486d9d9e4cf47a642f38f2a2e045cc8ccd036e07dc38641f98eea3e0c76a8f8b1f2614dc1b592b082a3053c3ca92bd0066010416785870c2a3d4c0a887751f163dfc02f85110e4648a416385f9068213b49914151829e0b3c95e8f530c2a174408081f913ee2dd4138816702a20c1c5c98b9502720ddc5cf8b9726ae2e620fcd2bd020607e43868b89158606dc8288ece83f3040c0fb8aad16f60a2c09c8b87020227d423e8103155a129c233846d09921f648ed91d7023a51145bc80bd01862e345c28675082d053e019805b029e066412f826903d6010400382cf0cd21dc40fc8f691e6a3d6475282f31eb91dc618e83ac83f300cc02081f91f2640347a68ebf1f6e0bce189911a83f31e5495e803300821cac3af823d00be0bcc0ef8b750ee2054418981f88ee33e2c1898f7e8e57150c97d886d02e5053e019805b033a053a274c31d11310bce76f83131db1053e0a78f8b1d5200cc76a805b1eb2010416782f3277a1cac7c942f386020c4c44c8f7e829f00cc00382cf0a5a05a40d9816b04be09a402d81eb00b20404132810309d21cac8118aaf13ee12c40a78901172e121c3b88ba30b5e0bcc2ac823f17211dc608089f7059e09d44838b9f09be0e042718b9511321dc480c4907a47a1ad2179c10113ee2e5c24382e1002a005c167825708be099423685090b8a191c36284e30c720e1c5cf865d09920bcc191831d0fb22e741e887c317360e2c20d83e89203170c1bd8ba3173e122413a84cd24461ad244cc35b24d51cae12f803304d2016c0f58669059d13a6167803304be09a402d81eb09d2408c334c5870aaa18542fc44e984be00cc134805b03d62e621b4ce4d1eb10ce61b5902e85d3154c2fc42cf9d061cac7d982cf1e92147c01b93ef0cd23f54024872b1f660b3c7a48037102e0ba2167c2e9059e00e47418f0306d23f54191833886d33a0c174830106d23fc419790090a76226439092a51f2e0f7416780391e063a0c0038105020613a244cc2e9059e3a0c0248023102f0c0402f44e981ca036c7924369859e3a0c01c8816859f0ba41679009065e13a474142cf9d0605141748105020e0b3c7ea82b7064600847f8805911310b3e024853b0e563ecc015851105d20c0472880fb1d763b8c9ef92b10e461c8411e836906ca0dac91485fd254a1fd480e82c9058e3e5c2b38b8f08fe0f741c587b5100624047b6860d059e015c8138f2524a21f8404a49018fd6183244ec0490056017c95887230e420da41b29229254a4f4c7cb481781e63c0a395c2e91d060ca4274c0f71fe10ba677184e91eda0ba44838fb30066001c134825704be09943958f2500b23a0c7ea830d061640247f89313260e205c0e782271f1e07ac0ea94911805205e989826904ae09940e6822325ad1cae74189071f6600cc00380e501da3c0c3958ff089d30ba44838fb30066016c02b8fd51d063c94186830b201222747f842e9920e3ecc019800704d2095c0818e83102e016c02b8ee31faa3c947c781cd1d7600949ef80610e461c8495284e902fa0ba458944e996fa4e54a4842e9855e01040be817905d21c2c274933b12010ba60638c9f01060ba240bcee31eda3a0c01980411f1e3aec0ea881727bd241e0198a2b1d0600ac7c78ee300b63f54483804100be1c8c3909269254a4cf480e8ce309ca14ec804861924fe3d24a4892a299c700cc515805b1faa3b8c4838e830056010402f8721254a4cf480e823d0fea) (ReplayFast.packedGroup 6 0x4cc2741c80900ae049a73fc26304aa09a472b4e7b84c609541104e779b16030c58e49c9841618e2475c221044600e40b448e791ce23ac28449c5938a27242844e738b3a3172737c209004139ae13e91e923fe082c284476fa5260a2c3b74e6789320452731c63b044d31863398c609cb709fc08082071cb5397e19d833d0361396e14f86a30ce619b472bd1ff270209ba72ac20b04dd394627884ed0cfd393613791ff03561422725c057101139260b181ca9bdf006406f46338c661422671c4e705d24a5a666c1610395332625e82a10dd1327e2f9850898c319b42844b9d83564f1a5cdd1e5013a18ec1eb4b978be24f1a5c7c29904dd2e1613e8b81815e04525bec59b28812dd60ae819e962705540cf4a2b84fa058c0d381c88bd317a42f68508904b0a34412490384ea4b62480c69d250d05ae24a816a86d30c141b448b184e24d5a190c30b064122b623b943891470a34a1045838942160a175c04905d5227e256948c913b09f49fe4783806a4e8a026c04d26211df6159877c8f030acc3c1477b85661e0234fc2b30ef50e4e15983928b0b1a7c2c2420582860812388c1430e2106960a081a4913709c43ca46d589661b52272c27509c9226629091908d6f09cc35b486d88064e3a3f0c0530fc107ee29781fa902700f49ca48018936519217ec05b05f91fde01e92d68fd70a3c8ed91d70fd51fbea13928509991fae25986d5023a197405e84108fd30a7c2f9817b24291f5e23c84c88f2b121ca444777a4d6071a0b5c52d02d602b605681148dab0a3c36a477584ea122439e91dd021a4fec8f244818902028c13a810c8ee305dc968472b896e0a6c37247258de64a32386c27d020247ac22e81148d7b128423e84c68cd33ad475984728cb74a2c08e4627895a030c08e4611898e17de94286d48b07106c8f84541852e43fa273c4bd05421b92272c489021d0f862e186c6875b0a7c2f786e286bf0a8497c435786ae0d7c23943698a7600ac288843308524c041644325808e4b0a0fdc03b26fd07e62a6857882a310ec21c84291bdd053e35c802789ba1bea000c027000103ee02a814e81c7015440940c7806e147c9514027859e031c30f82cf004e031c071855106024a6a071c2cf018e009c18080e3059e07e401380fb018e0da41d681fb02a2075c19243ad9ec20c1c6288f5c86d30cb44564325804e03ec134825f03da0b3c06381f9065a07ec0a8861f064a0c1c7b0804725f61d743bb85430602148423384df1db600cc75780610ae611240ff805d23aa153406b85d30dd232ba192cfa100923d748c9875f0f3a0eb47d0804906023b641b582ef07ba4c247e241519fb20c1c1858fb718a23fda07dc0c7004e0b3c290854f060222c2013c1fb03f20b3c0638269020a097c0838027056e227c19281eb0cd2408c481802100b2097c13481eb2046099411a8c9e804f119c013845f08e211b416780c703f20cb47d08eaf03f60da4019804100be1c8c93491ad1e7e1c8439885fd055a09a412f8edb02a201847ec81f10e56076c7b080850326015c44d937b1e35009e06380fb004a009c32d8e9b262652621b4c32d0cb50bce00b92c481f70b3c06380fb02a3152c2c3861104d2097c95093770a9618442c38151006503ee1b4804900be1c842fe803303f6031c179805707c2150407d43e18092017c39092a525620bb42728f2907c20cbc7fb44e586d63b3419783e11db90eb62a085491edd0da616780c701c6012402f87210bfa07ec290861f28460bce17083692046464a0fdc2cf03f207ec7c182f3018e148430f832d1efe0eb41978f8700563e0c024846708da00cc02f83210e42160c7cc85fd0a9a4c3c2ba8f5902fa015c207867e875b0b3c06381f9065a3dfc01581fb1f060bcc024805f0e424a940718f93267a3b52196c32b07590bce18083070d7907ee0fc82cf03f60bcc7c383110ee23dfa179c0c70a9e0cb416741fb9daa0adc0fc889f1eb2011c06382cf03f63e1c19380e31f264ef475441fb806601640768f1283f3001c019419188ce097c37686e6829f15248f6413d8a26054a07dc0eb1e51031e0a780c701f63f4476d8f831d5e0b3c0c893df0e4217f49648f610e461cb401280610a5a00cc00a8007002e0994236813d0b0e155c95d86150bf217d40bc816b02d206cc03b83410b8a07ec7f3413d9d5e3b6c1678fd9027a0646180831311323e8209ec2cf27be08f43fa93531f42314434a8fca81f70b3c063852d029e00cc0208007027a0c3429d819100ae07e4012805f25621c8c390823d24521cb495287f505e63b5476693591dba03ec7728c510fed03ee02b8ecd0ba203ea179c03300ae0b3c2968015000e005c132846d00c20dac07d8f290b0e155c30a92bb0bf217d40bc816b02d206cc03b83410b8a3cc40fdd4750db218e207dc53b008205bc167852d002a005c12b845f0fc24d647ce81fb05e63fdc7d38fff0b0e18541ad80fa85e705bc7ce8007059e31447db8fbf0c2a4d447e241fb82de14ec00b8511256a0b1c164860106820e8c7ce82cf0d2231820fcc0eb1d39064629d830d0066010400382cf04d2097c0f581910cb600947548e971d4a1fbc409875f1d7e1e742c3861518a20bb41748eb307be3b1a0c8c033061a010402f87210bfa06449878ed083230c34019804100be1c8495285fd0e4648a412f826903d6))))) (q (q (q (ReplayFast.packedGroup 6 0x56c01f537f840e0a6c11a536f84124dba9bbc4a728d6046a9aed26b26b94dd63288220a6d711ec23e847915094d9e324916ea6bb0f4c10e83d0a663192447543bb87860eea726c27d1c992a5623d847d08ee2a52991d33126454d660a38194a6af1cf444d535184fa4f3a9a7c52b05ad4abe14d866d255d4d2e253946b02394d2663086e8a68f1a8c10393749b8f10842168dc6a68b190c953534388f611e45a551ff88f611e46db4e6fa3fe39bc137514983b607548a4516783be459a99fc4f909da194a854d0a9037a448a99dc4c9248a047a99bc4a706a14cd6145946c9c0711ec23c84771c05026e08a802108b2026a749c2230c5e3f5474953338f5a132a1f4c4a107d137be0088deea6632f2c1398b7aa653141427d867ea6472f0c9dc8bca9d87475c0d382971d854c7628284f30cb13f761508fdc838301c42cf81c0a6230a2c313530d80ae103a966c49325221b123aac27523ba4b343aa530b8a62195297cd2f91a95435e86a869521ad4c2624a83d2a60f12e43734633a3ea18cc2394fdd82061a8c8ff8fdca60b124c915530381fa03fc4f653018506399a97ec495050602b2924c05724914a7614b929ca5f3190c69e514383be450a97bc039038d4bb6836906f061241aa956c5592559446e27c92fc9f7f0a3c7df94089db30a5c0bb828f09661dc476c82369ce739cc7078c7d0b3e390a739d11b0b3639ca88dd11b18f50f8614283e0a5cb055c0e352e3850a09ba96dc15903954b6629685c4a5af16bc2df8c609ddf0a84351810323fe48ac2d78eeea59b16540e552c5813a0f6231bc637073a084a94dc29304f24a6a957c20f046d3ca60bb8297255d0846352821104dd09368eb8ec283c3093410181e09d373ca474d8cf4a587055c0e54f299e5233c495ec5d319b93ca62ea8f28a56f1fdc1eb4f9d833a2ba40f74f0785363c1a792c54f0a113a6e7928e448f2b0a647ce41c183823a6c3ca520182ee480295ac1770a8207bc806c26320194ac614b817725621d3441786d5288a19742e89454a5630a3c259811d017a4a862a082630ee1078611b816f03c14a7e11581eaa53b475c76882631d854a6e0d3920910523b0a945c5270395482613a848923ba482435a52878e7a043293bc03d273149b62918654a4cf0a4c154525785760ad41e8524f80724a62925c5d3095e198c8eb86d0993f17c464f523f81a20d7a91ec5f3199147c62ab85f4a3db001c05a51e785023f4436451d5a53240728e2c281001e51d48ddc223007208828d6c4b3051e04728c9c2810c9e464624986c890170a3c405517385aa02c4920514789220d8423483d89bd710ec2198deaa237169470650ff835a4bc2873c5270a46089284ec5d103dd13fe27f84f70cfd419e21f8395059a4902828c5290b8d05960b28224a07f514437184b92073156c33f500d8db24032815c18303dd409e25c86e8a047511414784b327d1407610f8fd502d1406629685c6a02b1a9c95b50118db209bc806c1e7046d40261ca843f09220b341e84fff89ee171a7fbc0d1019600827f8c05703d53fb6410871d1efd39563528e54831f07c40f58557031d3f8e248926c9c6710cc7194fdd892e1b1c2d68eee9d43126413f8ea08afb18bc2be86528d03193c3404fd98c7602748f94999933226740104ee98c763ba2768c4b3051e476c8eb8ed09fab087c29882228247048c04c4b8f840e2e3a7acc1a30edd06fe110826f029a06840df441f895a107c7ac4fd1844214b44754fcb9cbe09ba2dbc4970b6e1b227dfc82f0e9a189a7dbc52d242d3ece06a8f549f5b12ec0934f13840e3c4a7d3c483014610cc1db4fa181463cf27cec4bb01aa049a7ccc67527891dbe2eb876e9f270a5437982a89f1f0a2c1468b6c9f1711ac22e83d29f0f12f48fa4f4d8a963d3232dc4ad0cb53dfe2418f7e9f0712bc9e84f7f814604327a0c14d1e813dee1318f77842e0722777c6a109ce4a5c25e85531ddd3dce9dd82a89edf028c8f94f6d89f614042fa4f6984fa19342df86c29ecb15442ba4ed98cba02f476c4f6184ea479a7aec63b04413d661c5865a9dab0a3c2598ed528893d5610382349cc709d47314f51a0e2439c07291069d7f09d42448ebe81d303a48264f4d8a9a1ba27a4c263038d3d1622391c2970b12545c24f41813a087a79fc54d0cf53cf613a91e70e864e4a79dc5650c1d3cd61d084729e630a34a044f298bc6389a792c5d71c553c8610a826e9e37459c8b1860322c939ae14f8e6a895712ac4514f17853a47a2515c5b514553c4e06a8238970312545c04e63a3ce479404e8e629d0712f41508e8281230824048821e9e1f098c1134f078cea1ba2781c65d0da93bfe13e93bf043d3bee0aa81ca9cd717cc2f88e6a9def14b41134ef18cba50ba777d1f501753bae2ca86b9037e3ba60a682209dcb1ae41114ee38b6e1b1a76fc5d10cba332276ec4af27b13b6e91384129db31b5476ad1d902393b4636a91bb02393b3e22c846906c13b360a58e6e9d9717bc94b4ec7830a4852761d25728893afe35a920b09c93aee12d821e9d6f1a9c0d5826e9d6716740d181be9d5f18ec44e4ead84061dfa754c105041247a274ec48904ea3a740864ea58806111a750c0ab02293a7690591e49d371da439f4e9780ae0632749c65304453a3e05280ab00411a0613f86809d17161c0e44e8789da) (ReplayFast.packedGroup 6 0x252420680271ef91ff64aa86630ff903ee13582610d463e6c7bc89410ae253ec0f6903103ae03ec48b85d3122123e62a483070d4a1a8c33c83dd0806540c3fed2ab0ff9152635286a31ebe152447c8fc30cf20f7420194ef261e4bfc7cb48f99ebe4c543af879d04623eac7e482ef8c46009a02ad49500a2051474085271e4a39e402a94e311f10156736854900aa39c413582610d46099c2b4854d0a9608dc74881ed1d124c5c0eb875f195653dc657879d07ba174c17748f99e4a39e473686a70d4a1a8c28488f91d221f94a7784030cf11f962a480550d4a1a8c3f2867891f339c473686a704c21a8c133865d046e54444a088f90ae24cb2a88c3010ae6543e3118e949e4b1a9c35282b71e495436353846f04da119422e8fc31f4a542e15b92acaa1303dc0788efcaa0f14cc35286a126bd541607a8e60aa0703dc7b3550181ee3f3aa7fc3c71fc153f62a7819ca9f71a8c7b648f984d609842e881d703da23e2a7ac349058d4d7e1e386529e4f03ac793532d8bea3a22797c0eb1e451a0e1ff86829e230c341898fa49ad70f2478047e381d63a0230ecfef061a39f2028c26704c208d4232846b033a3cfc99685350ad215ac2a5854f082e01447488f791e5e3f9430e9001004e4102028c05104d609840f68267046a53e4a7a94f30fc64d7c78847e38d461f8c6b68d6b29ee175479554f984d609840f686a31f0a3d8c7ed81d729ed53d6135826103da1a8ca7a8f111ee20f9ca7b8d910baa3632a7ac6a3262e1d7c3ce94f51e5653dc0eb8f14a9ef329c3318caea9eb1a8c1f394d31b223634073868d0ba63c249898ff8a9e753bc0138feb29e33f241838e94a65b05141338261046a06742938f3f0d4e1a94a718509033a4cb4232846b056e105c1338261046a53cca7894f51d223f941838fc2a9eb1a8c4a454f384ce098411a8571004e119423582b7082e1a8c820894992aa198c4a440278d421a8c013532d84ce098411a846508d60adc20b932d1ec63d9c7bc83df12914cb615b94ef08ca11ac20b94f31e5e3c7c9968f1ca9e71a8c4aa89490cc63a440769000a9e3099c1308235128153bea778e7d1f9e0c1c7d554efa9de39d41858fa4a9df0c0c1888e789e7f1a943518f3ea9db0f2c32954eb8d164102a74c401209d539e31d85950d5d53963458f9aa9c71a9c3528145056a14cc2844f75856e1a9c23786a504da119422e81451eea4ab4284855529c61a2c7e154e3a6a653863459030a9bf407c9a98fb49eeb14b429894df0a7a1a447ba54df902a1a4481054dd8d163de207dc1d701f5536e7e98fb1060e3a02287c5110a1e3ef2a6cc011067d42960dc90a4a9af166c48354d5842a44f2a69c05307ce0bba94fc263253d53462ea89009eb3020c7ac54cf84e616744834e6b8d4639aaa66c4a708f64ceaa64c27924114d2614b9348a98f028c7b09225298d4b0613e91e91d6e17e2464d2c1299242223aec04d11921cbe397875ca997532c84980f52099532e07b80f121d953268c1831123454b069609093060e462a960c303061641fa3e8c04700bd0fc63e883f08ffb152496047ed869200c43fe87eca43b00dc90e54c788361af2a62c49106c1530e24583d0a0d741a4181906aa983129c26492850da952fe234845b07a117de25285f6a97b12441e851ed802647b27b9c2791ee552ee09980b4a97300dc9e4921da43a0b2aa5bc59b23a152d62cf8b8aa967042c91284c4a7a709dc9e982a8a96304341388b8aa90f09ec361471788ee128438b91f2a3c3122c21e91e0a79f09f40aa93cea69b1224261922323c94c6ea4385c50d4e4d32242cf61263604721a1c42d0c86121434d838b094250f43ec87db0f7e47741d886b30d5e090c1a187b4a95f183440387dea95b10e426554ab84f61be477154a98a9e0bdaa53d28509954f1e2d693c6a94b16f432586c8a947020c9f854a18dde4a523c2c69d03461e14451549f89421084263476f81061dbaa4dc28d0c214fbe9f78313061a454a0a7c621029d0da60248368972f06bc5cb4edd851a3b72a00c2690002165412b81cca7b309f4a00490788f6241a108c1050421459e7d08b60a2930a3443850d3894a4f6426350c984424f5410f50c5a282431486981d7219145068a491672281526613986b2a92f11ec23e8866a92309c4087548f894a129c563548da86a28529dfc271277d522621689e8a8f7226c6165465894a129c2508b66a8c31cf42405455878e088aa20d20b286950e602b92cea85f09f4a10c77504c60732a07c20b0c9218e29fed3590af10a8e151826ea7f7157428453f5851e24029f7d157060e457a9f6d185210341d4840908aa7d741bc834830520d54fa6234845b07a94f9e138810ca7bb0a0436445f78bee13229ecd40f0fb14f4e12d825104414f46105916ea787126c36453c184c607c29dfc275189908260058209015240725c0c27f17014dbe1cc936ea6cf082c9b34b8f82062e3a9ddc7750fb5150e0eb8542a30b4eec8c2830723394ef69dd907521030c1484053bb861a0c4c8bc53b788f211dc6d753b18a5a173204dc27f1d1e3b3404d53a78b2a00029d1c28f28d94ace29185270441150e2a192b2a73f11ec23b8dcca72b488c3594a7f88fa11e423b8a7e940711f423b8a029ef709f47bd5393850251d43644611894a18429c7c28b26954d660a29358a703)) (q (ReplayFast.packedGroup 6 0xf7e28b85151f7908c615783df046238fc4df879d0cbe1ef2393d0211fea1a1c04a468380a21a9435081e91f16194a2e6c13f00a23ee47fc901f206200ac28b82310f2e48a497a87830a6740b40f48f088a1f3c140f4902086733f0c04a83491d910cb67e49007263240f20afc0510a4e14cc130826b03e204fc0af8eab1d823a640ed836b1985057e02885270a66098413581f105de04fc353846f0d4a0964232845d08d605140af81cd2752003c00385091de614d41968f951dce3ee4919901e82bf009402885270a66098413581f1027e1a9c237846508ba1a84235861f0c3a057c80c927f068214d40d9832d1f2a3dc43ae8ee6865b0cb47ad8ed700c2077c19c432da06a3b4c0eb8b9485df149c028950f05de3a342bd8575065e153473e86871d210bbe02881e9104e398407a8e7c827f0c0409f832d0a1e49aca7785cd05de53c230ec6a70d42187c2e245cd8602143c935813f065a53bc2bbc2ef1fd514ce2a590b48a1f0cb418080510af60144237845d0a1e204c30f83608a1f09ac12c93f2865b0cb409f94db1d023f4c18587270c3913a67888e79060a39d2196c13f060201441358259065a53bc0438812865b0cb418683050e4e39d2196c13f1cf20c4c2e6415f8c3e15da09fc32d027e2314274815f1f6113a609f83150a1e1a2c23282b7028a1174353846f04da14cc9568051102613a4800450f8d4a1a8c7d5868b11f23f0a275cfab0a1e3ed40a78fc8865b04fc73a815f80a20cb4409413f8d060c4c0a2813f1cca0c3c35286a7056e14242aa846508ba11bc13692ad1cfa0144130826705f208fc7448e6d04d609840f688151ce104fe341830f06260c0402dc5310a5a1444156826104ce4ebc020805900b639b473e8e851d1a397429e85691d1216040ef813f1d2208d40af413f827e18a43b084ea8d0723143418e80918b05142938f248d070c443418fee902b075c5c8468385f23cba0afc6a50d4615643414053a44e231417e405180a2057c18092f302be014c02881931cf23f4c18a83131f9e17363938fa482bf014c028819302be3f4c2e6815d1e59173678580510326014c0af8fd30a223e1477685cd102a3de27f0c61b1fd53ede1c189589ef33f5c353846f0d4a117475883610fda06ec1a48fdb11b24aea40ac05100a6057c0c98fd316263cb22e6c0510326014c0af8fd3102a3c2c01586a70d423de43f992290ebe059c07583a3068203c478e85cd1df22c4c0ab92ca9ef3014c0af80511f0a064c7e98f0b0d424d4c7968fdb02aa18547db4f2d8d4a1a84348930b1fc13c6635386a30c02180c2fa8f9482bf05140288e6502ba057c298855d1dda205478c8f2d00a2064c40a81451cca14c4776855d02be057478c8f2e9e5b1a440758f2c9e331174235926107a24b2ca844f0b9dda205402980511f4a3bf62ae80eb01ee3c649308faa9ddb20540298051028a14cc73287272a01399635386a5056e4fea40ac05300a2064c35386a5028a3a0473c82b70aba3bf428440fb8bea186c74a405380a2064c07d8e8100a61a5473e45ff8d4e1a842e283411cb200c40b340539dda01440c980fb1d0214ec73886a300a61e743fa88150d223a14746814f1d29014e0a286a50d4e3c2c02880fb03263a0477680531cca3de492e8509003e015c06f8e5d02ee4cf42ff8e88a4bb155c744933d1cb940de6eb85e319713de629d83dd05da013c72e40539dda01440c980fb1d0214ec02987e105da3a441ee89489e1701440c980fb1d023bf629886911d191c9e12c826706521c9a436c86d0e013bb6028819301f63a0412c826706020c141848e751cfa1c9e393870090db0f24a2a40fb85c201440c9825904ce21b407d83010616536c3808fef0e4f0f1c1e482230e4d03ee028819310da01241708eed0f3e1ca407d80251d713bb6436805103263bb435386a5056a14cc95d8efc9ddb01440c9886d00920b847d8802b1dda03ee028819301f53bb639092a51dda3bf6807933d1dc13bb635386a30aae35ae2fa8c518c36406a436c05110da538c2ad86910d2a1a2c8009507206d21b6348805118a20da44368ffd01d63cb434590371acf100c4a4486d80a2359c10e836901e203ac77e8eed10da1a2c7854d678d4a1a849854c518d223ef407b80f101d63eac77a8f19079649724a4c6a50d46156c33c45ff8d4e1a8c2ff48f98ab20ffc33c47fd9f7a1a3c7d5475f8a220c4c99047278fee13a601e826b04b213a22b5cf6b008e3e3480792fb0ebe08f49f18eb88ad31a9c13582610d4615540f585fe89d331440e6432d84d6096427481cc80a301440ce40fb9fa6017c18094db061603c43808d6b1fdd015607b8fee80a30154028825908ca0984133846b028a149c79280fb0ad215342b5854b046e0cb4393840d004e0aa46aa47278d461c9c6b68d670cc64102393c6a10d461bec37e813101b90cb61338261046e05142938f2508ca11aca798701065a3f94a7c840d0d1253fa196c30b065a1a84351854989c61bea196c03d04d60964133900726260f1c1968223039a1fda07dc1450a4e3c9402a80510d4e1a94a71850901f63e940158549060215cc2b8c6231fd5152635286a30a9219e420195008a933d8c0238fe50e4e4c5207dc26104ce152418388f9046e03ec1338261046e1a8c3fe89490ae225024a4c26704c208dc23286a308d6) (q (ReplayFast.packedGroup 6 0xcac26f898b098e4d3419687db09221cf44c283af1ec10cb624482b50576131c9a687db0c761cf47b0809d075e0f644c2432b8656262c26e84d505dd0cae13a82b509964d343ed863b0e7a47747b08779013a16548a383259efe261217cc3a907563a72177c2b51f8a3f2426991f485d7161c2c581f0858f13b427b85c883030124014875282cf4fbc9f5415f84e6167423d86b4829f145c0a7413f87a6504c1ea40fb8dbe17d202dc35b0a520b5c1e683bf0c421ae498d84d1070d014e5fc856517a901469159437091a04ea001c05b00a2000c0f480532a125412043c6952035016e028800303d2014ca848e7c8007000ca71805b0ab6154c043832b027e03ec2b58e8081f7014c071c6910d2a3ff202dc003010e0cac029804500b5021e028800304b2204c135808680b73fbc07b8e8080a70144001927704b2099c194886c808f1a547fa40458d161a548004003808a038c0238fd301c615dc7e780030a9a1a347f2400381c6149c00180510d4e1a9435181450a123e142b888bb0c0a17d47ed4047918a0114023900f1f62000c28b813f05de3e32023c045118a1a9c35185551ad5011602280470d4e1a8c0298e890aaa03ea029c0e31cf1011e022804700a6038c7ed855f027e014402d83311fc22f5a02dcfdb1fc2009c7f540538006038c3048f84808f0114023832304620c8c09f805104c2099c02d926100a60baa02dc55929c1011e0228051008e14f429c80f71ece4004075924d1e3d011e2af80030a1a04fc02392290fe6159c3048f190ab245a2023c2b7027e1a9c35286a3028a03dc7fc85550a1217d4298861b06590116001850d027e01442c08537008a011c7c08e71055a016c0758f150eba1a8c191840117b622ac3f38bd3101a199c7cd405b8a6e180c286813f2749011e0718f84808b011429b80030c06143409f80471cea159c3f885fd00b63bf47af405b83ae0c92023c003027e14343f6804500a24d4c3f987f1245217f472c802b01d6059c74f804703a6075c3ac8ea6808f000c2ca8051028a0c947538e65249a0be429883391d6a1a1c762404580061434071813f1f4a1fb4758400381c6016c7d28fd71cf23ac401880471fa63e1409f86a70d46000c9a98fdb0c2a057c02283411ec6059c3c687d0808b18548f840038a223ac4018813f0fe61fd4914872d047a0604164805f03660e8c001804500e63c7408480a3249e3be2023cf850a5a04fc30e861f1cf2011c7b1837724fd011e35386a3008e1f4439085fd25f62ba47ed405b827e1a9c3528145056e231402d8fb1201614b475c8e650a123e340188f6b0a6a155480781d71d02011c95c405b856e1a9c35286a3028a016c2aa85090bea14b430d902884634bcc2b4405b87be0b1c1b186a70d42016c80f901906fa08c202dc13f26a61fcc914818100b600ac742405b8302144409f805105920da40b484ed0a62408497a8ff506464984793805a86d304fc028825908ba00e41b48f05022a0c8c05189fe830304fc02894430462008c0c043df81c605147da852d0d165432163c13f028a0b1c1b194df0a5a39947ba4363856e1a9c237826d08ca11740a28f910a5a4ab4a7242c7827e1fcc91482c71f223aac01881670682057c3108f9e858f1fc42fe87f3245204fc0288145058e407c2968ec11cca00c47b892dd1e560be47fc878925ea14ca163c7f32452144409f80510c0e0d8c5eb832306d214b40af85ff068200ac163436980a23fd43c4868f0a1d0d8e3f885fd06c60adc13586a504b205142ae942b03990d8e135825906c618840e643639efa075c1928e9484631a9c35093b082bf1a9c35092d8829f00c4a7a40e381c610641b1823101c610643fe823101c60da40a783a91d19053e071841908d611741e8815f05c204fc028814e8463038c20c815f05c204fc028845d08d63ec411883d120260ea40a7423182be3ec4071841905c204fc02881e91f163c041d5814f86622f42071c0e30d22053a071c23102be405c7f780e31ace1f8c79140e3827e038c7b542eb846a2eca071c7e50aa6403c0718ee0829f0bac0af8fef2026053c8058fb1027e3e3428b901b004e186c80782ef8fda3ae20a7c6a3029e406a175c6a305d6144428684ea85d708c409f869905de1fcc3f89229254a0f7c7298fbd1d1a14ec015932101d63e5c17582c7071612a419a847f0f8d0f7e02881e907be3bd40788e7487bf01440f48531027e1a94350865307460b243af80351cc10bbe1778ffd06c714c434142ef8a7604fc02882ef03d2159c30080271e1a03c474a42ef827e159c3008027207908c60af83df02be1a2c1778c510d16057c02882ef0b9a3a0409f900f2036188480585170d561b342c084dd1c9e1a6435086a3070622ac5ec8bd508f6130c3ec82310d9a151415783e30cce1ed43de83630f3a0baa118cbd917aa11ec26187db0f7e22ac2c085170a8a0abc7cb87972452203411893210c5a03c41da46ab8d462fac1b58ee08b9b057c3458fb084631604314880d0282050c46088b7117a1b3c11843df8d163fba177c68b02be3fbc013901a84631aac35687370985057e0af8527070601442ba86a307021a8437d854d2082057c19785270d060e0c02885750d460e0435086fb06ee18742a6872705de4aa42e690070b020f7c23282e108d6103429a82310c0a3e7a3aec0f71f11) (ReplayFast.packedGroup 6 0x12441be8361279a2c4c2e343698a0213ec27985051136239c1aec27d02aa47dc131821e8037140427d84f3003e005c007850500360d744cc836910421c747b0889b013a239c13e81551e1e47da1b4c50109f613cc2828779286a165477d88e686bb0ae415a82bb09220f641b0809d0b2a0cb623f8f60864b081c13e94248403510444d414f806a0c040a78387029e52b43ed91dd0ef2165402f873d04020ae415a8361092223844948319a3ba1de42ca942e8403479431d8f61013a1aa428084f3056a06cc2e3889b02be267c8a389b8829f00d41be8201086e132c3ed873d23ba0c6427287790376053a18cc2b7056a059c3119161060e41c20a7c035086e132c3ed91dd029e1de449188d90b2a0cb2100c37d00be00d421b84cb0fb61cf48ee84e50ef2165419281bb0402237c4938efb1169080601a843709961f6c39e84e523ba1de40dd859523ca3d8404f84890fbe1e9430080fd0632080449188d9065b3bec4594201894610dc26587d90d360cd41a887b50c561dec3b98200864b0adc15a915b0c46059a18cc2e301e20c6217cc14102861d8a02fc03500be10ac04484ca80bf017c1d181090d52140427d84f3003e005c0078505003624cc01982f9133212744d68335064a16542d288e703964eac001890f23ea0cb439d8480865b476c8eb92931dba223425e89d0864b12243c3877885f300d4354850109f613cc15b8505056a0df44e289ad11720be447385c70b3a1f3483c917d219a207c186836b100e182a17cc9ad0a0a13cc27d850106fa271401a82b7056a47e40aa8efb121e17e43aa85950bae45fc402860b061a41ea02fc03504ea140427d84f30a0a0afc1ef82f90fb6132c499899d06fa27147bf874310461de43e6859511ce3bec45c403580be00d419289b7014600d4192805f1e7a26da192c38106490cae271900281f7138c803405f864a017c220836880bf00d407d89d1003e005c007801b0656117422f84911332017c0a78829006a25341968edd13590cb61ae890e865700d407d89d1064a0cac21f89bd1f7e143a07dc035064a007c00b80fb087e26f4499850d08ae12f4196888d01b61d1c313894d12e60a2413b82a90a664f12286c01700660c9407d851b10421c741bb8f61013a10fc35182b923ea0eec286451b864a0ddc01a832504ea140427d84f3003e005c0078505003614dc4cc450d801e007c00d8017006a266419282750a0213ec27985050a1a146c3a188230a6f2df41c189c48a37003c00f801b002e00d44cc89330d52140427d84f30a0a226c4738973052a1b9437985c5279e22e2286c45f137a1a8c994835d121e1434287c50f111914364b9828b0c4e24cc3a383c384ee0efe103877486bb140427d84f30a0a0efc410871d11360d721dfc50109f613cc282943506bb239c8f5893286570ad415d83be81f7003c00f801b002e00d407d8999064a09d4354850109f613cc15b8505056a0cac4e285c516fa208438e8f611136027447383d70caa3bec2ba833086570e0c19240fb856a0aec92083ab01f500d6195803506ee0c92195c05f295a1f6c0a7c73d23ba13941a48778806b52b4419805f064a0aac15a87d90fb61f0c39e91dd07be3d8427291e50ef2265404e8035029e18ec28d859506561e2c20c843f0c7a265c491809f0942264c286855d11b103ee2489256811351843ed405f85de14dc19284890d52017c07d855907060ddc382808900e20d7447689af04f2128c8fe84c912221f648ed9293025a223a044c1090d520ad4a568089133e264c3ed849d09460caca6783c3078a2364491855da79e22ca2acc2ef0a6e139429cc73d0fb652b21aec2750912535c5be859b08a61e1a190c643269903ee24486a90a0213cc2ca86210ef2171437d882106ba1a8c3d684c9093e129c25191f50206220a044c2b9056a0d84044809d1e7a3d844ca873d0e861f6c41184cb23ca106431d925681130ad415d808910421eb42658419085a0f4c4ca408984ea0ad415d91e5277218ec1ec899480bf0bbc29b832509120ad47e28fc900be47d424f84c90fb61cf48ee8f6109ca1de401682b5056e460c28084fb070641fc867915b206a317c8cb918f01f60cbc8cd83212315017e15a82b723060bbc29b832509120424354850109f613cc1c183770b8a1274856907f219e456c8ca80250092018481a8c5f232e463c2fc832f03a60cac3ed805f09921c8425384a30e620222177c4e309b60bba29bc325135a09d4244850109f613cc00f8017001e141400d838306ee2714a0b89988a6713ec28286db0cf1143e09689728a1b019c2cc87070e120314173866507dd13ae07a8f60879b10e4263432b8e7a47745cd8f60864b0f344c594ad065609d415a87db0e7a47747b091e5013a18ec1eb832489ab10bc4c243bf877e0f4223fd20b0ef10f7e39e91dd1ec20ebc8f243cd86560da44c2864306560da44c282751fda47921b4c2b50576122c1b483bf87a60eae31d809d1d390da615a82bb29850cae19583638272256219cc6a3096e47d2196c2b505761cf48ee8f6123ca027431d83d886570cac1ee8448865710641958981065a12244c383391316131c3ed873d23ba3d8444d91e50ef20274469863b0b2a24849e788ae865b0d8c4c3833906590d8e2548982867310f47d0898486570cac26f832d9316128c4c1432b8912)))) (q (q (ReplayFast.packedGroup 6 0x23424c1c2710376043a4c0c2ab06c6157402f85d110c6213442a83770ffe1fcc428855f099a1f7c403860b0b2a167c41f868f850a1a3a0a7c2ab00be053c4c08377109926060a7805f003626041bb898c93030d8c2ae814f00be007c00b86a104f6125c7b686ef0fc61b1c2ca800123ea12e41bb887d130e108406d80c32231053e28084fb029e17d20e0c2710381053e0a788338dde09ec419414f86c6157415587f30a0213cc15b82bb0b8a260c36c86dd054e10340a78867134227044c0949e829f0d8c2ae87f30036218c428814f10b6166ca4f87db0d124774357498385560d8c2ae850109e617144c1886310ce21442cd84392379260e1b1855d05561fcc00d89a1025a209c4c184a704f2132445d88ee9307006c4d083630aba0aac28084f30b8a1fcc41384a7099226063ed873d113623bc347c50109f61a3a4b9c0a321d910b621684ca929b275c00d886a8557140427d82ab0be920d625284a7112d0aae099836305561f8636e83af0e090aae1b1855d025210e4351805f0a0213cc15b82b521aa468c8c5909322d642cc0278061246646f4155885f075e1712155c2b5231600ac15b91a300be0aac00f801709721b7c06d91c322321f841f38797106a4dec444493384f61bbc154492984823dfa458c59f1161249e24b85c69247125492b490f81e24372481c295100923e600d886291eb0a0c8fe48e7886a4a4c46cc84100362452462c47d08ee215a460c7ab0fbd22f621180c326951d8618087608f1b0a7c3c648bba6ae1f6a459c2850fa216e4982931c8fc7040c3f1488d885e13142bbd2251efd10d642a801b13610c8635184c1002e0e0c21a83210066248402f844b0892124c25c91f4864310d41c184c1002e00cc19084b90892017c49043218aee045c21a837d06421bcc09987f30d461304a2c91f5111a12722bbc4350642110e0968874886b1434190c3830d4613044b288b512b2017c21a832110f6247c2bb897b0dd622cc3ea84b9088522e649188cb1136210a413c8271071223643684f3003e003c28282b5016619541eb8419098a1f648ed887511ea0a2c94989470c4e4a544d44321864204a4425432192ca22344b481030fc6044420c84a309820c844bd86eb09ce22de752835e911b040c44687e28aef22d425184c30fb2476c2bb810106fa257c1a888d1252624fc8f588fe916b11e41be895e91672594251945911fe51ac94948af852a1e3412a8f9291571f64265488d892612542b3488388f611e44d0486d8946129c441485f820212648fa4833852a0aa2413c01b1125201613b82a88ffb0a5437987f584f20aa23f9c47d08f221423f8d24529591fb675d82a88fcb4454881910f218240d485147e38d463e1a3e8c2850b721b0a3e3c28527ed1d86225805e8abb15743b0885e8abb15744b9479d89261be42dc94488f1b17bc0f8478b85261cde13d82a88abb24cc45c855d13a21cdc096888d2562253239bc2770e6e4e2c4a64789834607dc4814737921e15744e8850109f613cc282812d003622344e684b30df22714451882f0e9a1cda2aec277052a0aa4377855c8f0f1be43ea4783856a0aec9844763850e04523b0c13312e51d7613b941c8ea70a041114737a52626b2398c2b50576193c393c49307b11c2615c82b50b86486a1e9c49307a50ebe3508101093647d2089d195075e044c87a46cf90a2219c41f855928691b3610386bb852208d2356c01b134223bc44d86aba44a132a34cc0a313291a3e8fe85f88ccf0a34869461d81f611042b5437f814652ca088c36312e60dfc4bb861d12f6124c4b48457056e0aec4b28111094625bca1e840d0fb219748eb920312fe19d449f41118c3a25ec24b895f06c625cc3338965066a126c42580fd092625a423a82b509420e2c347943d0d7e1aec3ec87db0e7a1ed41228ff31ff63ea41a483af02211a3e23a836312e6199c30e897b092e257c25084c30fb2124c4b4838b0936212c07e90050f6a0cd44b24683a50a130a333c36312e618744bd8493085e25a230ec3630c3a199c21c89728ccf0d8c1bf89770d521404279895f0b8a166c38291bc8c3b12642bbc01b10950dfe02f8fb686c70d8c1bf85768bff020c86d45778aee13ec27983810ae5123e080848f0671173616791f48aef0adc15a833106c7017c1b14571802e00ca2b5c98d003621322b4c569133e169447645698b36167446c45679096006c4bd455d80362732063c1b9018d11fe14d92b486d306dc858405f856a0adc1b483df08fe017a2acd3331041017e15a82b706d2017c1ef4537a2aa0c1c8ae45338a8a534a23fc62311910f7e8c2830b062a0c448bd436987be14cc311836908fd14ce15a82b71191146e25c847286d30adc15a83690a1f0c0c18490768a1b09dc7c9447f856e0ad484043df856a0adc18084fb09e60f7c9de857321150f7e27984fb06020adc1ef8303061e15cc84143df856a13cc27d830120ea0adc83983090ae641da1b4d07306570c3c84142ef843a072a0a7c86310ce140427988510b8a166c04a403582be20fa00dc035003603ee26f82ef056e03ec0a784e306560c0c7f340fb85de0adc27180fb06063faa0a7c2b90576136c269847280bf0c0427d84f30ae5006e0a788b900be053c4db803506021aa428084fb09e60ae415a8933003618ec8f288210e3a3d8404e8369133a) (q (ReplayFast.packedGroup 6 0x106426a805f0f0e248215ac2711136043404e86990e6222e20b3c1390aba003c190821306fa15c40998855077a21ac21b84c50fb21f6c8ed873d025a20e4949884710824ac441e400f86fe04e42ae82fb107e11f442187d90fb6475c39e800f11da232c3ea87310dde027446f88f1021a0904a05400f8272157417d847d06fe04cc41f88430fb61cf424984fb09e60adc00782b5057609c4a48810d013a0f64398816d0d1e0ddc4db857312421ae40b381b720ca44dc18391308d1f1a3c41f4843827252b42ae483f8a0213cc2e3801b11de14e4216c89b136e268217dc37f026604e42ae8113107e218c17d884d00be10b44358449295a12e43ed928d23ba1bbc0af8866885b04e42ae813306fe218c17d884d086e20fc25294cf0996219c3ef88070aca10b42ca860b0ba62152216d19310850bee099883f0272157400f800f056a0bec42a84a3299e219c2499193289202cca5686ef28fa1f64435924b10b50dfe09981390aba044c462842d0ec20dfc41f884d295a0ddc17d87db1126477443f888710cd0dfe09c855d026610b43b0885706fe04e42ae87610266007c00780b509aa112c2b586ef12e50dfe09c855d026610b43b08857118a044c1bb82fb06fe006c477888784f61bbc915845725190dfe09c855d110e10e44d7899f09460dfa443c1390aba006c43b89b113261bbc2cf944a90ef09c4437c4a31119215e47089851372215c1bb899511622692216c139085a0ddc4378761130921be09c855d02662314216821306ee135426287db0e7a1d8442688b511a5135620c805f09a910b6096842c86ff01c41bf442d8272157409988c5085a1f643ed91db23ae1cf443784a5110e21dc41c828f0daa047432e80bd278a22e243bc94f12720a3c43b4939a816251a443c1390aba0a24149829112021fcc4a7442d899210b42538886924f0a3c313490989f6141433d82b7003e005c06c8413097d1e1614687848dc70a5437148f99382270c23d93a2916b09c47bf4213894a084a43fc6b50ef209cc41f486f90d6268c44d88f0907321fc41c889b10dd220e40886b48e4f09ac39347f38baa174c4844113822615743f0c4df06c5173609688268ae31fcc09988b48ad351148a486d689af4fd443d4443a9da087a109c4a31365044e08983210426110c4bf42138426044c30d861509ae17449fa84a50d3a110c10981130c36185426b85d1120213244af887b04921f643ed893f23ae48bc3688965066a0db43d383e30f2a25ba221c4430426044c30d861509ae0c842e885670ad22404147812d10ed15a64aa856784ee4e2a221c113064224e42e88213123e044c30d861509ae2404147844289af220ca1b87f2893b129436843bd8706213215cc8831342275c43388ef094a26f2109c37d0225053e83f89992111044e26b849d04263db40a781130b9a12344c682572455044e24e83bd0426053c20c855d0226132c3ed85670e7a0ae415a921b10bd044e0a783bd1eda135c24e821305720ad4089849906c1044ea1b81010d4615a408991f50972111c5c0891e822750dc2798505056a125432991d1022625a201ac8f9003600d226bc3bd04263db40a784190dba15c426b855d0fc21c1424b84cb0fb61cf442fc84b11a2226c4af449d84263db43518595124e217c36e849c90bf3db4109850109e6171c2e486a3029e2674247885f050e200425c92791ccd2676109850109e6171c2ca8f6d133a1574000898c933b3db410989270fc60ef49bc4999860a426224ec00123e90ef64ce8f6d02720ef409982130d46053c22b844b13320ddc24e499990663db2493c50109e6249c2e4489390c6167c42845cd8d4612dc26c850109e6171c15c82b523ea0d842b482ce893b140427985c7093a15a42e646f586ee112a1dec1331eda084c351814f002e26641de86f50dde04b4449803323e9224e2ae84190922224c41f883910a24cdc4334893892211d42ae8419003623bc4d08893094e26f645d84c2935b218c00d89d28ad315a44e988ef0b3e26821dec9991eda1a8c0a789ad077a124c9d39448936f0ae415a94c4935b084c099814f0832267424584910d5a15724cec9991eda15c6351857123e926667b684b70aba1b7422b81330426053c20c89990a0213cc2e494490d5926667b684b7029e12e44cbc3770891260624a91f509721122109c2131eda123c14181010d46053c28084fb0a0a17e414f81a704de26048fa84b9088e04545c081c703d647f4a6a817702d52606141850109e6126424d85c523f9084e2b8850109f626042fc8377132e3db4351850109f617e414f8285034e09bc2798017001e07ac109939b038d084e0d3801f0a0a15048fb8212932f140427985c52432159a4c0c9810ae23db4351814f0896112425c91f509220e1a4c6c48d0671262e37783e09303137c0a747ffa95e132a393c00303911b3e14790d28d5b1ab4367468f8a0213cc2e49193117113a6a22887a877b0ae415a82bb077a0eec39342ab89d2536a0a7c50109f617d40a782ab0ace053c02f868f06ee2562347c3630aba260423e80170066140427d85f9053e1a8c1c387ff13161a3c4d7899f11da128ca38889a8d1f0d8c1c38981029e1a3c4b2498b802e003c14281a7038e4e740f5468f8ffe157c1b1855d08fa053c2e884cd0fb61f7c39e88070c16183c2ca89830d1e) (ReplayFast.packedGroup 6 0x1a547c48f431ece3eac29e82b70c42011a02ac0550d42021c351842d086a15b42a444358c4615ea216c00f00061a9c352842d0a1215443118904885b13f49fe42138006084c79c8eab037a3e4202ac055010d0ebe1308267046e2e9a02ac00304b2099c0cf805504423e340018f4705762ddc0db8eb880ab01540018f471d0200a47c68fd3086a01241d78fb10a3e453c75c40559d020984133805525e610b411b40558006067c91380551ed510d67408fd305560c2c19c8fee80ab000c0cf8e811f1a09ac130816f00aa186c80781ed102901560138054885b1f9c79743af80061a9412c86a104ce4f54297821f0ca90d8e0018f3886731a94350852f26bd0c86237846508ba11ac0ea88dc8427000c19082131e950c860dc81b71d790aee001826b04b2071a15bc6090a2e00dc0dc949c842706ec7514191956e2f6c5ca801f179d04f609e819119d6174c67741918bc6175c71f413d9c4a336c2ea8e20810f04f40438f3f20821a24346903d056e401a043c0030d4a096435086a304ce406c043869129d6401c81e867b0afa13b4109413d827a0644007813d028e000c7ab86a704d61a9412c82670576406c2a885090a4a148495994f120523e7c0e481b918350aee74a82bb027a08cca75413d80063d5c74a802904c21a8c1338f7d046e08d43f38feb261e1d6c93493c901ee40f48038403264a04f480d42bb81d63cca15bc0030d4a096435082670a46110c9364213a5aa0f2c10f4191a5e63faa092c395087a0f42085c0a30215044ea0091ea82230a5481340fb8dbe19e204ac26304aa087a01ec03d10264eac9cc405f801e14b40ba403580164b7a00fcedd23b24a4a00bc2071da1003e00b812f0aba044400f800f0872132c3ec803523ae25fc0078965001e3b7447f4035802e017c08180350d4247d40928111025e007c0078129012a1c0c3ea8708812b1f6c39e81132486003c1be885e806b005c097855d0222007c10981290226525c21c84c70fb21f6c8eb873d23ba10d414e92430d5a0df428084f3006a171c433842d11dd017e00b812f0aba044400f82130252044c23a8493092210e426386ad0fb2475c21a8051853a490a00fc55d001e044c19092970fc6124c3824017857603ec247855d02221254351810123ea12e421c832100be0ddc26587db23ba1f648ed801f002e036c24f800f0226140427982b712ca21ec4b7897712be4a4c07f8627018611e419a88ff0482092c5be87a712f60a1ca1485c911a201442cf86db012a0f8c888405f801e017c4ac40fb85760444007813b06c6064430e405f85761a8c088800f00be03ec09d810113010aee19c8111057610f42ae800f0832132c3ec91db0226259443d929311fe24fca3388a88577003c4bf83af001e0d8c2ae886d00be0ce415d896512b20ddc4af847909ae0f342f187d911fe1fac94e8908875f003c1b1813b02221e0c057887486730ce41d78111099e157422080fb10f9133e088800f075e222400f801701b6133a1d7c111001e044c26c89a906721064274855d027612fc0808495075e47d447c826104d6020c0f8890a89d3110407d898689b30ce408884d90aba110407d8fbf131d136600f801701b6044400784cf898204ec25f8101092a0ebc8fa800f09f60adc28286ff0cf23fac79983e720810ce6088800f09e614141b1813b097e1e0c49183af015e1952088c1110fc2003c3b08fb68223044c274811106c6138426c84cf0672097c37341118e62003c28084f30a0a1d8408887050ca625dc4ac897b06ee190c2e294b712bd0446274800f0fca04ec00787e30226332445b81108fcb15742748439001e1d8408982b7003e005c09483af0972036c223887b12de030c3f24731801e25a20c8c11303222632274c7e1001e15744b4897f12ee11dc21784a5098e1f643ed91d70e7a228c47f87f311a21fd442581290e6213a23fac0a327cd1fce0078113034e1fcc43d829d03e11fce25284c70fb2003c761893e8d3312dc3704435886a1a644a64731801e25dc4bf85d312c91c26007891e8ad30a6c373401b87462352007c709027215740968731106a13243ec91d70036003c0898569112e228c41888708ad31c2409c855d025a1cc441a84c90fb2475c8ed801b0fe615a4451929313651fce0078113106115a68eb89170fe615a2398c7310e13003c09c855d08f611f423c813310a21c2443347318272157409681130e62127c25381670266209a398c12d0e621bbc09988270e621bbc09c855d09921f648ed800f022620c44734731852a1fd4007401b9072006c39889d5052a04cc49989ac9073006c09c855d08fa04cc4314731803604b444781390aba129c007811309921f648eb88311222228c76e89ae8d333b7446c468f897a059a2e6c47d077915c621c949a8ad70a449e244d5894a228a1dec28d29a10dfe865914322ed0bee149921485734e5c154401b826604e42ae82b9064225342528439292e131c3ec8435001e475c76e837f0036254c17d891486ff003c423884105f73b0c2e642b9801e04e42dc86f9289222cc24985670ec20e0c4a042b5813a04320b3c6ef2519003e09981390aba003c190837d0706059c15a856b00be106400d82b8856b059c09c855d001e0c84109837d0ae2180409982fb098a1f6c39e82b52926232c3c3876085f704e42ae800f0706))) (q (ReplayFast.packedGroup 6 0x15f600a857c902700544094815802a205240dc01510351a9e00a86a68e1300543844549802a152226cc01509b1140600a8500801f00540074435802a10d204dc015013518ce00a8632875f00541d74339802a0ce2436c0152a150c8600a83208577005415d42b7802a0ada109c0150425066e00a819a832300540c840cd802a03320c0c015030104de00a8136814f00540534131802a04c2043c015010d015600a8054808f00540234021802a00820b4c1c302d100569ac8015114921ae2ce886a8bff175c2ff486b88f6477a28cc25f08ce1b9a017c0610a3200ba431d1d723b612cc431811c90cf09f49a34863a8321b52208c395087a104242fc4970d9108be8a586b922990636117822b04dd05160a28021035a038c9d6818c8e1f012c030870e841b0834a26485b850e4f0a42bc2db05ba0d641a983b908e52156005800701bd214626e832f0891213625184a117c9212e073810c8a3f0a143508297034e500493a851e908f0a5c131820f0cf5211698088438b8647ec0f481ca891f0a6c80644838836123a0e1c0030385042e241810a9083040c78b450f8616143a41fc25b253d20f60fb8f58903b07dc40e44fb80064e72231c6eb08c5052e0a584fa8d5b0a7c356483b852249ca092c48b024920e624b94a484c3097413047278bd2297212cc2590e4d091e2d88b9c83c3091c0f04835853e40fa413c25b2781003600691c4903b09cc75943f9a9c60fe2135c2851ddd09861358260903712e4941861d0a91205625c85490dc9204e25c857d84f60a540b3c6ef0afa059a3fac6eb1dc51bb623d847d141604cc5e545058a0a1f62280c6ed0a011fce14285c303991fb60a490db03aa45423f5c6a125c51f9614f826e8fc70a0c0e347e19016076ca22402f805e230c95147998bae45da3c1c61503dd1d8e14c8fb2815f18ec05747618aca0b8c8ce4751896e516a35dd09d2889194e849911901ca43b2283c4a7087213d623d84c6815f02748f0401d89361d8a00ac6bb002a0a44128814b028a088410f80af0c9e003400e94ba815f027431d84f50a0e254432980af0ea11aee00a8291123105262e8837f03b6075c86341478346206a00ac147002a1a8449a8015028e04e409686a3125e24dc439847b08720a3c9a58919017a1aea0a3d359002a0964350814b028a22fc0998221043e0eac41d4015828e0aa40a4814b054e09bc00a8032828f051c0a2819504ee228235dc14702961aea3a8ce9d10891cc6381922a8b53129c25984b11c55164e128823488c716a439886e708ae118c91582550b251cc6128825d2456116c2c94709842649ea37ec6710a251b7e14b81a703e20404141826f041e017a356c5ef0dd11a9e33a84b922de0adc941469582ee49ca083c105020e520c010468d800216543cc4669a80219a233dc1f102ea07aa334c277034e0a4c72a805f1061195628790728c3b06bc9e345e9826635822c3c523245915f626c86e48abb128426b45498ce219ac023453d88461af2056c287093602b202fc1a700bd147e0d3924300bf07ac8fe805f038d145e2ca91928a2712e437045098e7a47747b091ef0d6514168ed92928a0312dc24686e509b21b9a27ed4a32525107e061841e8387070c0e2826e89f7153431a804689e706ec03b44e980c2235c9ef44e1844a204c8a344d98aa648ac2c3805489af11dc26344cf898e128c5ac448f871612841f544658cfe4d1c33c44438a5e1b22007c00f269111060078e4c886b003c9c9442d801e3b3204dc00f013510560078e6e875f003c9664339801e3a3a190c00f25ad0aee0078ff6856f003c64f42ab801e39aa136c00f1cad09860078e7e8427003c63041cf801e396a0bac00f02e9066e007942a8323003c2f440cd801e03320c0c00f28ed04de0079474814f003c0534131801e1052071c00f258d02ee00792ba810f003c9484055801e02ea023c00f0a1100860078020808b09dc3f64027808e011402a855f010e000c1358261032e07ac0138131026e038c7ad8ed303b6186c7b840e381c63b5c0ef861b1f2904de02a86a117461a8c5d2865d008a10640438691026e13845cf413788f6129430884c704824e52098c02704d609840f580030abe065c133823729ba2e44a7280e38c360c8202dc47b094a220a023c0550abe000c0cf804701c63a5c2ab804500b61a8c5ed86a117b22e5404392f3179e178c76e8fdb1e9e3a2441484e10a2647745ea818102be4baa071c0550abe000c0cf805b008e119413086a3024e064202dc05525e6157c001819f05560aec043804500060964133802706721884110821316ed011e043804504d60984013861b03e10116023805525e61a9423286a308d62074022404780aa157c043800304d609b412c82670336011c09880e3056e39a473e8e8d061e39d49ea805b043e3a1472c81cf026d0ade001826b08de09b412c846508ba099c235831506263d0c7fe8fab27aa016c10f8ff5039e19a409bc1bd16ed04c673683151ecd038e001826704b218ec110855f033609840718e7d06120ebc73c87e7046a2e9a071c00304ce096431d8221062a0c347a18fcf00524f241d787510fce17f496e8f1e808f01542af800303361a8c5ed86a117b2021c12c8267008a1a2c071863b056e011c37e86fb026e04c44ff8ab723ca481436a42b7a7aa087c96940478006) (q (ReplayFast.packedGroup 6 0xf1c1bc8853095e1e8c1e380ad06f211f407e82b3055e0ac49c483b1055a25d437584e705fe3fa2156c0ad06f211f415982b101fa4e2426387d90f860f1c1f88957055a0abc18e8fcd06523e8a18ec3c707e2255c156831f063a3ea218fc3c706f20ab415982af063e0c9c7d7868507d23f041ff896c87630ec425783c7055a0abc7fd903b1fbe3eec375831f12ea0fc44ab43b1878e02b41bc847d055a0acc31d87b1098e1f6c3df83b112ce193c48e47b1878e214c1bc44af878e12bc4be47a38f620f1c43c43f186f20ab415785650f460c5a1e3c74f06f202b423e82b305620f1c3e2869b01fa4e2425187b1025a22021e3c0ad06f211f407e82b305621d3c41183f1078e224c24f938887e31d3c3d8837909961f6c3df83f1025a22121f8c37907e202b2411c7b1095e04b444a47c58f6204b444847c18cea15aa3d8c379094e02b423e874f106e131c12582450fb64d2c39e884a84af12e412882570dce521440a47a1850a0f8416b934f0a5e1b0a3a7c43906f10f1e24982ad0dde1eac7e383c7200912be1bc84a5015a11f415982b10d3a03f421c938888ab084c07043f181461e8217fc2ff06bd0de61bc897106f20fc44e7869d015a03f415982b1135612bc3d8899b090e1f0422a873b0e9e04b4445929311362434498866911d11ec61bc83f1139e26ac096888b0f620df44e347c186f20fc44e7885910c10fc61bc83f1139620cc4b847ab84f61bbc3624743853619b4374473f87362722231c5e708c50fc61bc83f112e11a1e33a86ac83c7175c14581e287e302b4244869b01fa0de439f89bb0852252c4d584a907e221fc05e865d0ad624c21f8c0ad09120ac4159869b01fa1ed440c827507e21f1434386b287e302b4244869b01fa0acc15782b107e11cfe1bc88490c7624c4056873f1ec202743ae894a8e7f0de442484b90c761eac4da80ad04ea122439d873f0e86476c3d288230f821ad44e3859b133640244c4843b118521261bc884910c304b4445484986f202b424482750d66206415882b30d3603f442447c186f21bcca2c812d13562434949888a8f5702b413a82ad0c863dfc3e08fa6815b02b43d5485981fe0acc158869d11511f2e1418114819b12ec06647c9835606a499c47af8a922054289829f0aaa17e216fc2df0039136636c84d8815b10e4056457da94e509a056c57d026602b23d0c2ad056611dc1d942df80764f54a0d885a815b02b416f869d0afa1e843d7895c8f4302b416f84a506fa25d44b185d30f411ebe23c88370f950b7e16f857c89eb1be42b340ad8afa1f241bc84f5015a272c4dd89cf06f2126c40989708f431ebc42c40ad8afa219423b8133015a259a37ec29b1f3102b62be886508f204cc056895c85e317ac37e40ad90c20e542be886508ea13d44348133050e1a8408080ad114612e43fa8473067a229443c896312ea1e844ab843f05e1229625c82a1019b033409348a38afa04cc4be4869826625e2432c57d026621842be897d025221e425384c70fb248bc25384b9127a3c1c2e8885912c521863e4896d026615f242ec4a306a113d616f84f51149214e2518962909f0a8433a8f1290931ed425889aa906f0acc15880ff094e4e223d1c4cb0f461f722bec8d10afa0a3c424837910ba20dc23d886508f2213c2be94ab10a6218242cc2af05620db2429c37910ba129415782b111461b5c416871b06da214a41bc37910ba15f4252869d05660ac446a88cf106d15f63e4885906f2217415982af056221a425c88d5106e03fc2538849052a15f446988650dde1b949c48fe907fe4012469c8690f92216425c88490afa0de442e88d5106e129c469457d86f2217423a847b0afa219227ac4a709e9235609688488f5f1ebc26548d38d36234a27ac0ff05620acc34d847b0f4e1f6c27a48d385660ac4467c0ff27111f263e480c311a204a43e48133018621e2453c63b23f51f263e487aa914b04a409988789127124c2be47c9855e0acc25083eb243e1f74a5647ab86f21f2216fc3790f5507ee00e803b03f60b7c295885a8f9704a443c47c990ba1eae099897086f304e445287ab027225b4256837912fa0e044ab842711261f243e587a50e9e189c14588fd0ea2230c4ba487f85660abc43f47b7813a1d723d0c4b1055e0ac446187a1245e0db449e85d10ba63c1c4be47ab82720de44be84e3252a24f21bcc13906f2257434e82ad05660ac409a812f109221e407e848709661edc3da87ab0e760d2c44d8595119e247477d88a686f304e4469837912e9234e09c812f10f2258c3d8c4b3055e0ac43d848d1909204b441b47c585660abc3e248cb9e9a15ca462cedf06d902be8ee873d1ec202bc8f248c3855a0abc2b28316882312d420848bf840e3b6245cc64f23f522de01384729167483ca4280ba90ff21fc9eb48a989661ed2178c2ad055e0b34804833b22f20bc404347c590fe1f141f548a5825e21e23d8d4270ba61ec2451c5d310a522862ca9218912f166c3bc489385660abc06183ea911f09dc95f488da5ee02e2444c649008d221e443918f060e46a2443c313061a460a3f0d1db23ae1f823a9c2070ea5220e2dc86eb286d21fe15882b30f4d21f613a890690f7123436448758c3e484a439c35b269d21c62f189008d57120421786aa802b0a5413d84970029059e93d8cc90a26037200ac01502cd) (ReplayFast.packedGroup 6 0x2044be49a3a91a29c236bc4a30a2e47fc36b84c90fb21f6c8eb91dd1dba346c5398de30ef216544d246d78a2e47fc36b879519fa242e13e890b133607340b089378352229236bc4a309821c1494a929709923a0c2e887d9245e25f421c89a88a2f04a436b8cb314ca36b428b84a308fa10e426287d90fb634348eb873d126e3b746dc49378c0224dc9188c410faa22d46d745178dae29946d68cb31b6a175c21c94ad0fb6343439e89a3188207dc45a87ff0a2e36ba4d1c6d71b6a299423e8cb3077a36e468686a11aae0a8425d810301aa3c1c33a82072582155c48247eb9b820ef46e246d788f2268c65a8a290872128c26287d923ae1fac66087950dad1fae65a84a308f210e426287db0e7a226c6038c8905021a8425d8103054224dc3f58c9c935b4f1468749a59df62f324d1c9a30f2a10e426587d923ae1b5c6b249a3934a1bac94a8e83134635624d5c2810c9a1b0a4d1c43908f2128c26287db0e7a1bac94a8a4f0dd64a5444d8c2d0dd64a544d149a989ce0d7c201914d03aa45aa4d2c4bb134a299c6e094ad03821f7c6878c43100e26a44d585d11e0e35624d5c60b0b2a3bec5e049a98abe2c4c5e049a5854211e435084bb0206128c26487db0e7a2694537889b1a2e312c1408d610fd7035433a8b8f040e24140d587ea934b11e425184c90fbe201c2eb88870f2a26944d48a14910f167c44349a988f2128c26487db0e7a51ea4d2c79506be0a8425d8e4b134733f44d0d41f1761267e1468870933b19c44b2499b9216072a4ccc6831db9221e0fb860c8daf129444386d6932b38540af8e16932717546e0498f997e263665a8c071966128c4404989867200720b6c16d007200724c3c0d506bd26068ee89808a9f153c20642f384f2081c4478eb701c6035c17993c4930b09d4a6b4981a80650824bfc5d50ccd25e62fc8110923325e42fc47ed808e230c48c437f8fda0dfa15cc2790b720ae24bec4a327f125ee294822692f306ac74541f38bf60ba40f94211834e4b940d3921102f20adc10888ec92ef12e436c841692eb2cdc59d8b3f240e502a35fc6bf0b5e4ce24b8c6751075146e351851a893b19742e8849c87a70e541e9496f8a424a2a4b2d31f12c925b625c8f0692d319d437d4065835201924b3d28f27aa1b224b2c9190bf1258e13181ab047219bc02348df82aa237a4afd2f312bd0836067820c92bf53f448ec19d123a0652404c4b9101248e4986495d8a5225524acd1e50d5e2a1c2cd8aa888db13b49be446b88da11aa2e2c293034e09e490c88ff05d617124abc10524bd255697381ca92a7055473d91f6829305244804951958e2abc1de8ac291ff073429681c68c6f1a9447f446b88d618dc137448194de372c2408dde81130224a1e494f8a0a13324a6cd5b1aae0afc6aa494b897251624a3c4b90b5e16fc155854925052506970929892671b64499493f8ca223ba49ec8ff1c9124e60518e04926f12ec15086eb0dca4a5c7b485e70a9124d624b84349267091c2a44931856e206a497c6750475248e80483ab20cd1a1e25c8686924311ec23e8a70923f11f423b8a6891d30a1422c839b0d8a23a4915491d8a4e15ca48cc1ab03991f9635181a70fc9245e253933a8fd71ba43f58557034e17e248ac0d7019e0082488c1550e8124362538b4092170a842d585b50a9220543098cc89213038c0e64905840e08fa47fc5c10b62011a476c8ed00410bce33b866f05e523f6767840e876b190c1da48f980063c8236bc6d71ab2178c64e4887851a32720a7c887029d23c6a42824691df0b4ca5e48ed81c64bc231cc39b0c71006600c839d267123a62df865891cf200442d85b90e0523860e381cb0a42474a46fc09527fe089246ec15523ee072c35c8e7a91b3084c1d648d79da21f62049c101034e223404987ea91ab10e471948c1812e07aa1a6c47908560afc26288c10699234e23b84791bfd234641e8dbc919f11f423c8a80918716fc2d78046917710e4223916a9153070c11048a38bae4fe243cc879146508b611686352071169e28a85a6912b165476747b9a3b64a4c6de45a78f72169a448ca9b02be286a445c6f328b121fe253887e910b1c4c3de488188f6132491194348e8b1d14949487f89462d423fdc59b0b3a316a352c6a524e91ee63fd87b890f32a7c76e8a8a8e1f084c27340ad815a1c3a002c0ad00091c5605687148e0f02b438347b9815a1ee23dec0ad0f792036056880c8f7702b43dd4713815a1c4a385c0ad0e1521ae31d86ae90d3137c849486589c6137c8c545458bba1b442a2836c81bf3aa48f580de90c30b34224485984e621aa429c7b71ec1212e166844927d1119672a8464909311f454e45e5815a09cc3ec87db23ae4774a2286d529321ad4314853f0a2a16642f2483788724e32411c4b11c3d1f1605e865d0ad6324a3d8d29d0fb11e8e2b5943910751d3e8eb8f02895f12c42eb8083252649549fc43ff894a0fc619a92930106178c9f843c78756088204bc097078d0fa69dc922328790f1e02b80de8763154c35082e92582081c27f4379840e4eea18fc04b00f20ace39e91dd05650c76145808329990ace056827509123d840878b7d011600b49da42b191761f5a157c74710521b548d682ad8cba02f42b540178522005a056c74f055a0f1c056837908fa03f415982b10f624e2434d8978855b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33e2152c21900de21d4152479b945e226c60542a5887204cc15286f909961f64474879b11f2239c4b0c4cb0fb2475c8ed896091f31be447484cb0fb223e44b389a919c23b441038c8e9353174c4d848f98bae175454981c1135d1e6e37c88e907ba23e423c89a90f362bb43678ce08f37132c3ed873d0fb248bc8eb830108f2128c19a897d06da013c4d894272406502c2a289dd0cbe090417694811efe04343cd808d0d3d26c651d88b1182a326c46e8ba493531be426587df100e11e41de8887135212bc4d7cc6f1a7223745f549a9877a2b8458788dd12a123a626587d923ae476c23c89a9111e23a24d6cedd1afd26a626587d923b611e44d48cab0cce23ea4d4c4791352328c1de8d829353132c3ec91d7135232bca138ae49353132c3ec91d723b63b749498b228b23164413749a389461f5a4b3caed0ba62be247cc4cb0fb2475c8ed88f912c323ec76e8b551da2081c69a48fb96e24a4c71748f98fb2239e57a8cf91da2081c64b488f91ce0ef444748e99afe32ac9498edd16e1239e65185d3195d223e2eb8d82843301bca5082951026116425c88930982086422588090dde4a3432cc4c1089610e48a683870c3218048b591b72742435210cc06f008b12e437782950dca19ac409845f251a154c449827b0d420e0c0f9931f09de163ca43865904de085c10c804490eb04b4037480d8076259a2aec39511d105a6296816889d30094274421b843623e220dc41b0ab91fc625194ce8fd70a4444747178a4221d207dc55301f508ae11592488e170a1491b4695852e1a5212fc4230e2d041e12f81068d87161466c463f8dd6118c14082c3026e116436185b3030215244e4457195ce15c459a45858106245a177c47d12010b0e14081370d89020644d8c4e80df0b0c0378081198251a46598ae7051e11e448085f7099214fc3ec87db23b61cf48ee811d018202fc1778cbf1102161460345e1a3ca18a40364585997e23ec660865f191201b45148b81196e190c95385950ac33bec5c9406d89ca1de403680690b2e168444242ef85863224161808100de32cc1778a2919822b9c14784790bee197c21c946909921f6c3d487bf0fb2476c08e80bf0182240429f891711f62e0465b8cb5058311e403d85d9058250542ca885b003a18ec04e83b685df2b9ca34847909921f6c39e85610982226c60382ef191115866608479197a14463f78cb4858701bc04082c308f22c9c6dc801f1b590b0e040806f28d213243ec91db0a224a4c16185610fc2130437f87eb0872343c8b5838302762e04225456180de1444040946909921f648ed92931b890b0e288828b010201bca3484c90fb2476c949891700fa15846e285f71202177c2ed87e1023a02fc03c87db0e7a130421c865f1a1e36b44b082ef1886226c5338b8103f636ec160838308964552160c2c305822212177c5b90276239c177801c8ac31444040806f28d213243ec91db25261faa288c08100de51a426487d923ae2cd476e8b28882f4a546b743a5a9ae128c57641b5835206ac19f406f8972020403791ff036a32cc65f8ae70d3603fc25384c911021f643ed8c07245e327478386750ba232d419a84390f6a0db4644838905c2105c05e80d7019e4d2c2f0824114522e041f48cb6871b129c8ff84c91aae1f6c8ee82439ac650d461641b580de47fc25c8081133613243ec91db04864a547838675053606d41459293023a02f44d641b5a3fe266c5938b29166622040da8acf1662184c57e83739df62ad2121c06f23fe02044cd89a2836b1a6c19a84c90fb647743d4859b16fa225ca0a92a70486278c57e87a717020e94595406f81021fc46598ae7094e11e426487d9193a4a543758cbd087212e478385d10fbe201c3ed87bf0f5248bc47d83dd196a0cd41b9836d00fe01ec4d48c070b3e0ac4a1894150ffe182c514806f036a14441828561003a1614176809d0f2e48a4385880d05920e3431f88ac9353327494a86eb09820a1409d801d01c632223f8c4b901021fc44d492951e0e1bac2e889af133611e426487d90fbe476c4038883252637044438c42935f36b45938c41107a36d2441cb2916621b5c56747f18102220c6d68b270fe24a4a441c4b90982020444189a91e0e0a6c33a8479135d038e080829b0cea12e478386a3040e4d1c05580a52582038c2ab80d7120926be4cd84c90fb2476c4d78afd2526343a4d7c7d923b60a1448c8ab525262f0248cc15524e605fc48c4883910604ea4d4cd570102266c23c89a389921f648ed8b11252635624cdc4a3094e2ca24c6c4cb0fb61cf44858d56930f226c60c490ba8f6293a484c12926d51df6273866b0ce24a5c1508103050a1df413588c30d8607cc249858f23963ddc75b477d85421bac231899b0fa214c440a40818252020236bc5d7110d17868ee87790b2a1d5413e81611211145e3be87bc810302043ca8d588103145c8ff84a3010232cc26487d923ae3b746dc89871aad0206251851723fe0f7419a808111f632fc514869b04ea1aac21c80fd131a13249a6938929ae32243ec87db0c8218f465e91d7245e1cf48ee8f610ef2027c2cb890b0d3e33042a287ba8103145c1ee86d708720cd425191ff098a1f643ed922f0e7a47744d180fd277e226c7bf810f021a3134466806d00d2027c34d86b527121acc2cb85a10c7a1a7c3dd80050bc2) (ReplayFast.packedGroup 6 0x25b4037821907b70f6c4df47978cea15ac099821883fb129c26086fb08c204cc2b381fc8a8b10e423c84a709921f648ed92930c56001403787970266151413b8479094e13243ed91dd1b0250d43cd8c308a8b01bc002862b0f2e15123cdc98114a91e5e3cb84a708f213243ec91db0516047405e929312da19d42e8856b0f36307c33a896d04f208ec2ab89648f371f7c40387db23ba50d44438e2c8f2f129c23c84c90fb2476c949811709821bec4b0477b825a2b8c13b812d040e04cc57b877513b918ae1c1807288c311e426487db19f6220460a82790266271a0fec479094e13243ed91dd022e26cc64c88971449023613a8a4880e710e40fe806f136a0014039808d025a04cc572846104ee32b44d88f9311cd11863158461139518ae0998a250ffa0762230c863195d023603981fd00de26d4002808d1392118413b812d1f262c8a299c5b51c91118604689c909961f6c8ee89cd0ffa04b40a4cb0d286a2b2a046c54504ee3e4c12784cb0fb2476c3d0407389961f6c8ee873d03fa01bc4da8601000a11e41ee8567026601cc4e58a2501fe129c44d8c9903b21de47b084e523ca1d5434d8347069249ac3d3808d22b501ce0968567252a132c3ec91d700e61e6c5874073a52a159c26587d923b64a4c447828b08f2245c03c84cb0fb2476c949938f094e03fc3ed91dd23ae1a74a4d81490fc251140ee8d3725e641c4855943522c2009429987970f3e1cb43bd807283fb10e40fe806f136a0014230862b025a2b924e5c12d15c518ae037813300de00144da81fd139611844e7812d04ee132c3ed873d0de618aa4e7c6f3139b04b458749cb88c2272626587d923ae3b740968b1688c31bcc2308caf08c232b409989b189961f648ed91ad1016012c23c828f21a6184429f87db23ba1cf405f88f70bc2289a431c13309961f648ed91ad1016012c23c828f21a6184429f87db23ba1cf451288f3017e178464c446189961f6c379824f02660a9c6848d9b14c21cf44c089b8849f11e4145891700fa132c3ec91db25264e3c3ed91dd0e7a526c869853f1b0202fc4a2865f00da04cc52a41fd887201bc09981fd09961f6c39e87d923ae01bc09689b50de60014127886304ee18ac13b846090c704b43798b0f025a132c3ec91d70f373b7458143a784ea277a127c1fd09961f6c3ec91db00de04b44da86f3000a11e494983a71a7204b426587d90fb60e9c145891723b64a4c8eb8291288a0774127477b89961f6c39e87d904ea3d849a6877f011618a41024759a86a307a127c69d01fe1eb43ec8ed10406093c69b827514850e9e8ed929305221bcc13b83a68c5726bc4f9898116e5118639e812d1dba1e6c5ab898113cd0e9e1038ed113621dd471841fd80de04b44da86f3000a27240998460811b07f41d3862b011a1dec3b9446189961f6c002806f0eb211844e5475989961f6c4e382771935118625384cb0fb61cf43ec91d700de0a4400284c1051e1b5476888630cba081c1158759144a104ca3f81d90896118422b8c99269a1d547b0863b24d64b124e4c13309961f6c4e489cb93ba2b8c1e18af69393132c3ed87d905221bcc15389c7051e3b444318263040e083c0bf8a2503b2066c0e641d989961f6c39e81d8938f477467d8a3b286a30544c08c9a92c311e44b0888e935b132c3ed91dd08f226b44e2c9f316e6225c5b849c380ae03624d4c9a9135d27068b591bf03b643522c8c591067d26fe14a8971278a26de2ab8e9691d32b144ec88971585059632880b102c9151626587d923b64a4c68043db84ee035c4b8817f0bf2163c152c033268d08665128c99112e325a0ecc89b1805001621c806f0266001403789b7054a086426587db0e7a1f648ed86f904f6130409681d90896124c3ce86c507b615144d787a1a526223a2a2c4cb0fb61cf43ec91d71dba15143cdcad51136279a2a2d1db0fc246b405e8f5083b3132c3ec922f08f245ac86a90b3212607640ed8025237e434c30a8619111e46f48db84a3066a4f841b6400580de04cc03789b7054a086437c88e7025a132c3ed87a90e7a1f648eb86f90c0209ec23c83dd0d3a12943d083a309261e1c3ce922b0f36165419a9431282a00c44798ae301fe0a3c36a891726964e24316806100fe02fc002451789961f6491791d7094a151434e80ff051e511436a934b2712176431680bf0a2d1e8626587db0e7a1f648eb84790982112c86a90b300c223a4849804322d6150c97991a306d640943cd87a11191150e8b58543229926f613d89a915ca2b8c14891930c9e081c4ddc2210b2a00040e149b994c2226c61e49b7854a26d626083869367132c3ec91d723b62bd465591ad0daa0ab464b496189961f648eb8edd077a35fc148896093632a4c94989f2935f2b8444d89f2935b26b4572856715c526b61de8b1f0ace2c2a4d4c479094a13243ed873d11f60ef456482b113b923ee56e889b13dd23e657c8c151476129c1584875826e2722002c69f00090a9610c806f054a0e0c43a48e9a1a65114120828d13ba3dfc57748e7995e159c64d488f9b06159c69c4875887209ec096847907ba132c3ec91d723b617ec473888f10ea23a42b38d350bc6325a474c9ad1955239e18091bf21b642e48508323065e010c8d891c90a760bb43cf872927bd223e15482890522223c850890101d64d2c591487591f6)) (q (ReplayFast.packedGroup 6 0x26d6555929508fe282a4d8ca5f106629823c0c18d099e001423c885d0fb24a7439387ef14a9063625384cf034a001423c89b10f0206344da8439098e1f6c39e8833137126d625382b1187506362538479031a1a84a508439098e1f6c39e889b03fa081c4da87eb006626fe06b942c936b081ca5081ad035e2e343b8869501ae033c33b89b3801a00820c6c4a708f210e426387db0e7a226c6428c290d4625b43e0897104ee015c0f3803303191e0600289b3136a20cc3c049b5800a26cc3348d06936719a428f8f29175926c6149847910ba1f643ed91db23ae093439e91ad0daa069c44d80bd0cba26c42b58c390fde30c24d8c479184e1fbc60f485d894e1f5a267c1a5099e21744f8827b0df24e2c4f0485d899e00142d081a510ba2aac13d86f92716298242ec4a7099e069423c83cd000a0a4c3ec824d04aa217448c8a5e90bb1ec400244cf800a16840d2847910ba26c45b984390df20ae44d7873d0fb6133a4d8c4a5133a1f5c3ed873d113626b456f86f90ace2b324d6c89b1595267644389618cd22bea443c51f0cd22c3242ec0050b420694253885d110e1f5c3ed873d1372239e44d81fd09ea3212443c005034a168442e84a70526239c126888704aa11e41e687db0e7a226c61d89198df2499a473c4a7111f11e441b4887a53a001242ec4a70526069c3eb87d9049a196632c87818cd2342232cc51f0cd2354a0fec89b185506960028659034a10e43c0855910ba27bc0fe89da90bb1a8c14985070fb64774a1a8a1f142628442cd929512da081c13b80012021156621c820110b22b742ac889690b309d410084a70a0e535c3ed8c27078630e23c0d4ad04f21f6c9048669052628f4154847f13f1196600281a50b4312e444541a5800a0f7421c88590349081628387d90fb64774a1a82051445165e21c8479040201a45708acb094a4eec26340698402141c03487d90fb630ac46391db23ae1cf48ee91ad288a1b5406080bf0a7e17820d2c4390d5211e40e981a50cb2129426387d90fb64774a1a89db040b4a7450941a58872080413a8fa10b4209dc0348ae1159a129410393bb0fad01a67d08275040203f421c869b08f2129c28387d90fb61cf48ee84e5021a47943bc8069068e027404f863b0c7a165c9c4878107261d740d28205187a0a3c3bf485984f2132c3ec87db24121c7c404c66913bd1c7e0d38293049a19a452645a188f230ac60f88c71596016c19a85a10a2d1b462eb81f710b11a0e0fb81a305160cd42eb871e8cb32aac549885d144511d625286830da111660958a86889b1cf445a43a588fa11d49b58813150d07f62ac815e80df50f4022d225116900161d2800500de223c0228cd919420a5466a8ccf294219d44b68cd70fe232346048277123226fa022c88f074a0014037804508ea11ec0fe812d08f6113423a845111ce175c27e8b4d10264d0a0fece1310263852022c06f000a0e9444781fd110e04b4447800500de13045a58b4d0dde5284409804509720a5494684590926112c4048658910f25840968b49099a1fc43ed8ad316022ae40aa8755110d25860968b4091cf37ec6fe94a11add07f614585851bfa10e49a58d6f017a19d40fe488f874a0014037888f199e3354a5687d923ae509c4ce488f911e11f44738edd105e1eb63d694ac91cf04cc53e488f851a21c414694d11bf11c963928439169a129c6bd84c70fb6223c36185671a59223e69682770266081c3ba8a868ef735e42b58d2a882f09dc09982070eea27921d2c00500de0e944b0806f000a1dec392812d082d1c9623a88e708fa18aa361c6f90de6385a20bc06f000a0e943bd84170d8612e439285eb129e2d2c31f8b008ef70e94002806f025a0a3444786f90ef6007c2f1890108fa221e09989e48ef7221c6b743a5800a01bc1d2877a933b04b457543a580de04b41d2847b00de001420b86c300e60c7458a496199ae1be465085671919239e099881326d51b0e5a6828b0d85223e6fd801f1695221e2b38d208ef7333c251877b19b21bcc94a8ca08ef711ec3548439098e1f643ed8ca123b6475c3bd91ad0daa02f432e856b191918ae0998a86882f37f43798416874b01bc096806f000a0a3423d83a510e22d021d2c28d08f6007c21c949b269635bc32e80bd03fb15ac69040738de64a52002c06f026601cc0fe862b000a01bc0968af515ee277413a83a490c7128c2528b588f43178c5aa479b96de50d456e407380de04cc21c879b03fa18ac039800500de04b426587db23ba218c25187a090c7279c5aa889716ad1e863d084cb0fb647741d38277052a12e43ef88070fb248bc4318395087e20244438b6f16ae1b5c19a85d727f22b7c1b6914105c22674206488789961f6c8ee8887112e2782443c4cb0fb647741d382770e7a27bc4c088fa90c7132c3ed91dd1642218c44b859b268a27a2431c9ef0d562d723d0c4c10df604b44d6479b83fa18ac002806f025a1e6c21c813300de04b40fe862b000a132c3ed91dd074e0f6e4b6867507b615aa1d3cb0d074e2df4585479b89821bec09984391359151667d9435182907f621c81fc882748bc8ed80ff066a0db4170840d08260e2405e87b5049604720fec54508f2129c26487db23ba18ac002806f03fa04cc3cbccad1956225c51341fd80de0014315854503fa11e425384c90fb647743cb81330cea) (q (ReplayFast.packedGroup 6 0xe968ee87cd24122b4a152c093082e001425383a509921f6c39e82a51af635bc5298d77097233fc13b85dd185e1fc445a8d79112635c22eec833241235e2152c5dd0bca19a41528a7d150e285ca5087f115090a9633485670e7a0e9415286ef18c609c445a810d0bb23812152c56704ee130437d896d0f82123c06b82a48bcb29048ee8d2d294234ac3e694c91839177670a8a831a52528413b82070eea384a2d0cad3116a09c42ee4517800a105c04981330a2e168458085671629145e36584c10df616845a48b0113ca2d04a56847d0ba61f6c58a851712021cf45698241116a17760868b430bb30274327875c8b430a3c21c84cb0fb2476c8eb91ad0daa02f42d0865d0ad635dca058d6e8b433484a138d288a2f12943948836882f024c00285a1025a105c392878b025a1f8c099860103a60f749b594ad0fb21f6c8ed91d70e7a47742ec8b15185e202ca228d791286294c2f29499116a10e432083670a2d176625294ad0fb647743ec91d723b60a4c099936b025a1f8c34e860103a60f742b3879f0d7e2c0407f828f049a46b440594450daa068405e80bf0bba17641b3865d0f4e1dec31682730d6a1dfc2d181430f764ee434f47e38526069ca5687d9049a1ca458a4417825a04cc20b46bf9bf62d044c88c5708f617942834417812600142d08725094a1be41ee936b09921f643ed91db23ae477435f8417162a202ca228d791286294c1b386ab23ca10e43208516882f129437c936b09921f643f187db0fb24a7420b8b4a8fc74a74580479f8fb24a7456947298cd23b0c58046bf812600146b7929d16810b46168856f06611aee2cf8dde8cdf19bc35d84a3110236644588a5e8cdf30ec6188c390946535a21ac8971a31063e16186130869034e0ad819e8127024c002829d1f5a034c094812d0f2a063c33746bb9b02080452a468b8fb6268a337c4391319063e0d3818f23ee33f22fac28702020a7c33a896d268e06b40f389050737035c4c4438d82ee15040f781af03a219dc2fa419b82ee517441f8236831b475c8ed91ad0d7602f476d416b852e4afa06cc1a70fc50296a19801c812706340498b11014a52b205cc29702020a0c0d391fd11fe1a940cd81911d8d0296002818d1366024c05287d923ae2ca455a8afd0d2a197433a92031669029659887db23ba0294567943516662bf4055c28709360a5c08082070e1a4054055843503020e6c33788748157081c14b8677046d029614b8101034e23d43f181c3040e2bf2049c4a70fae001405c818d012630b40b589b30bd21f7c403859f17620e3424d84791ab21fbc6b2829f003a33f405580a50826026c06c846b82f207ba04dc1ef28f205e404d44138ba217c42f9860b086a157c5ba85c88127063405c816b136617a43ed87a9000a0a0c8fe8595058200140d387e3003a00e414191fd0b5e126c2ca800311fe040423c8d590fde50546b282bd09720a7c46189470a9211ac04986bf0d725014941801107a21fa4923843f24b225da160c7db23ba358c4dc89b4817326cc160818d02d6129c3eb84c1000a1f6494e828709361a8414b84a7020211e44a589bf10ba02e4103901504de06b419f860d0e0612e433a896d0ba2079c20983fd1209183624d9437058e0b0a05cc00502021a8424d87db0fbe201c26087d9253a252c4df885d066a1ea491784a708f20f7468d84b90cea25b42e885f1082625f41b68019089601fc1808d171832167ca18860b0c1a06dc29d801d05da02e43cf80390e524f7c3459062937f0a1c3508297020247ac049801c9297130400287d9253a48bc143849b0d420a5c253810108f20e545c0885d066a346c25c867512da146c2e885f1067e104c1b68063087e0b84137883f28fd21766e2929508fe2f02160c16b1366063400284c10e0a4a5442e87d90fb6477416080051d86129c23c894b0fde377c4408c4a929737046e1815f188524ee337818108691c363508101050e0a5c103826f035a40540c28183026e0ce4a0e46ad852e040414181a711ea1a9447f867a82d726cc0c6800502d612e44a586ad0d0e1bac335867110ba1f6c8ee8243033623d20b5c005094e26cc080818d02d61f5c3ed91dd1aca0a5c16086a1050e346c103826f035a00744df833885830a5c0808de31a3650d462781a70e1a086c3f1416b800a26cc0c6885d0fb21f6c8ed91d70f521efc8ee880b235a511436a80c1017e14fc94e893b0872197c0b589b91ab60b046ac49b9970233f20b5c243094e11e400288f50b2a05ac21c84c70fb21f6c76191dd1ac626d69a28d5a82d7069c3f188f505062e040b58f2919f926ce0c6937891870a7c25c94510dca19ac2f981a7050a230c0e64947a802251c9d549b196660d445674081810229ca0c6c133031914e63ed873d1136305a267c89b185106963ed873d137106360d28005099e063429c89f1093a20cc4f9449d887211e425284c313c21f648eb89d902ee15040f7849d03a114e64d88539136652b43ed873d106626ba29cc9b10a7220cc3348b0e8a7326c459088871366528429c89ae93672dbc56f88b116ad26c625289b112c20ac456649b1894a11e44438439098e1f643ed91d70e7a226c47d89ad155a1a5432e920315a91e061588ade831b0694002818d0f0226c44da94a1141a05dc2a08263035a06bc0e892d10cee293406b80cf1365) (ReplayFast.packedGroup 6 0x4b425283e308720ffa1f1c12d094a0f8c3eb82b10f622b643348b0687c7129423c83e30fae0ef43ec8af123b653043e291ac87c711e45b18ceb08724e3ca4d80bd0cba15ac6a140df9fe2037a124c69d066a174c901940b06da0f8c12487a68a8b354c67d866919090ffe58d8479098e1f648eb94451b1a29642e883bd0562329c4188c348787363c6c6898514b1081671e8a9b040231d20c8c8971641063e23c8998817304a459640819b8650d4621406980d204a423c800500d2020409994730872131c3ed91dd0202064405c8205166a313c45e9435051235946f1849b050e346c103870d202a07bc2f6818e840b11e421c84c70fb647743ec91d7079a2b3c58887d3286a174459982050e1a07ba102c479079a2bf205cc0b90e1623d42ca82c0832311e4a3984c70fb2375c596929d1ab90206034812908f2001404094730872131c3ec91d7057206445968cb907fe36f20c8c3cd1e622b9a040c13300d101f6a1a8c2280d301f423c800500d20204a39843914e629ac26387d9149e475c3e985d128ce27f2040c12d08f2020454f89f3032208142a28aaa8323527c38f87d88103519423c80810322108c1e684c713b61f6c8ee94350a8a27c20c8c9eb040a2a7452c86f90ace2912040c29308f2069c04083cd101102064f5824d111d01a603e8479000a01a4081829d078651cc21c84c70fb61cf42b880811a36069c0c892428ae311e4a398439098e1f6c39e889b0fb2475c14e81030ae2165c48587d30ba2519c5bd4597a48617443e94191945609f472a81908ae3344c6238a2b04fa069c9218d5d0d4a06421e1c12d00d301f4260813b00d214f42b885450fb61cf444d859703fa32141e181a48b2f09e490486588ae314f43ed873d113611e41e68571159a26b410382770ace1dd437c8ade8ae309e4904899c80d30014a3281d308f201a421c84c71b22351c3ed82070cd209dc39e859711cd01a600280690a8b09ec48c4069a8ca074c23c85450872131c3ed873d11362b640348c768a8b0a4ca328479034e151421c84c70fb2093458d454584f2519433487d70fb21f6c76192091619145e52f8881142513d64f083cd851e22f215ccb35198211846eb407d88f2001403e8439057204b4539851714d50ae62f2843928ca131c3ec91d705723efc79889dc8573519426387d923ae21e203ec07d08f2001407e82b9025a51cc21c84c70fb21f6c8eb873d0f7e0f340408d1b1bae16e48c98dcf0716028c7bf810b076609141a29388879b226c09683cd1e6250246038c89048216e48c98f7f196d0f360968cb91dba36f215cc47928ca0f3421c84c70fb21f6c39e84f5195e36442308b35135e1be415c44f5a3ae15142608d5d194e2c6c2fb8d02879b519423c84c10872131c3ed873d113613d41e685711982118459a45718d521be415c88e6879b375c1e68c7889eb519421c84c70fb2475c2f08fbf0cc63cc42b884f515c5178626085e115b2308c6068c470bef1e1c3f086f911751786260813b079b1be43ce8567088e34ec05b8972849f0a4437c873680fb11e400283cd00fa093c21c85f70d7d093ea328439098e1f648eb8a61144e3cc452c407d800a0f3423c824f00fa10e42fb85e1293e1f6c39e812d1215093e23c824f08721a1c2fbc4a5098e1f648eb85f71e6204b464e45f7825a3572127c47928ca093c21c84c7195e1f6c6c88461161e0c645b9424f88f210e426387d923ae093c2a2cfbf082f3cc4572424f9aba329c1278b1a879b11e400283cd0a8a1a7c20b45178a2e28a22a2c47900fa15142f0949f0fb61cf409680808bc339041008c788a8b10e423c84a5098e1f643ed91d70e7a226c2a28f311826300c1e18c068a8b04b4623407d88f2519403e8439098e1f643ed91db0e7a47744d7889b0a8a4c4463c407d88f210e426387d90fb6475c39e91dd113601f47df8f31159101f644d843908f22b6463b8c0d11c60a3ca36934b0daa01f405f86610bc10f3623c8005079a17dc34fc69f0d7f04b4539469f894a10e426387d923ae04b45358f31145117de23c85f70d0f04b46eb8de3293e1f6c18c8d1a8bef11e42528439098e1f6c2fb828d025a32fc18c8c888bef129421c84c70fb2475c4809409025a40dc6de43cd88f200141e68417882e179654f8a3b08c227ca20bc41713d627742eec4290a2f198ca4d4417851e22f45358a330872526c9c7865d017a15ac52243cd800a519423c83cd082e2dcc21c8b35098e09e458784c993021f6a230c28b1179105e0029465079a11e426487d923b6105c6eb93111981105e23c946509921f6c13c8461051622f46a389811c810f3623c8417079a1f643ed91d70a2e3cc457b831915c5145e5b28319160d105e23c828f117a13242fb89010fb21f6c32e853f23b61cf48ee91ad017a02fc060865f082e15ac4b585e11ba9105e6a2892b00d90a96251890c8157174c6d64005882e04a41528093164e355c15280930a2e31040558db5074a36dc21c8417000a132c3ec929d1b7217d468640ab854a024c6ab8005054a024c20b86871b724a743ec85071b6e02ac6864517882e0a940498d570d5a0012037ca651b7231046d784a500dd105e04982a5082e1e546ab4417a6f20a9609682a4874b141c911815e854b04cc28b8005082e024c1528b49169a2794a5687db160209dc1d288331695)))) (q (q (ReplayFast.packedGroup 6 0xc86103829b0985089e103864f0bca089a0c4c06908aa11e421184a1098e1f6c3df873d0fb209f414d80050b8a061c240864f232616fc2d783212706011ca0e9273278a062496744819656118465b445588aa11e421184a1098e1f6c8ee873d0fb2081c13e86a30bee2e3c2f681a90d0e12043458a710b363d74357468b8f7e1cf40c386591b991a1e10385e5043d19668ee873d1cc517de23c84f50b8a225c65e8461166111562fb84630dd63da422a87c68bef11e421184a1098e1f6c3df87d9040e09f49bc85ed0442087c2fb863b013a19648f98a688cb31efc39e81870eaa37322fbc6a304fa2e3c0d4829b040e040c75b85e5044e19243288441042617ac66445e5816217922f6c6a304fa2e3c0d481610bcb0aec1af45c5945211844f144f5997e118459943bf840e09f414d8a6b19720efc6e9849d1baa4de40818eb7178a130e44e81370ce605fc939449d912e12563d68820877f081c13e829b1b7a128c3eb87d90fb6476c9498b2d02063adc1358dd50b721bac4d5870e84d709f41df41a5826602e40d284790846128426387db23ba081c03488330a1a04b4135849513de27c42cd86af1d5e276224ac4790846128426387db23ba1efc39e87d9040e09f44c0818716be23a40aa889d0ca22552135c4790846128426387db117a1184120826b086b28e4a6b8a3684d71cf4103827d1302043404e821f02aa2e8a0d2c0b900d204cc419850d295a00143ed91dd040e11e40d28a9b153a28142cd886b1139069613e898117ea055444e895d1df502e605c86ad017201a400281a51a2611e421184a1098e1f6c8ee81a70366147c3c68a3f086a127210cc73d0d1636f20d2c0b902eb01a441982791f26171205cc00502ea04cc23c80b90252178205cc133017105d60348495043211e42f08ba9191211e42508423098e1f6c39e87d90f7e28fc0c38d110fbe201c26181a5092609ac3758d170b2a16fc35c832119924e0c0ba8d0f0bae525430541a589260a1414d86c9034a073432581ab0425130e23c84a10846131c3ef87a50fb6477439e8a3f09ea34649a68f6109ca1de434880f106920c6c1c18d0a843304b423c84a10846131c3ed91dd00d220cc13c84791f26086423083a6892b001426184948bc32bf42308c88817332e405c84a70fae1ee43ec459788f2151699a80831b79061e07e838b1efe042c051818689eb28fc21a8d16898704b46894495892a21fc3eb44958fb2476c5838c93252634c21ffc49502290d461038155043e3f6444e434582aa47dc04a81a9067205f4a0f42fb84c6095411142b98e221eea089c6a1022502961a280a485632e3c2c591e31cf5092660c83511a31091632e8694830f0ecc1228186847315ac41d803500ae4b3c80e41fd830a0bea0d2c1cd0396098c0d48157031f0aec11c4069831e04a40c78069034a04cc0029473166a37846eb8479117a0904a6b8de3050e1a8415c8d650d5a040426087031a3618340d7816a834b063c00281a503fa04a423c8d5d079a2c420fec1a5031e01a40028129094a11e40fe82b108460f3426187d90fb6475c917824916510f8e0c181948563129423c8b2d051e53043eb83bd120219743ec8cb90ba2476c8d680bd24022f120fecb31079a374a0d2c133031f01a400284c1031e0694a398a731bae378409d853d05621f6c62791dd1a36225c6f18d650d42040c8f58cc1000a375c21184c10e061f5422385fb1381069623c8005025a51941f18423098e1f643e181a5155227cc45e80c308c2298414482411476535c555827b0a3e28349c58177033615040f7865d26b606bc9b6841d09e22a5c2e49190834b11e4096946507c6108c26381fd07fe342433481a487ff04b423c83e3195e118459141fd88f251941f18423098e1f6c39e889b23ba0ffc0e984f5112e151413d851f03fa26bc45e82411efe04342b88c7289eb35443348c8287ff11e4a3283e30846131c3ed873d07fe23e423089a887ff11e4a3283e30846131c3ed91dd07fe225c39e889b04f213d457c8c9b0a8a22f41208f7f021a339c2b8c09d0c9e507227ac27908f2519421184c70fb647742308b0f138a081c2b384f5006a254444e88df0c9e4a6227ac20705221b3411c855b0cf2191c44e895087ff2dc42308cf887c7519423c8b671c7e2a7c3eb82b10fb631e48ee88971b22351c72082910cd2081c677828b08724d2c05e86cd0472156c33c8647113a2fda0c7c06908f2001426084a507c604ec1ff8423098e1f643ed91d7245e063c6b082491ab1063e23c84a50846131c3ec922f23ae1f6c0c78a6f0492299a0c7c29908f2129421184c70fb61cf43ec922f23ae226c0c7849d0492165c621449d9a2e312c13e851f2412377a0c7c479094a108c26387db0fb248bc8eb818f077a092465a418f894a32f40c78dc087ff129423c8dd314d61f5c1de82b10fb632e462391dd112e375428f8d5c87c7129423c812d07c6108c1e684c70fb61cf41ff84f5163e226c1de8acd12c22b921ffc479079a0ffc4f783bd093a27721ffc479094a108c26387db23ba1cf43ec922f23ae0f3444d83ff0492225c2b8888715a915c623c84a50846131c3ed91dd079a1f648eb873d07fe225c1de8af7137a50244948aee87ff1cf447d8b0b0cd23cc457a43e3825a129423c83e3153627ac3eb83bd0fb228cc94e8a5887c7) (ReplayFast.packedGroup 6 0x6c20a4c27b1116115c23186eb11b216cc91540df9faa084a052c2850149031615088c106bd02e615081030d46037a052c2071d6e0c82040c5ed0ea901f66f7835e80db0ba42fc8557107501a605c8069000a01f40ba80a5018a04a423c84a10846131c3ef88070fb61cf43ec922f00da020444d814914de293c44d82810542040c3518207171e27f40c48187145206b480a8695057619cc00641898ee228a40c3c6d714cd020603684790942108c26387db0f7e1cf43ec8a15030e311448587d50dd6464c32782810d460ac2036c4790942108c26387db23ba1cf4036889b286a29c2036c4790942108c26387db23ba1cf43ec87c3245e233450a8c4d01fa1a6c3bc8f6109ca0d1c04f938901020e3c113806d118a0fba036c2e705ca01b2062cc47025229ac10c889a814b11e4002817500d2081403e824303b2126c05c80c5014a2c4403484790bd2001421c84a1098e1f64616859f01ba1f7c40387c30936130445e80c3051206245d88b8103f6111c6ad91132216120c175894d05c21724168841301350296002847900d201f40ba82050486126c0ec80c50872128426387df100e1f643e180b9040e0b040528b2b07162ad44418ae70d2a3bc43b840a588f2128426387d905820d0c0808281268e081c14d849b01fe22f4061824b014a40540d6860d08f2128426387d90f861a8c19f8245066a4e241c4838b08e61b6c34a8bc2848b36ec2c182451781029623c88bd0496128426387d923b6227c23080c301fe1f6c3df87c3090232f41c585830906167c3da8665066a0cdc052834d205d0d0e2508479159e03fc45e824b188a0e2c3da833518850b061038680818b10e4260860108c61bac16187d509f213b42f584470e1246fc06e8189106a4464062854283b300140ba8069040a01f4121843902020a0405c8b2d03b2357414d8207178a165c65c901508fe1832121c17526f108160ba807d01724de40028069040a108c23c84a1098e1f6c8ee82430582172c1a58acf0686090445e434b89821c1421194351bbe167c8de8b81088d0d0e62694d718950b0623c84a10846131c3ed91dd04fe04049a38081066a26c407f88bd08c2092c4c793890bde06b41c581ef03060ce4160943517023732160c3ff188908165968c471baa129c4404175825a01a403e80b9040a08540ba424984ee4e2c06e4175826605d20c8c47f24cd05d6034824908f2108c25084c70fb647740ba81910ab21e020bac479117a09040ba866f08f2108c25084c70fb61cf42b3847f0582226c4408a0a858311e445e824109420b04a6b8b8a8583287c42c8c8082eb11e445e824108c2108c25084c70fb61cf40ba843529ae226c60942498a1a01a2102c07d017201a410282158dde240a102c069000a04cc286887f0fae1f6c39e91dd040a085444d94351539085650d885918ed08164f5889b15b101f603e8129017201f409982050492085457e82c119fa11e42508423098e1f648ed889f117a092c06180ff0fba1ce43ef88070fb61ea4687891b1832345c19a807f00f6167c9c4834b069e0e2c1c8803117521c5400e81770f2602740f780f90ba21d7c30542c188f21782124c20500fa04cc0348479042a1bac143849b245616cc23185e111b233f210ac205017201f4099842309420922102c00500fa04cc68941d989360a1c3758463100248ac2948dbd165a129c3eb8d5d0fb223648ed9293197105d623c84a10846131c3ed91dd0f36118467b8881182101f605c8479000a01f40968d130942108c26387db0e7a261c51f414989421bac94b8a670ba20cd41b682e30706298a03ec4c1027602e40348833000a01a403e814908f20d0c45e82410846128426387db0e7a05d452494d7149505d642c84ce82930524377814904f64e2c6814149960e081425387d70fb61cf48ee8175112e224203ec07d106611e42508423098e052429c85168323276ca1a89f082931bcc23c84a10846131c3ed91dd0e7a1f643e191db032217bc1d6865d03b20524061889f07de0dac0f78233223907663ac84cf1521064623c84a10846131c3ed91dd029211840ec8a2480fb20cc43f87d70fb61cf48ee807d02eb133c54e40b9817205d40c883a7025200145c08dc700d2357423c84a1098e04043518189053e03648f493ab042a165400e82c0874f02e40ba819100d24de415081030d4600141d380df834e037c1af43a780d24de474189a0844f02f41af41a589fe0ba20c8c133025a19a40348833034a11e421184a1098e1f6c8ee83a7044e2c7c0c889e0874f0e9c03441a5825a01a400283a7106606945b189eb093a2d921d3c27d1f2505d605c817519f9062664e8461162105d60ba8133017201a4419800500d206243fe8227025a0d0e23c84230942131c3ed91dd074d089e23c84230942131c3ed91dd08c21e5a0d2c4a707850626096887f0fae1f648ed8ca71a624a4c58340b980d21a8c26080b9040e062433491eb1082040409d4189817211e400281a50312089c2508423098e1f6c3df8101040e09f4034829b08f204a45c084810686007404e91f30c7622a442d434388f204a45c08481068613d2113c479197204a45c08b2d1b8e15120c4c1a5017201a400283bf08f2108c25084c70fb61efc39e87d9040e09f4034829b0d4611540c48103171e17b475b81a9044e0c845e1818713f9)) (q (ReplayFast.packedGroup 6 0x33720a1cc69095e303a0a0c14102861dfa1d5c38b07690e9e254945e87231594305434d8baa0cd41a6434f850214021a6c0831f050d2e2588682868f09d428443438bce084a19bc15523ee254c1d580948643084c39542e784d60bda168c55103dd0ac6243859f00e301c49b0889a855b06ac09b42ab85424a5c27381031ed20aac3be83b0854b084c3744289a7da0f7c32a426b8aaa4bcc0f7425982fe507a122c95504c625ea113c10105061f920c3c0bd082101f6273807d0cfd020610a8081030d08560e180ab042a01ba055c08100d2355c09980690102355c096800500d201bc0408d7301ba02ac9b5949f0fb6477439e8d79162a294c3bc846109ca16546509219185e0e940dd8d770de6441a10cc08119f9070e040806919fd02ae0618b14810302ac0948080815702ac0e1808100d2001410c82c1164e10e46d893b70186129c07f84c7117a4ddc3ec824b0f8636bc1c5848327120d946d6412b8dd6118c16184ed025508660558069164e01a40e182a5000a02ac0408db11702380c45e82411b6e0fa46d742058cba07820e1c0691a1a02ae099808180de01a400280810156070c1028a65043214f43ed873d08fa089c10286a305022e3c1038245188209c445a810d1b5e02748c9864f0b163bdc2e44245840a040c14d80a5177d089e3758463252e139c2f581818cda084c0c089aa843336c4102c6a305022e3c377868f09ce163c3398213026e26ac2968e7a8387020403780ab097a01a4686806f00d2001426086ef112610e422380b721da29040518d228157020426080ab027601bc0c4c6ef0acd02ae03480ab1481052613d86ef271504ae2f58708815701a4686847d010201bc14d86a300d20014377827b01563494a4f87db0e7a2c0445e8461048232347bf8d231126124c23387ab28921914325851f108e0b1c13640ab88fa02040378069000a05245808d2508c23232040c0690156299403480ab1b6e0624095936b000a01a40558db1293e1f6c3ec87c300de02048ee91e50ef2145439e84e51ec2027c0508423094201a44ad8dad0c7a3104033859903861a2407383ee83870b941738884831301a40558d0c82574de4055c12d26d60014034806f0156527c3ed91dd0256081c0c481c3150a27940af8461142e19a451641c3840e09dca4f87db00de01a43ba8b4b08c2335c0c88bde831309dc9b5949f0fb606243ba8a8313ca1bcc9338461145906267098b4b0de6499c2308cd682574dac002806900de02aca4f87db23ba2c0445e8461048232344578d291a56057c35a88a1183902ae7048a81015604b45a240ab9a4a09dc10387750fb6141a037c069015636e403480ab1af6001403480ab025606245a68459015601a4002806f025606245a6810304f61a841488e0b08fa14f43ed873d0f7e34b41038b8f0386381449c88b523e6318c31d889d17c10626705862b08fa14f445e87db04821cf47bf810d1c0a1764696412b800a01a40558e0b00de385c23d949f0fb61cf48ee899518c606245a6812b150e25647b0863b013a1d74696418984f211eca4f87db23ba1f648ed862708c2090466c86b50b2a482412c86df150d061e0348d56815701bc0c38189040a04a40348b271b6a030c0558ed4831308140c3818900de01a426087031b6a34343ea8a7f293e1f648eb8663240636b2102c18700d200146d841c3a326193c2c582210386478a0fdc4930c9e479a0c3c12d00d200140c38d7300d23efc58a4187826606240378069030e08640fd847d040907ee0fd83cd293e1f643ed91d70e7a13545808aeb0cd2168210ccb49150611f41e6418780d20014467818683130624484818902520014034806f03120864a4f87d923ae1f6c1138db71aae47740818db509aa057c5328d0d1966310410391eb04fa000c32c4227825a0626034806f000a062423d93431c2638240618ed50ba637ea0c4c069031209141e68226848b01a40028db1026606269b5806f00d206240fd83cd293e2d245a587db23ba2c043e68b1504d62b4a0c4d36b00d200145408e09168a381c6d8818909d6090e2529470831309d4367805b0baa1fec94d8cd080df01a4121806f025201bc1228189000a01a414481331f7e2c9a144c8d31ae60b04692424580d2062423d844f00de09140948b4a848b00140348e090846030c14786630cb506260348189048736e4099806e831301bc034800503120f34094822782662c9a0c4c1331b6101be034806f08fa4dac53f8a650f0e2902037c0690312089c121824505021a84a4f87d90fb6475c39e812d1b7229946ab94091e62081c1208cb3108204342b8806e848b090c260949f0fb21f6c8eb873d23ba04b46dc86ff14ca36dc6ab8f310fa63d843bc8cb30ba202742ca81ef28ce061431290e7070615e2121c12d1a19089e0c48069000a08660968db083b309542a04189831201a40ec847d150e08167df89e483b308140c4806903b2086437c8567044d08160c4806926d6086410282279af60f3458a420580d24dac0ec81fb040a159a10ccdb9079a2c9a102c207293e1f6c26086ff04ee1dd436183cd169507ee54383cd13c90766a4f87d923b62c044938d2c831300140348e0b119e36c40028069030f2d1414784390c224d2c6b982ad1a4905d613c938a80fb4a5c2f38ecb09ce0a8408186a30c5e18d43e8826f00fa) (q (ReplayFast.packedGroup 6 0xa142e191fd131634cc64a8b09003e3532089c11301ea03dc8254113a1d203c4847410b81aa02942e18d151df62f1a052c10b025a2f1c06a812b058204ac05280d502160aac6af815502060a14350820705322e3c75b889d026e05fc3b181d1264a065a052c0d5021604ac6af8103053202941608702821703540958113046e09640858bb684b30a14154825d23ed08de06a810b025623745db420d84ba06ac40a41139abe042e09580d5046e159c4198259158204ac06a8285022604cc2b38259040e0a441cd82ad0c9a1ae431d86a1140e0d340b081e917ba121c1488bfd17da0abc21980a305861cf43df83b7041a042c1a482cf05e50e6e142864f1376464a1a6c1cb01a90ab6103875d23764a6405a86cd0ad6004c9c24259840e09649ec82ad11390b062dc8efa846f08dc09d424f88be119c21a8518846f04ac06a8345178d04ae682812b0a3e0352095cd0501aa3454142829102561be4154412b9a2a04b411b8c951a9235345848f8f025508fe00380b28257349c1a68d3281ab03541be824f01aa04ac11f86f90ace30da11fcc49025708fc12780d502561e1c37c85090e7604b42b3828107e22c7211fc24f01aa04ac37c81330ace296a095cd5f047e1e5406a823f025229b41278db300fa37746e8889b0e76475c3e98f310ba232eca338bc680fb1bac0708281252e04ac2f5807c847f357c597813b049e0b046e4849b020203540708ddd040e0a04350841f1ba2104c65d82970e1a05ac80a81ad073608fc33b893a883f0a3c331841e8827035412780e106af0d5c6ee43ff85023baa1e1c2530b25093e61280d51a2a52ac1278d75025a2c7413d86f90786296c44d873b07e3499c8ed8ca9252635f21e1c1331a29093e06a824f1a290e4625983f086af007c6df40d581aa364c06a839107860d5c7228dd918f6081c0fd8e35040e0a44099812d15422da445a8ed10e750e4606a83911b250f0e06a8d48872303546ec83571c8a04b45b492b107850d5e06a88331bb106fe10392b30aea3d942a6883a830310943d9414385aa0aea06dc3950a35035606d80d5025a312206ac0db025a357c06d818101aa37743ca8dd11b7e174c38181430cc610a43ea927d1e89050e6e8870308521f5422391be81ab060406a8143037e357a0fad24d1cf607d20e0c2811fba193c8c988390382081681993d1056d0706267835f050233240f787f906ad06fe1a58bc681ab036c0948a6d030232ec0e08db31abe125c15084bd0502040c35080d48313464c41c85ad08b2011c664855724e5060606d812d1a29050e06d8db302520ffa06dc0db02862b6c63f8c3703024ac45c341818302303a0a1c143163a06240a180db16da08140df813313da2b0434a81770cba2d4c0e7920316b611344144205837e036c0a18b6d15e617547c781f70312104c98189ed163a09c40d1827b0522081c102873b0eca22d42808b5a840b1a748eb876b0efe081436941bf9612050e0c484550286118c0df81331f7e362c52d8d7d0ba6509c414882d0e7a201c45a8d850c9e464c8048595072235a20dfc133037d118e06d81431b2d11560a18d04837f35d452d82b11af9050e0c48455040e050c09981bf25624a740fd873b140e22d45f641bf831211540a180db037d073e2b39193206607ba0dfc567040e09ec35081bf1c6e193c8c981fb0eba46ec2ca8695015200043f581ad004240cc81541bf82662a9445a873b0f862ff42d482070d2a1dc432e80bd083a0e3471d41438312115426c813302860a4410382af1da21cf43b38803037e07dc51a81cf116a339432791932012165427c8391198d06fe13d86a108f209c445a84630c9e464c2ca8001037d142645a889b1c01136606d84d88a03193c8c982210b2a513a22ac0db08aa35349588baa89f3175495e41438826050a26cccf5107a38aa209c13303110b0e7df8bf2839f3efc67441899abe345406d8b2f0276081c1408ddd0202126c0c48297202a3efc6e88703058619dc0c292728313073c65d40db846e036c6248189186d050e0a1841281b720cc06d8d5e87ff0ffc53641cf907a36fa06dc237031208dc0e78dbf01b604ea1a5c4970d2a116424093dc81b72cbc41e8cbb099e036a0e7cb2f046e36cc6df834b056232ec53685f501b72f1c24d82810d2a05dc0e784d926fe40ac0ae809101b508de68281491a29035610393471cbe11cc275835f01aa032c1d09193107216b422c80471992155c11b4413968e104c669445588aa2c2227ac2810e611206140829f0c9a1202007c4bd0b5a16f422c800f09ce0adc35c938289d74bbc3a144cf899e16b42de89310a92191c39f44cf892e4f745cb89350c9a17cc40d44c38c9623ba240c64709020adc939861d030a04da1abc839053e125c350861d03e207bc131826902f609b41d78087072e45bc42f83d90db60d5a24ec4ad1045120624b84d90c3a084a23cca35107a2a32231cce5107a386222cc5ad0b7a084a22acc95107a34ca1dac5bd1269050e0a183b4886b1364372416d850e126ca1d816c84b7096c178c263041619ea0c0c01f18d104ae37582f10c7d038623186eb025603843398180882720f46fb44118d723f421ffc2b11b7d06363a7818c878733c400f8e26877f0a148fe43b5946a28741a58a8c8763020c45143ad853649cc9e289b70dd1050e0a181c10562) (ReplayFast.packedGroup 6 0x15c28387db01f2500412f8981048207cc51942418a0e1f6c8ee847b117a090435a85951df627da12fc13304ee260451340f98a0e1f6c13b80f9040e097a02bc2150266086426084390492129c1a08a3908fa131c65687d90fb6476c39e80570366500423e89130d46337c25d896d19da22f444f824100fe01ec086810f00cf027c05087072765015e21c82150432129c09984c1049228e423e84c70fba1c643ed873d0fb21f0c8ed8cad182609c4a48810d00d6019c04e809f0eba18ec10382771faa4e1c124891319ee0a5466f83db19da030c44f807f0e260a8441d93c52476015c01a8ced006613ec1bb8ccb08921d82150c65d04260fbc1f686970afe0b941c785630f79097e3ba8a37074a283a124c277092e1bbc40987d50d8e092422391190186329c22c856a843310e42658af50266277410c8af704be2b2413b84c884bf1fc457642198266277423e8af50872125c10c8af9094a131c57287db0e7a097c57788b90c9e2b243ae82710569097e57c813313ba11f47bf824112ce240210cc6ef0f56204c3ea863b15e2108457741f3897625b207cccad180a0e9465540ab80fa03e41be80aa81f307cc26080f9170a04ea07cc0f9197e32740f98cb71f4228a41a28b9283e703e45738cbd180e0e9465f40f981020b3c07c41438b863bec42240f9898203e41568ae7197a32dc66084770a2103e607c8b8126f103e6260813b0502399c21c84cb0fb21f0c04e810108720a045738cb7133632749a38e5f01f232e4061825f0d12107207cc10105024d1c23b87dd0e721f6c3df87d923b6027408484970682146c4b686fd0712101c2c780bd07ee0ecc45685f9023603e415e86910a960f7c27490ae80fb050c03e81f3025a32220f9c1f3025a02aa0f9c12d025228a423e8cbd098210e410c8705197e09d47d08cb703e63304252805b098e16542ce87d90fb6301c8eb91dd0bf632d490191e50ba63bec34283770af647220f9c1030d460a8425e929703e60d2210cc439025228a423e84c10432330416182ad094a301c65b8045098d086610c8c07059f170c2b04219825228a423e8271043232e4a4f87db0e7a22d40868cb7013a193c3a98c9c843304a4514847d073632d443b8cb6831f081c1ff40ab80d232ca03ec12d031e050c644807d06fa02aa0c7c37d00dd050e09682cf0542050c260821905de0bfc0948a3f08fa343c26687db17520c5c2e187f32586072c13181ab0352056467e8213031d0c5e18b8129147e12f435181031a321c147d0875519c64a5c2738d1102ae163427f849108e648fc1cc88ec862f04a451f83170b861fcc9618936862f12f415086a3020634643828fa1252e07cc68842ff9a2e086460c81f71a1e175ca5687df100e183c2b282e885df050c1be821885d30ddc68542cf825a050c68d8d0f051a178c09482ef147d0b0607880eb21c1069682c80e72099062617f93731991050e21a81430a2e1304096827d0102062423287050b863bec1db8bb083130b3c38283168287020425e82a10982069428b84eb0582050c1408188828712440968705252e139c09582e90b1e1634978836102860d7a160c4bd09d604b4427820702520a84351810305820a0424b846f069a0d7a0d2c081025a130428b8501034a1c148c98595087235646168d610a13175c0fb87fe834b12f415086a302064a5c27381f30349140621c8129025a247c52785010946131c3ed873d185a22d46ad4501825a3562160c91f0a024efc1608dc310de3732160c5090582128c3688089188914062808a708a2f0df404043d988d20f62284cfa11b750b066e082c11b9514065378a670da2285227cc15d26e9138644a877887b3124442583d889b31304225843922d512ee036858f0fd511961508103252e139c174855303561192241c3650905126e2f1899288c73b742314435886a04b4037812914e6130424d82ad14d211dc146887114cd126e037812914e60a34538847b06fa534453744798bae3712231c4d5151d10d621a84630102128c23e84c1025a0ab421c84c70fb21f6c8eb873d1dba373c45a8c4f06fa0b0a231c463086911be2378fca88cf477439e82751ec21ad404e859509c1118e23e899f025a0204251847d1bc610e413a84c70fb6477435a859508c60df46f044638fe226946274455851a5344635443580de0df421a847d025a113614694d11b8110d60968dc4884b31b42178437084a3192219c4a508fa131c3ed91dd21a61a7407e827500b61acc17c85a6884b248c62944218146097a20fc2d51149104e210866308e90fc62fc855508190ab614082ac876f17b40e5434d81963cd21a4d29709ce154c25e847d020612441a492ef05d24c7c1a6867f0b1e1634a4287db10ce1cf4087836121e60ee48b591b7237a06ec3048c1087371a8c25d810323260d547f1434d88fa131c35e84a319b50d261bb8423086e331218bc27d09ce4a5c2a98964859f170c77d88430542170c77f81610fe606a406641f39fc60cec0f942c3892e170c27a42c189460222157c93d008d0ab632787d50b6e1c0a155c2bd05c60c5a14cc47b08fa292a12cd2b7224508de7568ed0832f0a2ca03412ba63e13b490b410b8e0a4a5a06ac03b05b5029608580d5050a02948fd85c3039604ac10e919323fa262ca558e9b0bf61bd4089412b821604b406a80a50216))))) (q (q (q (ReplayFast.packedGroup 6 0x63c11bce2d1c620bbc548418f894e09048c98595031e11f450c8a93104a2a3a0c7c2410faa464c25384c70fb61d9c3ec828b01fe063c5478e2f18d635fc34e81a304e20a4411b418f92fe2a4c6378d83034609c40fb818e8483129c15084c70fb21f6c8eb873d05420c5c231944708aa22d412043179c3a2a4c45a8c6e85ff10e4167c28b062d0af609982ff28020b3c15e8083087211ec145934b017a1f04170cd7f128a012c52a42bd857a0b3e00284b9002a0a2c1708395092223c418d8419062e020c548847d059d0c6e1ca84b9127e15241f88110862f129ca37811e85c3001425c801505162a5417042cfa69602f416742ff800a12e400a828b05fe0c5ca668083143231ac46d842500950c5e17f828b057a020c21c847b094e4d2c26380bd0fb61f048ee815f1afd0af623d82bc85ff001425c801505fe11f45538a91107a288217fc0050972005414582e188724d2ca3680bd01060b3e3e08d80857b0a2c48b405b84e6016a159c2b30bc6175c5b842b385662d620f9c1f313dd097e047802d00fa0af4286813304bd0a368b389f284bf0af421c80052956097c16788630c02131c3ec87db23ae0b8417f828d2936199c76e86610cbe176c21989e685ff2b844f985bb285d0b8643184c70fb6477439e87d923ae526431d82e11dba279c4298b1685c327cc7b0809d0eba2c8a167cb73133e2d5a15ec133057a0b3c1708add16de27bc19b8ac285c30af416782ff0266097c1708863056a10e44bf887d15c2165477d8ac6856b10e415a42e1857a0b3c17f8005062e0b8421c84cb0fb609dc4c091dd23ca18ec39e8f61013a1d7456642e1872a12e414a86a30266097c13b8adf16ae500425185d7099a3f8c3ec8333158a48bc1b681551df647dc1708953055202542e089330796103218bc2bd059e0bfc00283171f422b5c19b8abc862f2b7c5628efb12a617042d8933f245a25e217fc13304be276c4f882e593ce13344ec87db1df64774a738952859f0af416781330872097c5aa84a313322dc41ed8b1e859f04cc12f8005059e01141728b57092a057a172c27103ee06cc2eb84cd0fb61f7c39e91dd100e0434307809d0aca419c10c4045808a2d5c7d08b4e808b1fc4266804516bd0b3e4f886d113cd0af60028497102604cc17282cf05790bbe23e897e857b001424b881302660af445c89db0b9a2b8215ec13308720af423e897f15c20f8446e8ac6859f001424b881302660b3c172cb7113de10e4146847d0f42434a167c863059e464c21c85950a1220945ac42cf90c610e415e847d04e225fc263857716c10af643189e713e627a423b8998856b2dbc4bf8b72856717545aa40e387d22d72047c0e30101016e0d1869b0516129c07f84c726961844869805b0fb2198432f85db0b461dfc3dd808f0e210a8623e8477152e007c54440e386fa038a12fc47b08fa27c2125c47d08ee27a2124c47b1091090670d801f1c71086656887cd167907ce4ed815f13e1070e23d847716bd01e65c0813a809711f414584a7269651b4263804b00f21f6c8ee87cd05650526a37929281c701f401680e326f103e62ca85091651038e0a480f901c602040a18dd5063a36f2071c1c304fe00147338b8105164e7c21c946d0106113413f8dc501c635620e1c27f000a070c73340f9829203e462388d11ba503e65c084a7087207cc6e0850501f107ce455828b094e476c8eb9293023a13546e280bd0dfa35620a4cb2d029213045c0870516624e7c1de8b35252a2c420a4c27f000a399c0a481c38b863bec421414982922cc40fb8ace8293001421c84cb0fbe201c5988b290bae183c2b28377164903e6a1e8dca818310ac23d881102bd02fe26484c681570e2c061842f08ee129c07f84c526961f643ed824b23b61f0c3d38483113d015ea558080805b00b40e1837d005a10e40e1834100ae01f457188f3192e02ac64980c3017e326423d8507074a4ddc3ed873d026628946478f6109ca01fc033c07b00cd02fe016807d15c6321c7df8c9b0292015a055c02d192e10e40e1805700fa2b8c25380ab1932141c3ed87df0e7a47743d28133144a02247b091e51922027431d8491124648d464582bd0aca03c418d40ab805a325c0e1805700fa2b8c24b8813193604cc512847d0fde323a02bcc89005b01f4055805708720854a55813304ee143407c847d03e6129c26387d90fb6476c8eb873d23ba00b414882070eea3b4467d402d995e32b447b880b235a511436a84e51ec247943bc8061018202fc2c0865f0cc200b4320888483e711f421c827715ee2be425284c706f22b9207cc9dd144e28e451d8291040e235c283405780fa02ac10a84c10432015c07c86fb0ace129c21c8133144e090423e84c7195a097c3ed40f9894e10e410a813301f20f8445c85c323f61fcc46e8f7b04ba09240f9847d098e1f647688ba48493289c23e8ca319561fbc65740f9894e10e409980f90c9e090414882070eba0274124847d098e1f643ed8ed10e7a4f9c60a424994763b444554241894e10e4513847d098e301465588f7195e1f6c138828f0fde1cf4086810f269651b404f80a1015903e6253843901f20a4410381f308fa131c3ec87db1da21cf460a88b519cd07ce2538a311476235c26b40f9894e10e4513847d098e30140228ca480af085410c8439026609dc26086a30492) (ReplayFast.packedGroup 6 0x8c071803f011e0d0414e811703a60ddc21c84d921aa42cc84980610086021403b873305d61cb427991bc807f100401f40e3834e09f462c403f800a13043828377089602c416a803f02b615ec0a78d5481730d0421c90d52346013c03bd0b322d6424c0308025010a1ccc396807709e606dc8de90192275024e04080930502005c08b84c1092e02e438182ad09ea1b1446a85ad01c604da05cc43901260a0400b829d1fba0d7c05c81150c9e464c41c8205001e332442a81c1288607d208ac093025204520c4c49727ba2e5c3268647026e0adc664813d8ab607ba02cc059031104562608447002e02e41af837709960b9c3ed873d022a12f424b86a1053a040c09e93dd172e026409b8f4d06a64fb209ec5bd06b6232c9f641159bd229dc45a8c5481270a0435080170982001426784970e0613d436285ad026e10e404940e386ee112c0714093800a130438181170126038e86a90b300c2435429a81d306ee0d6c13590931192468c02187351f2d024e14e80051f5a040c1aa83fc811f0e548b9405b921e414a00bc017011e00b403e8423012602041be805b010213040718115027a22e40a1413d822a038c02d808107ba130409e81438df6159a09ec207092209dc35091930c9e20e48f385950b5a1d748dd80a90f4604f436692cf002206c400087ea827b05f40bf802100660cf425f8632822b038c58f805b1702108c591897f08fa2782071c05b01c611eca4f8115040e09dc3ed8775017e477409e8b85040e09dc3ed877508f60b9209ecb8103e5045608a8b8513c20cdc5594115959a11eca4f87db23ba057c58f40e380b602fc14a808104ee0f74590820701c6500475b81150f464e1c0aa8ac4822b19cc33682ae81c702fc5b78adf03ee2e044f8853d0fb61f7c8ee880716ae175c307856506ee086205fc6ef0fa9016e040842300b652ac0e1949f0fb21f6c8eb87bf017e038c2508f31051a2d841f483ab04e602749808ae081c717745b940bf8a1a016e13b80bf01c6081c08a847b293e1f6c3ba813300b5045605f80810266092ca4f805b056a1f643ed91d70e7a1efc7988b61116a3dbc4538ae081c72c6420d87d923ae105c59140bf8102108c13b84a1017e11eca4f87db0f7e4774071813d040e1dd408a813313d20d444ec411595ae276c1d58499013a045209ec1331632531c4f040e382be09cc07140bf810209dc05f813d03862d7ca4f87db0f7e050c1a88ac48287070ca4f87db0e7a2d7c56f88b5026627c209ec2950d4609dc24b86ef049e512425d84590dc502fe0408b210846125c4c586ef2892165458f8acd0a122c5a047c08f002e00b403e80be81f309fc73340bf817e03e4230892117024e7a07cc081166603e42dd837281f31304567807904e612841f48b2a817f020414087f50b6e193c05f828b08c2189c23b874d1b9e20bc79840bf96562cd423b85dc811f005c016807d011e02fc07c892108c2527c59989e30fb609d439e91dd021a1ad4359809d0b2a18ec9e78ab481f3108c0408b8126024e7c04e8461293e2ccc59587db0f7e0eaa05fc08f00fa130409d81430101023e00b802d00fa023c9bc80bf17024e7c23040bf817e2e040e140bfa93e1f6c8ee8b31159e057c599408f80fa130409d807d002e00b40478017005a10e4049c28b28de189a047c281170210e40408e67013a023c23b8b2a811f12842638b31159e2cac3ed838b0f7e22b431d80f910b5005e28b802d00fa023c00b818f027a024c11b8e3d02662a6c21c847b094e09dc05f4237827a024c0998249129e08dc21c8e23134e012a11bc133151504f604981330102262c45c8439027a0a8411b86671c7d08de0998081131622e421c82a1029225fc7124069868201a20c7c07d005a023c00b80930102063c23e8237057a09dc12f82e1086e0ddc6f842e188fa253c711827103460a2c07f869b0f9a206440f88210efe1da438e8203103a3d04086425f88fa0a2ca36825f08fa253c23e84a7098e1f6c8ee815f1c4508de0c7847d046e0af64a78c66846f063c23e828b046e10e4a36825f8106388211bc1f7046e07dc13881a308fa0a2c25380ff0982097c26a897f0f0a20a446a82030ece1f541ff919284bf11f42538439098e4d2c3ed80bd1b221cf41488207046a15ac086855b26821eda11bc4c10dde1f5445d418f82662a6c50d883d1515024e0408b630266024c5b2818f15b227ac19b8abe831f024c5b286d116a1024e13b813313d611f421c897f01262d9c4c58ad8812704cc4f5847d12fe2d9c37786c716a216542844017802e0d04049405b93e627bca44897e802f00b4047825f000a04cc0c7850d2956180421c828b094e005c23d946d098e020c3ec87db23ba08dc52a8d83128a016c8f28667293618a42ed85df0865005e00b847d1522007c55540178516129ca3684c701061f646c080171c61063e0c7802c8183129c06080890ef230cc2ce8d868183295c509872701822942120c4a7152a131c3ed873d1b1230ec45a8a5e831f04cc15e818f08720902167c2430219090623d828b094e51b426380830fb21f6c170823784ee0a441038ed10eea2a4a0c7c4390266063c1678083046e0014a0081330516129c35083e123f622e42e187f311ba210c3268f7b0542333412e84c726961f6405e91d7289a0bcc6c194471afd063e21c82ff0106)) (q (ReplayFast.packedGroup 6 0x16540fd91bb04460884000821b035a008402f805c80b313040028023170204ec00b829304ee12440a78395010a04dc0498107013613c40b284f9020201641328179082a0cf428d409b826e0b12049c017098200140118b81027609dc1498085099e1244049865105a648d404ac09d01c61bb404a87db098e129c2518aba812b1cf423394b0812704dc062936702b502160a786fb2326193c2ca85ad000201140fd91bb044609bc05481ad004205e47ce4045a32620e417840238872005c011804508fe130404280950e0a04cc26587db0e7a213404980e3011222d45c54095808a005c0668022808b005c0118085000a130406e809501361c1409984cb0fb61cf48ee80d316ea00142b790e7013a011406081f2808b2a547b08241008904060ae819481a7130400b8005010a008c06e809501361c140998277053e053c080948b02f605e4260844706ee43fc019857301a6105416e81af03ce171c0c480df1bea29ec6f894c71bd9040600b8023012a07bc2f982c50339026e14f82810dde069409d81011d42026c15b8e55035a26241bb80d785ce017204ac017004613040428005012a1c14099818c812b111c24b86ef034a04ec01f8f6500ef489c08480dd06820ddc16f80df26aa01da01fc29f031e479c32382b703dd008e26086fb092e1c0c0998017010a0014011803f040e09dc8f38647011e19e40c286cd006a4752047c20704ee08e2011c005010a037433e84c10df606943818133002e0a4c13b814f06ee0b9c87f802300ba00cc04780d3033a0084216841502f64054130839f10e9008e26587db0e7a1f6400b82e709821c0c1498005088e15ec5d98ab301be049c380802301290216260814f002e0214267870504ee07044b687c1091e035c019816a8383005c04284c1099e1c1409b81330972053c00281c106ee112c08385730a4a1484873894123da498c47e404596de011456f410784ee0a7c0698b75033a05e408381c3041610b415b9478838704dc14f826d04de19ac0f381108383005c04284c1099e1c140998005031b0ddc54a84cb0fb6038c8ee818d01830304120418d9586011455640c5853e1b6433580c4826f17cc3388110810b130437d8703002e053c042838d040e069424b829304ee479c32381370cee09b4130940d006504de103829304ee20ec0c28183006609b2042c4c10df6069400b8377010a023e2b9932705a102162608703026607041bb818d09821bec0d280170e06034c16e849702660a4c13b814f000a257c0ce819f01be05e40bd8107011e51e430e842d004204dc0238223073a18e44a0840f0cba127c04287d923ae25d436a8d6c831b001400b948f176a135c3ec87db0e7a2acc0c68a0d116a2e32047d20f24a6023c13641c189821bd20d2c4ed09de0ed20adc2b70221032e32180ca824f09345de4123840e05ac001822080bb05e402e40fba50e1f6a06fd3ed05120f7c287832a81a343fc01040cb88f6204495340c584c207c2017d16b227643548de90b3037600ba05cc2c10349025e95988ea8127024c5f1408589ae131c23e8a7480ef414c86084e921450016002808080b3098c27c8260800b0df4002404fa6ce011a021c27108fa0432002c129000900fe34a8177001b49f40f74005802e025c006800507ba00fc1af8085254219f402183770101010e1ee84c1038100fe0408043000a0f7400b80970faa00fa021c017053a00141ee800d0982025c06280b910aa111c21c804325324a5c27380590be619fc317808121aa468c02792970be2401c420811703a60d04111828100ed03160bb854101a2032c0d6815b0041010e04b800507ba10e42608447200e005c14e80b91082020404b800507ba10e42608447002e03ec021400d8252048c1af809709ce005c94b85f1000a0f7406285f30d46210414e924d03d609540d680df23aa0034093808081bf070c2f280de83873944998867e838310e4224911923460f9c8e14123824602020d8d1bb02ca2222091c123012e00141ee8017007f00fc021c4c106ee11240214127807e130422380428247025c00283dd002e13043ea84470872020407dc7d505021a841ee829d092e1b1c36285ad010a191c09b91a306aa048c093911907ce470c07d813c8247040c0914097812e020208ac2b7072e0452062c263040e031204bc4c1025a1c0c04b835e83133c6c0c486050c0e46ca0c4d1b90c1246d204bc017098204b43828703012e070400283dd002e130409687050e06025c1a5829d01722154094828125323b940c440cd892e081c24091e6812f005c096800507ba1304381835f0e0a125c140829d019a193c8c988391172479c0078097031d0336260870306be1c14140829d025200fc0c480cd040e10420adc15b0329063e131820b056e07b20a7c6a30d421bea08ad251281e0ada071ca0b141228043f889f4819b21548ea80b984c62302002c12d0009024e5f88bef0fe22e0a047c21727b9014613b92668047027450189fb021a09c45bc400581020df40408093000a005c01f802300a1021614e805fa47607bc0f5920f241a1554130405189821c14021c29d022e074c1bb82e70872468c05c90d5216645ac84984ef09ee0bac2b991bd18be46da01fc29d0206069c13e80511caa017a011c093000a13044cb400589821c1400b829d000a3eb43ca90ff019a) (q (ReplayFast.packedGroup 6 0x344426083dd001e33f201ec0151a2e01dc26084a7011a346423d80811a1e1fc42668c190fb61cf48ee8cfd009628fc044887d23ca3d849048d110b2a18ec04e8253007a451c16982cd0d4e1122025c29f0d461264033804a811b045c00a8077098204ec00a8cfd053e0234689867503362ea2046c081003a04540b680151a1e33f487f80ab1a22029c1f18ba880ef00b403e8015002e2bf421c81491a1d019e14f828325fa03640d391fd280a07ac108942880970a0c3e581a712ae2232023c4bd02061a8c1ca8fe309860cec19e8549083e332499794bf0aaa021a00ac015010204cc02382790046262c02582991a0e019c9048a3c80cf1f6c2668d0080970a5402585f303f9011e4198081000a04cc14c8341025a040404694ad0fb647740af8a1100ce1aac13a8005002a0204a5687db0e7a477408687cd0d6a1acc04e8c211846165431d9147026e2e5c1698c17008e083c353406784ea00142508423293e533c3ec87db1596307c46391db0e7a024c03b889f00ce1392046c005010204cc096851709822c2c5248c27011a10e4253850701261aac9a687db013a34fc31d873d23ba1244a4886b50b2a260c0de914704b21fdc16683b906a61a3428d84488203001408040458aca011479d4101802a341c5d680bf83b20642025c1a704f24864a008636802b145c025827b0dde01f401680810266005c00a83e10d8e12e42ca80bf160e350c0a78c22817f108c05f842308c2052423e8a42817f2c2c58185091595012e00b813300fa00b402589df14960c74521404b82660a640bd8517042a06040bc810108723e8405f8b03124a012a05fc4b904ea1a8c25187f1099a253c483934d15961f6c5828ab10b2a18ec39e8491072a072ca0092c31ec20d1c0ac809d017e451a0bcc179160d0406585843905160404a36418189820f742118461298e14f45858b050fb61f7c248873d23ba1e947b091e50ef20ddc04e863b0b2a2c0c57f83d906c21594155417b85322c344a78d3682f30a2c2c28d3082d70f24222415b866603420a7c83d1a6104c62e881e0824f49ac06f404d84ea1a6c06180fd0716028c7bf84850e76476c3e183a7009a227a08cc3b124aa065a02ec73d1ec2027401e8861228d003e1af90ff001e0aec16a899700b904562e183be820f496c082c57b01bd026e159809b15e904060418d34815b126c23c403d892243fc8ee92090eaa0d1c0e2839909c200f4a31926e80eb01d468b407f89260f5440683d080f702b41b3807f00f61ed438a83e50c5a0e4a07dc61f1625038e22880d081af12a40c040d384ee06fa068c4b109f903064a480c0819b10e46f540cb894e1272064c02d1929031612e89628183098c1164019820a006205fc32910ad02a66138c29183e308c3f788131855026e1598966812b025485481bb2149025689c836922c9024e25380fb098d023e2d286ba81170a1ca1b85ad075d0216660894f1b8900fe253847d098e25fc01f407780fe03249bb403f8fb2476c8d687db0e7a11f41388043292201ac04591db01fe1a741478141007d01d668787ef1a350176767924080b3174c23a405184264f12026c11906ca0faa022c9830c1500fe3f791ad015a202a011c29f04fa0114a0087e4800b008c0028017053e00fc113804584fa069c0e688ff05e100fe00b8023098219a401f40058102008c13e8017034e4fcc2608017000a008c33480790046005c040940104fa069c0e3800302d607342ca804d0982011433484a70872358c0658d5a809b005c00280230cd2069c8fb8ab4808b19a416140238046020201fc005027500be29f91dd23ca18a48ee869b04ea1de48f282f90efe14542c082b880470df4011402588f609d416740238102005c01184c1000a00945c0805102750096011801721fe0014260802f007e04ec084827f1cce0ce40c1834109820ddc225843909b242cc86a914d00c201142bd91b725921d6c3968075004a424a022c18303de1a542a9891c807f0a5c402402f804600bc21c84c1088e001406e801721fe011409d827f1cce0ce424c837701ae016402e857b034a01dc01f402f802e43fc2608005008a04ec13f8e670672008c026829f260e133c25c85f10dca205400b8023068200142608377089610e402e817902ba066438b802e80bb10e455a84a70dda131c3ed91dd2645013621c801721fe13040028045027609fc73383390212008c1a0805d02f20ddc0f7844b09b2483c906813121664354849914d238601840128547009a017e397807480bb0014022802300b313041bb844b09b215ec8db8ab5176a11dc5dc86070d9e2f32022c017052609dc154802380462e04260814f000a005c09d804500b2017423f8207052609dc87f8209011e1b643368673205600cc010816504d901762608017004600145c0813b008a081c37d81fb02ee073c34a4059840e0a4c13b90ff010a25b43e081370be206c448a40458872008c5c08005002e130409d82770526016406e936f008a017402f811502ca04040bc80d080bf51e4235802105aa02c49c0405d898200140118b810276005c13b829300b2037402280bf00ba19441698377089202541eb405d898200140118b810276005c13b829300b2037402280bf022a017441388ea80bb2e0431d884d01c61bb426387db23ba47945dd4045a6de1bec8c9864f008a) (ReplayFast.packedGroup 6 0x20c05e816f02421d2c3b681e50342068c488818c81f307ec12f815f038603840f9829b041e030c05581fb041e065c3a3874923ba487c06b865d0d124f1493991e502fa0524967834501f2063435b81f081af035c1c181ec851f139c94b8343051b15b45ba42898bde519a143c0050e09094e06f819d020107061298f4881c7007c06c408d811a4a4c07140a59a2e04e40e04005800a0292140c00525f1014e002805284f7001473b4271800a4c0a131c0051ce5097e0028d5e84b300144724257800a303a12ac00515e5093e0028cf2849b0014721424b800a383a124c0051545090e0028df6848300146544239800a296a11bc0051a0908be0028d74845b00146b44227800a365210cc0051b09085e0028dc8842b00146724211800a2a62107c0051ba1082e0028b38841300144f64205800a2d1a0fec005163907ee0028b2e83eb00145b441f3800a376a0f8c0051b6507b60028da483c300146ec41dd800a24b20ecc0051849074e0028d26839f001469e41c5800a35020e1c0051a2907060028d48837f00146a541bb800a35320d6c005186d06960028c7c8337001456d4191800a31a20c7c00518b906360028c48830f00146384181800a2fca0bdc005175505e60028b9e82e70014560416d800a2eda0afc005178d05660028bfa829f001450e4149800a29b20a0c005154904de0028a78824f00145234119800a2ff208ac00517d9043e0028a06821b00145ee4109800a2fe2080c00517a903f60028e2881c7001471340d9800a2a32056c0051af902ae0028dbe815300145f340a7800a334a050c0051469024e0028ce8811b0014678408b800a3372044c005197502160028e0c81030014550407d800a364a03dc00516a501de0028d3280eb00145b5406f800a37ca034c0051bb9019e0028b6c80c30014708405f800a391a02ec00519e901660028c7e80af00146f3404b800a347a023c005198d011614784b3015e20a43a386d5023a19740c340438b6a4b6a01ec043007a2f2a021c005070a376a01ec0051bb604bc5998ddf1b8600f465f84af06f636da01ec0051b86376c0978b33026a29c46ef803d1b52010c6ea82e705c6109c0618045221e0dec06e8db71e520ac46264045800a137c6ed4043800a376c26f8043008a011c002803d1b5237346db82bf086221946ed4047800a0dec6ed4045800a376c0218125072a122c09a8a71025e2ccc25a837b070a138c6db8dc31bbe12bc1588cbf189a069ca00931b039600b48fe8531248607ac12b88b2808700f46d4843b000a01146e683951bb6122c25a803d06f60e1493580430b2a000498d4045807a0e8c3808da9086221cc021c0950396313201fc4b1023100f600283811bb500c614f90d8805f24742bd402d84a24e5a012c005024e379200bc005161100560028cbb06ae2cba007c59d0b363102006d13d05450016002808106fa00340968d17001a003c3ca8cfc801f005c007847d1a1e344c2e98412801f0034007812d1a35003600b8015005a00342528025161600bc586887d0b2a167490c8aca805f0094585800d002a005c23e8081022a2b2c138802f1606174c26687db0fbe1cf440380431efe02745829067008a2bfa017c01708fa2c1c211866300b22c0a012c00d005e005c252808904ea11f407e801503a6009412180a1013e00c4272402f801a129400b847d01fa020400a81d3005e353c08a8c2704e251c40218f7f021e028404f8031803a20da017c00d002e11f43f78d370102125c21c802d001a00bc00b847d079a00fc054402f802e11f43f78081002a045469b400d805a003400780151a120e345d7400d801e00541498d09175e05dc006819a805b2bf400b847d001e01d200bc517002e292451f812d002e10e44ef8017001e29342be8a42803b475c8ed869d051e202c8d694450daa050403d401782660014007806f003a04cc00280171a3211ec0078d1b094a01bc00a84c70fb6477401681330d5a33f2016cc1902be0df468b401782660014007806f002e007621b82e8802f0014099801d08ee344400a800f00de0df4099806909821c0c00b8cfc803b0014099800f00de04a457e837d00e9005e87f810903a6022c4009437003a14d40c2863b079e0f2c0538041231642cc11790d500c200c402f8172802b01f40168015002e00bc01e847b008d00f601e802f002a005c4ef8b0d08fa2bf402b83bd1615011e4cf8b02807b005400b813315f900be00a800f002e2c3a00ac02d094e03fc00b80810516011c23d803d003e005413a83cd0112012c69889231a3a10dc04990d3098e526ca36809f0fb21f6c0ee802e8097007c00b8d2e808f005c0408015007a007c0238d372956343a023c017003e11f414594d11a6900f600a847d0516005c2c2800f1a71005601e8015003e005c521403d802a005c0078a4c802b005400b801f0266343a00ac08106fa04cc0078de1015a37140718084801f145c0028077002a130468b803d15fa003c68c847b010243fc0948d0f147e128c3f884cd10fa022460c87db0b2a344439e91dd1ec2479404e863b228e107c02e400f802a00f457e84bd020601dc351808121fe04a408a849706be28fc60c94ad0fb61cf445a80431a2202740078d131fc6011c20f833b080648d491e8086801f00540948a3f0102045460c94ad0fb61cf4021809d116a)))) (q (q (ReplayFast.packedGroup 6 0x3ac82340a5a51e070c16d406588d20e74032802080af015c085406f85c6000a02bc0fd107a093a026c0cd0896173c05b8281014643aa025c1ad040208ba023c12d025e0052022c0df0005008e15f8003800601146d580231b46011c94a8122808f000c03781ed008a36ac0118da3087a04845928395009636a425b8183026e02bc6858747008e24fc6cf92931962048c05286752505011e001804b1b5201bc0f680451b56008c6d1843d0916060c09b8d0b0de2369c1ca8d9d028a4d74100832d187e02740fd4023800607b402380031b3e12a40228dab03da048c02b834107ba060c09b804b1b52122425b81170852030c0268da1004632c40cb929305161bc43a381651a1615a439e809d0bce226c1908109187d008e0018d9f008a36ac0f68057030604dc3a88da7056230fc0118d0a80df000c02581830229015e0018d9d00060dec0f6404b8006342c00181ed008a36ac1a7829b0245011e0978b24808b000c6aa800303da060c09b8121164a011c6d4804b1b46011408a404b800604847df8b24808f000c0908b25000607b40c18137070a0dec6cf8da71b3a12bc1588cb10a3e30fa001c1390246060c09b8121041600140378003008e012c13b82070eea1d1c9498056830704d409981ec82b30e5498d41459b3a166c6d440718b4a01c209ec1330029028e0518126826f04dc09c8a628247355409c822c822b298c6d08fa11b51044694980ac80cf01ec12a8edd00cd04262da81630ca24d42052c6d926ce0ada046c277270d00b60d38783005a07aa040c005044d018e031826e80fb01f40028015014a04b409981f5010202fc1038277049a1dd43a3808c8203067ca118194817f04e40014097812e0762001c00302f604b40018017017e000c95881ba816312340024097837e1674052403b8076025ca5a8bde812f16742cd8b7e807702145c485a517fd00960df81d9024e08040e940038cd209dc0998139000a000c04e802510761a5405880251076061409680030f4615ac09c8005012e159a012c003013a04e40028133040e09dc33482970076060c119810128f200940d2809f1d3a18ec8dd802100f24dbc0c34101807605dc001809d0272001409982770cd202c60f380b10c760422058c1770306081c110878f024500ee09c8567052e3d5401d86d9000a186c37d403b825a000c0588139000a159c815803b12d24b3a058c5530cee40ac9674003800602c42a9813c816309dc1038003044618bc7ea8139000a0a5c130940d0229000e13b8207000604e4002812d0ace19a441d856b0d2a060c0c2901d006600d43f581e7012f044437d803b82720014103902b04ee0a5c01d8003270e088c7ea8115006620eca2b826d07f21924311838308964bcc06f8100807704e40028207205604b40998277052e51e404e92cf122a02c48dd803b0c76025ca2b810982b23a7408740978466102c20185870662094a012c139000a081c815813304ee19a414b94790d9a15ac3b88185041e042408a810f013a080474e863b0442025c8dd8033043605149b7838306fa112c9798024822b081c14b800304463f5474980330c9209b2084c6cd030a081c3b8813902660a5c13b810f02123e842ce811500024dbc80a81b10041083e09c800502b1073e16b934f0885028e05181ce83f709f40e58245038d07ce2ea94471daa408c18f882882cb368c53184ad0186121204dc09b02ca2e642ea8bea82cb020c2e98ba482bf001403a816502bd07c65d08be90bc630020f2c29b054907867439362838714bc43d41979b4e36746588d9f007e2c920b7c2690f91059607e824b095e093a042c085027236d20afc005049905760c681f70111053e0a7906b20d9053e29b83110616454a0a4d2ed0292457418a915e82930c2c1869162824304bc0904129825a0052090c12d03d9042e00281a482070e14625409f829e04e450a406b8a52088200ec48909661f3475f832d103201ac04f80a3003903e62768ffe81c3038486f80f120a9038607580e72091035e26f805b80b603dc07a90448007099c001821e80f3190c0d2406980ee005c04180c8802b01e4034825f0386081c0af8005007a00543ca820f01f2035c0f081290292040c40c91d7095603843e94103a3ca1f3431d889d031903e612f807900d2001400a815f0f2a083c0e18207007a02f4073877101123cc441481290e7a3d840a440d7841e02ac33180d7243e20ac3e98edd01c31744a338088802b07ec03c80690386057c12f88bf002901e612f81c302be0a6c00280e10e0a078494a820f01f207ec061807924f619b433980ab020605dc11980890bae4472081d41f031a040c41e8088820750fc0ca815d04c101e60028705252a083c21481e1007a01e422382172006190c8e08103068a09fc0c693470b3a163c82891bc82073e840a440f986be097c0e1815f025205240708005007a1c147d08217021603e4273867304660aec0a481e1000a00f4a0f818d024216740f8832d21fe03c498f909e81f312f408186a302ca02c4114870f299616341dd40e18386097c0af80f9051e186c12f81c3040e03e425e812902be040c07081f305361a8c66487430ce60a34220812106fa07c2090c18d0402052207cc15f04be03e4144808881f307ec12f829b0386057c14580f9252a25b433a80ab0ba2184c9e292730962) (q (ReplayFast.packedGroup 6 0x4148cf40798c0a46fc8d88103232d00de8ad9161020645aa00dc5270a4a1484291856d0ade142c0e792f303860e1c00281290682006c0a0813b03a21c1409980a108960e8c03c94b9006d01e689a9061020e44a201bc141000a41e407880eb065a443415381bf0456088200dc1c30a42149c2b681cb000a149429180370036466483e9159225a1c140dc8133021602840788e9c803715b400285270a4a1a2403c81a5003606e40de90a6803701f400d9131225e181437d86d9225501e62b6807d0a4e148c27784ed0b3a190c0c381d9002a4f4c13b81ad009e1bea01bc1c30a42149c2b7856d070e072c1a08005039e4bcc29285230a1606c401b81a702d601e40e4905e80f306e403c80c6806f070c2b7856d070e0d042858097006e054c3ab879108960e8c0e340978a4a15bc2b681c3070e14847678527039601f40948005039e4bcc291801b0c0a025c112932b002a112c224836102664f4c15384f908e2068c0a4822b01ce25dc87c40c7a43a031a0e1c4df03850746290852323562264083909a838715bc0e792f30a4a138c09781c2839f15b42b784ed1239072608391328363000c20c81a702060ea4a5c905c834f06c40d341c7806e0b2a097c12f0226000c8c141b1836241f40819086838721a443281b5820e468a0d8c113000646020d3d1892342041c84841a389ba001437d416b82d645720d0c4b5080a136c45b419789ba00c634c80311d0d06168c9864f239d04560c28197021204548464197a10a04048cf4185a12a46cc08991a48283427c8d781072329018e0318472827704ec842908d020641e209dc13b230e044c8be413b8006041c8cf408f83064632007c03d001e312c2ce808f010904c630b857a824f1b343f3883a821f117c22e845b08ae0eec1e2875c809f081c27c804e81c703f400f805e81b3093c10082568187011c09d40a1802a027e11c8005013e02fc050409f821e049c098809f04f24e2c07181550df6030c0d09347274e1d02061c131013e09e49c5812d041209240718207113a1bec31d828b00fa03640a0865d0cea0844061931108521d1c3a4865b23ba1c6422786970c121aba0a0c6a3040e0c94148883b0f4605fc4b6940125810366096820901c601f43b780d8826304b4104828b0492038c03e869b04e20a4413981f70346049c13b8207030a476c3b58ed10efe189c0a082110cea04c44b641858b3a1d9440c881d1dd21ac2071c12d041202fc05080e30282143409341838242040c8d240e7825207f40738239000a089c11b832d0b3a06b42ca8f610e76476c9d5816f82220902048c0911385039627180e502de044c08a91b682df42248d484df0202468a0b5d06d020e45520b3c6f30dc504be83f8103211103de84c812120fd0396849909902124222052c06f014900ae006846c8037416c00d80f72245006e0b3912501ca416c194911f06464484024802b0a76205c391872124524a94893875f025e137400d40e582ce449482d81152242060c0b3912520b6048c88f811522420d8c79b816f06a60d641f980e521c6137c0b5416f82ce449482d8123223e4f6c0b74183a9d243da0b3d05b02ce44841978107223e4c4c07890e281a7034c0b6416f81ca438a0b3c1670c46449a0b3c3270af64bcc0ca41659992059c289927b04f605940b781db03aa44020b7d0bd03ae430a0b2d0fd220a077c85f414f8ace04e47b9815502d9052673d9346828f01641008060828b1e2412c805903e6066a027c213009d04fe245813e826f0c04164412f86020bb2001c3110005048e189800282430c3c00141178876000a08ac30d0005044e185800282130c240014107860e000a082c3050005040e181800282030c5400140ef8aca000a06fc1030319035e13b821e81ab07dc0f140c184ca0302066c52501a902ce009823e815f000c0a79281029102961ba845306e1026e13a869b028e1f3204cc00300b64f2c4644087800a01d40b98133066e082203fc20900fa066c03a87cd002e09dc40f8769017e081c12a881d029a0f1c0464065834e09e4149826e80331644239400d800a0e04001837b026a0a1400c80ef00fe138c09787d50132003401a80a511910036002813507020064077807f09c61f541bd8099050a02c4362922b0b5e021c32285bf280204bc26980cd00061bdc3508065101a0f0406f816f242615442a581ef04761b840064099a4b6413c00980070166019203fc00509a602c400282850a06001427180b1000a0e04142837b039e03bc00c8003026a1bdc350922b0b2a16bc2df812f000201fc03280b7043a47b4080810680ff026419f801124e1019605780d68033001426f8005096a0e041bd86f701620a143508019072a01fc0b781090eee0f4c032895f03d2071a032c003081a484c06f401981620a1400284e3245616fc2d794010d8a0e041bd81cf096a000c09a86f70d42006400891ed067e11cc318855d0fda0d7417a8104803300141bd80b1096a1a8414284e3245616bc00c85bf28021b140978381039e033400186f7013611cc2ae806502c204040e3857b01be4bcc43681d11761026e0da81c7244204544af926326ca1ebc92c826b022607c404d90d6822b000c997871701bd0426002837b01620a1435085bf0a6248ac0e484d102dd03be26f800480b702bc02d40cd82720012057c0e701de) (ReplayFast.packedGroup 6 0x9400c807d025209540148005049e167401a80a10402029c017837701de00e408b87cd103e201c00e805d01920084045805f0c1617444b684490126018c0844039804a00bc0148035014204a412a8179000a093c00c8fa1042a007402e807d0b3a032413b802122da03e4120803f009d009600c807d005200d4050802f004204a401c8789029a00940cf8172804b0064050807d0b3a0cb404e87cd10321dac06a812904e2009403b4035826600be014801900fa001401e815d01120a1c2ce917502561e64055401d84e6006403e859d01fe0072014c25703220634094819b000a0694949874702661cf48ee80a123ca3d840ec863b013a1d740d64025803201f4145809b0f12080c0a680d6804300840128236804300540128061026600840508337010100860148021013a006403e80250266028401a802f065900d601280808043008403081930252009413b80910036154400c800501ae089402d92e9087e4f32014c02100c2064c094802504ee02442a880190052089402d832f279900a609980a1004a001404e80290c7600d2014c02100c2064c094802504ee024404e813301420884094802504f60084060804900521a2434991168093009400280359d3a089a014c44707460064010855100ae0c9c3e78129004a09ec01a80290d12415a01ac0210252009413d806103261a2487d40298a3a00a40a98757047a1e4440b813700924422012c005004a00540308133014200840c9808d013a081c13b82210c763a740bb8035000a01840108025002a00640c9820704ee08842a893cd06ee2382012c01500c200840bb8193025204cc05080c900ce009400b87550e8e4a4c03b402582660064010855100ae00141bb802480c3018400a40578af6006c2b940218042005201cc005006b04a402b8074804304cc0108293052a0a44040816d032a053401a941f046d00d6050801900fa04a40a28240804300840998061006a3d5405e8005032a04a400c815500fe01bc4b880bf014201f40658039013a015c242832d0516167412b4057803201f40028056807f16542c58001268d00e60108061006a20ec00c801b2426081c13b82230c760ddc01080351076197400c813300c20654103827702aa02fc050855f02520014131815f065a1dd440780f50d2d00d6010813300c2065405f803504f2055c15480390cae032400c8129002e01f403b84af0bae020c01f80eb06ee074a01fd0bb01e2410a01cc03504f20aa401080bf01920064094801700c201bc957801b00fa08d411d892f02964d6c1238077095e074a01ac021017e0324030819500de04a4a29803900e20aa401a892f10a2016a01ac0190252005c03e80bd006a25b403b80eb007e20f41bb818e80e30a9c1e19295006901be05f801900fa04a400286fb0ace005c06480770bf617fa010c061032a0064094800500421bec154827904ee514c01c92e101710086010823680cf00140df402180420202032c24b056203f2010c061032a055400c807d004200be2ce81ac80430064030819502aa001401085cb01f20ddc0174021803204cc050832d013a3e84030819502aa04a407080dd0972008410c90670095018600c80d302f5017e00c807d035a07dc1204059825205bc0fe4043825207f201cc195033a00e4a29402d805a010c4328123236d010e0808003231d00b607b9092804f15ec00d92128043232c00fc01b0af500661c28015003e0e14002837d003204cc04f802d017e04a402180210d96009c10080fd0722093a021c48700ea066c038807a805b121c04080ad00e206b2010c01f070a027c002837d00320e0c06c80430a1a051c02f401f870a0df400f8021045d007e1c2837d0486029c00f8061070a0df428681d2803f04a400f8204804f01640c7819103360e4412b4021817e0e1400a4019870a005400c837d07060e1411b80bf0086032200cc279070a0e0c01692f300420df409681332802028403282070ace0a4406386210c4601140138ccd039a1124225810f035224541ca801907f64f12032c6690a660204a08818b02ce009c03394012432096c032406784820c6441487470222019a021c12903a601dc0348017066a0a2c258811f01a21d2c2f1871b03760dbc00a807300de0712016c38500420df408680a9066a00b40bc838301761864311804312de07e40b240bb86fa0e14010810d01520cd401681790176010c379801481770df41c28021021a02a419a802d02f2010c1be8385004204340548335005a05e41c180bb02e612c40688083252617443a5862502ca1c6c2da85ab0a920dbc037818081770e1409440438232178c068812902e500861c1837d004218540e5926b0086186c1c280c30506073405d820d018902ee010861501860a0c0e681ab11ea010c30c911b01760672061c0cf070a030a067c0210c2a3bec30d8385025d03169b48449020900861c28015024e008406280fb029d03163108efa80430e141be812f0c46188413c8383033e010c0e6819d046e49ac0ab81a902fe05f402280210892033c062412f82ea08da093c38507064bcc093941f03de0dfc064412787064bcc311819c821301bc8ce4107825e462c0da9092820b186402240eb8262006c99340c7a4d64322031c2fd024d00660318018812f2dfc0118b82811f025c0c1808f021245f204bd1872366))) (q (ReplayFast.packedGroup 5 0x152c02b404d809e013410e80b280cb010c00e8014805b010c00e802c80c70074031804300ca4bcc00a406580ca00f41bf406583de00640148cbc80c700a400c804300c6154400e81ef022e431465e40638032010c02b4061803a00be01e8106800700bc8ab9163000641ba02fc02b00ad012e025805e804f012c02b80270a9d013e1ca804e80bf01240ac405d822a06243048605234e044c84b405b811e18248d491b70206463a011cdcb00460212002c1a1000901660cb8004806300c400240538d820012028c13f0009013e9b88004809b0494002404b896a0012024c48b0009011625b800480870e04002403f86f6001201ec4e3000900e626d8004806b134c002402f805e4554091906c805b0014271802c805f04040909068805700ac163402982720012012c13500090086329802101d24162010c0f301da438200ec4df0009005e1988044802b0394002c015026602840128129002e009400281bf002a00a40108025003a4a6c0dd4029804a03240148129000a01d401080e2805300a40128129002d00a600a813301420084012801d0366006403e81dd03e606ea010c035004a006403e8129027a028400a80bf0192008400b802f038a4c443a3874b23ba1c6c44b802906ee01dc03485d7014900be0128066804304f401a8015017e25b40108005004a03240508129037e005c03b802f0e8a1de2010c0250042006403e8005009a02dc2e78281014643bc872860921e20ddc0f04035804a08da017c025003204a400b801d00fa16542cd802924321244a0080c900ee036c2eb815a8053074c012c015004a00640028143026600a40504025806a05b409980a1007a02f401a82950252006400e8087005e009413e8567040e00fca0080391d6e058c0f2849f02be1dd43a3811d051605e201fc6dd0db20eb201ec01d280200d414a803902c200f40b4820702d900f600e803902c600d414a827d039a06ac028816c807300bc00e827d003200140e581c100d6255201ac01d00422c4a017c01d00422c4c00a801d2802009413e8021003200140b68567040e0a4437d8eb700da25b41bb805302a2018c224919d236a43441b580a88053009400e808106321d1c02c4025803a19a400a401d803a005405f8005044e007400a80bf015a005400e80bf027a028400c80250ef220648ed881f100e0cb404e802f005201f40738021000a12c408d823706ee03bc30585d106d64e440f781af05f64bcc82891a4805f007400a80bf008500a6014813d0142006403e800500ca042a014c13d003a005405f804b01410096002801d004a00f405f8226804b006403e859d003a063405f81ac803b) (q (ReplayFast.packedGroup 4 0x4c003801d004a02d4010400f8016471a006c043007e001416b802c801347343039174800b000c00c8005241a00f4004800b0086003c00691c6801f000c00c8005241a00f4004800b0086003c303800d22e9003e0018019000a483401e80090016010c8e6800d90e600b2005c00b0c0618248bb400ba39218148b84009807a1484291896f00a6002c01480088017148401e8043003625bc2938525007e44fc8ca90b722ea06dc04b4009807e0064007400589de13b400c8045001200f401886e704a200140588054800b0064004803d0062146402286e704ba094447f80050086007c001803f0b960074005400589de13b401f804327ca4964a6c80048017002c02d803680174a0402e80ae801300f401c804300323a1c005803f00224a24018829f0d460024979936903d609a4204400b80864d94004c01d00120064021804f002d002602286a3007e010c16c8009000e4a240199365001600e4239400b808600fc16c800b09e200641d0800d07ea0162006c043007e4a0400a400380c600fc00c800300463d4c295800d26c5008e0218029022e00fc001926b003a072c04a80de800700640148dc1007e021419a80630ba2011c59880d1004a0074021804f022e005c00192f326d24d940ff804117921dcc0cc85fd009a008c0b89144809f) (ReplayFast.packedGroup 3 0x860064002801d0002000ca548395004d000e0218001007e0074017803d019a532a000c065004a00d400e8005009200fc00c804325e6000c9b4823126ca0e54008800700a24a24059847326ba06140009401033200ea001c035007a00740028049000600fc00c804300160024000802b24b20bdc008804b072a162435084728013003c0058008800b00940218013000a00fc16b800d23da4d94030400d80860034002803f05ae007401e809880270034021803f0032017c01e8043007e001416b80030026007401b8079235e465408191bc8027003402192652796)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37733 : (runProg 6 (evenMask 217) (s37733,get4 s37733 0) p37733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37733 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,Z6648,(R u1 Z5 1)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R Z5080 u20 20) u103 103),(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨Z2224,(R Z5414 u20 20),Z2224,Z2224⟩,⟨Z2840,Z5797,Z2840,Z2840⟩⟩,⟨⟨Z319,(R Z4223 u103 103),(R Z6849 u68 68),Z319⟩,⟨(R u93 Z1533 93),Z5159,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),Z5504,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3050 u124 124),(R Z6008 u68 68),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4381,Z7328,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1818,(R Z5238 u26 26),Z1818,Z1818⟩,⟨(R u113 Z2516 113),(R (R (R Z5590 u26 26) u27 27) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3314,Z6212,Z3314,Z3314⟩⟩,⟨⟨Z972,Z4556,Z7738,Z972⟩,⟨(R u104 (R u72 Z2074 72) 104),(R (R Z5319 u20 20) u103 103),(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨(R u49 Z2682 49),(R (R Z5685 u27 27) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3591,(R Z6456 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,Z6680,(R u65 Z34 65)⟩,⟨(R Z1355 u92 92),Z5100,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u60 Z2248 60),(R Z5436 u26 26),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u104 Z2880 104),(R Z5824 u103 103),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4262 u20 20) u26 26),(R (R Z6880 u64 64) u68 68),(R u12 Z470 12)⟩,⟨(R u93 Z1595 93),Z5183,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2383 45),(R Z5523 u27 27),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6046 u70 70),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z750,(R Z4432 u26 26),(R Z7503 u88 88),Z750⟩,⟨Z1847,(R Z5256 u27 27),Z1847,Z1847⟩,⟨(R u113 Z2549 113),(R (R Z5617 u26 26) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3351,Z6270,Z3351,Z3351⟩⟩,⟨⟨Z1042,Z4616,Z7779,Z1042⟩,⟨Z2133,(R Z5336 u20 20),Z2133,Z2133⟩,⟨Z2751,(R Z5710 u32 32),Z2751,Z2751⟩,⟨Z3652,Z6534,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z88,Z4136,(R Z6712 u64 64),Z88⟩,⟨(R u29 Z1468 29),(R Z5118 u26 26),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2279,(R Z5455 u32 32),Z2279,Z2279⟩,⟨(R u60 Z2957 60),Z5862,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u12 Z517 12),(R Z4309 u20 20),(R Z7061 u71 71),(R u12 Z517 12)⟩,⟨Z1729,(R Z5203 u20 20),Z1729,Z1729⟩,⟨Z2435,(R Z5541 u32 32),Z2435,Z2435⟩,⟨Z3205,(R Z6088 u70 70),Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4476 u27 27),(R Z7571 u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1924,(R Z5277 u103 103),Z1924,Z1924⟩,⟨(R u49 Z2587 49),(R Z5638 u26 26),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3456,Z6374,Z3456,Z3456⟩⟩,⟨⟨Z1119,Z4688,(R Z7831 u64 64),Z1119⟩,⟨Z2172,(R (R (R Z5365 u20 20) u32 32) u103 103),Z2172,Z2172⟩,⟨Z2779,(R (R Z5728 u32 32) u103 103),Z2779,Z2779⟩,⟨Z3715,Z6563,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4175,(R Z6801 u68 68),(R u1 Z195 1)⟩,⟨(R u93 Z1492 93),(R Z5137 u27 27),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z5479,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3004 60),(R Z5964 u68 68),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4344,(R Z7187 u64 64),(R Z563 u76 76)⟩,⟨Z1765,Z5221,Z1765,Z1765⟩,⟨(R u80 Z2480 80),(R Z5565 u103 103),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3258,(R Z6148 u71 71),Z3258,Z3258⟩⟩,⟨⟨Z926,(R (R Z4521 u32 32) u103 103),(R (R Z7659 u64 64) u88 88),Z926⟩,⟨(R Z1975 u70 70),Z5297,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u60 Z2633 60),(R (R Z5659 u27 27) u32 32),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3506,Z6414,Z3506,Z3506⟩⟩,⟨⟨Z1170,(R Z5061 u27 27),Z1170,Z1170⟩,⟨Z2198,(R Z5389 u20 20),Z2198,Z2198⟩,⟨Z2806,(R Z5749 u32 32),Z2806,Z2806⟩,⟨Z3762,Z6592,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,Z6654,(R u65 Z20 65)⟩,⟨(R u93 Z1286 93),(R Z5084 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2232,Z5422,Z2232,Z2232⟩,⟨Z2853,Z5805,Z2853,Z2853⟩⟩,⟨⟨Z326,Z4232,(R (R Z6855 u64 64) u68 68),Z326⟩,⟨Z1553,(R Z5165 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2339 45),(R (R Z5510 u26 26) u32 32),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u60 (R u28 Z3056 28) 60),(R Z6016 u68 68),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨Z671,(R Z4392 u103 103),Z7353,Z671⟩,⟨Z1826,(R Z5242 u26 26),Z1826,Z1826⟩,⟨(R u113 Z2521 113),(R (R Z5597 u26 26) u27 27),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3318,Z6220,Z3318,Z3318⟩⟩,⟨⟨Z982,Z4571,Z7751,Z982⟩,⟨Z2083,(R Z5323 u20 20),Z2083,Z2083⟩,⟨(R u113 Z2713 113),(R Z5691 u27 27),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3620,(R Z6468 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R Z6688 u64 64),(R u1 Z38 1)⟩,⟨(R Z1359 u92 92),(R Z5104 u32 32),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z5441 u26 26),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u49 Z2895 49),(R Z5830 u103 103),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z495,(R (R Z4272 u20 20) u32 32),(R (R Z6975 u70 70) u88 88),Z495⟩,⟨(R (R Z1654 u88 88) u92 92),Z5189,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u45 Z2393 45),(R Z5527 u27 27),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3158,(R (R Z6054 u70 70) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4444 u26 26),Z7526,(R u80 (R u72 Z805 72) 80)⟩,⟨(R u104 Z1855 104),(R (R Z5260 u32 32) u103 103),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2553 113),(R Z5621 u26 26),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3359,Z6278,Z3359,Z3359⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4628 u103 103),(R Z7786 u64 64),(R u93 Z1076 93)⟩,⟨Z2150,(R (R (R Z5341 u20 20) u26 26) u32 32),Z2150,Z2150⟩,⟨Z2762,(R Z5715 u32 32),Z2762,Z2762⟩,⟨Z3672,Z6543,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4147 u32 32),(R Z6759 u68 68),(R u1 Z92 1)⟩,⟨(R u29 Z1475 29),(R Z5123 u26 26),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5459 u32 32),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2982,(R Z5875 u68 68),Z2982,Z2982⟩⟩,⟨⟨Z530,(R Z4319 u26 26),(R (R Z7111 u71 71) u88 88),Z530⟩,⟨Z1736,Z5208,Z1736,Z1736⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5547,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3209,(R Z6096 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4492 u27 27),Z7614,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,Z5281,Z1943,Z1943⟩,⟨(R u49 Z2591 49),(R Z5643 u26 26),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3463,Z6382,Z3463,Z3463⟩⟩,⟨⟨(R Z1143 u88 88),Z4696,(R Z7839 u64 64),(R Z1143 u88 88)⟩,⟨Z2177,(R (R Z5369 u20 20) u32 32),Z2177,Z2177⟩,⟨Z2783,(R Z5733 u32 32),Z2783,Z2783⟩,⟨Z3721,(R Z6568 u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z256,Z4187,(R (R Z6819 u68 68) u88 88),Z256⟩,⟨(R u93 Z1496 93),(R Z5141 u32 32),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R Z5483 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3025 u27 27),(R Z5976 u68 68),(R Z3025 u27 27),(R Z3025 u27 27)⟩⟩,⟨⟨(R u12 Z569 12),Z4351,Z7274,(R u12 Z569 12)⟩,⟨Z1787,Z5225,Z1787,Z1787⟩,⟨(R u49 Z2498 49),Z5572,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3263,(R Z6158 u71 71),Z3263,Z3263⟩⟩,⟨⟨Z932,(R Z4528 u32 32),(R Z7671 u88 88),Z932⟩,⟨Z1995,Z5303,Z1995,Z1995⟩,⟨Z2661,(R Z5667 u27 27),Z2661,Z2661⟩,⟨Z3531,Z6426,Z3531,Z3531⟩⟩,⟨⟨Z1192,Z5066,Z1192,Z1192⟩,⟨Z2210,(R (R Z5393 u20 20) u103 103),Z2210,Z2210⟩,⟨Z2817,Z5768,Z2817,Z2817⟩,⟨Z3769,(R Z6599 u64 64),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,Z6662,(R u65 Z24 65)⟩,⟨(R u93 Z1299 93),(R Z5089 u26 26),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2238,Z5427,Z2238,Z2238⟩,⟨Z2867,Z5810,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z434 65),Z4247,(R Z6866 u68 68),(R u65 Z434 65)⟩,⟨(R u93 Z1580 93),(R Z5170 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),(R Z5514 u26 26),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R Z6024 u68 68),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨Z696,Z4408,Z7365,Z696⟩,⟨Z1833,(R (R Z5247 u27 27) u32 32),Z1833,Z1833⟩,⟨(R u49 Z2525 49),(R (R Z5601 u26 26) u32 32),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3323,Z6244,Z3323,Z3323⟩⟩,⟨⟨Z988,(R Z4589 u103 103),Z7760,Z988⟩,⟨(R u45 Z2096 45),(R (R Z5328 u20 20) u27 27),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2726 113),(R Z5697 u27 27),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3639,(R Z6476 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,Z6696,(R u1 Z42 1)⟩,⟨Z1404,Z5108,Z1404,Z1404⟩,⟨(R u12 Z2257 12),(R (R Z5446 u27 27) u103 103),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u113 Z2927 113),(R Z5837 u103 103),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z505,(R Z4278 u20 20),(R Z7017 u70 70),Z505⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5195 u20 20) u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2397 45),(R Z5532 u32 32),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3180 u64 64),(R Z6068 u70 70),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4451 u26 26),(R Z7530 u64 64),(R u80 Z813 80)⟩,⟨(R Z1868 u68 68),(R Z5264 u32 32),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2557 113),(R (R Z5626 u26 26) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3382,(R Z6290 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z1091,(R Z4644 u103 103),(R Z7793 u64 64),Z1091⟩,⟨Z2157,(R (R (R Z5352 u20 20) u27 27) u32 32),Z2157,Z2157⟩,⟨Z2770,(R Z5719 u32 32),Z2770,Z2770⟩,⟨Z3684,Z6548,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4156,(R Z6770 u68 68),(R u1 Z102 1)⟩,⟨(R u93 Z1484 93),(R Z5128 u27 27),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z5464,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2992,Z5935,Z2992,Z2992⟩⟩,⟨⟨Z555,(R Z4328 u32 32),(R Z7152 u71 71),Z555⟩,⟨Z1754,Z5212,Z1754,Z1754⟩,⟨(R u104 Z2469 104),Z5553,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R Z3232 u64 64),(R Z6118 u71 71),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4506 u27 27),(R Z7629 u64 64),(R Z906 u20 20)⟩,⟨(R Z1950 u40 40),(R Z5286 u103 103),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2605 113),(R Z5649 u26 26),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3488,Z6390,Z3488,Z3488⟩⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z4708,(R Z7847 u64 64),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2183,(R Z5375 u20 20),Z2183,Z2183⟩,⟨Z2787,(R Z5738 u32 32),Z2787,Z2787⟩,⟨Z3737,Z6578,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z267,Z4200,(R (R (R Z6828 u64 64) u68 68) u88 88),Z267⟩,⟨(R u29 Z1508 29),(R Z5146 u32 32),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z5489,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3042,(R (R Z5984 u68 68) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4368,Z7284,(R u28 (R u12 Z579 12) 28)⟩,⟨Z1799,Z5229,Z1799,Z1799⟩,⟨(R u113 Z2508 113),Z5577,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3298,(R Z6186 u88 88),Z3298,Z3298⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R Z4535 u32 32),(R (R Z7677 u64 64) u88 88),(R (R Z957 u20 20) u27 27)⟩,⟨(R Z2000 u40 40),Z5309,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2673,(R Z5673 u27 27),Z2673,Z2673⟩,⟨Z3543,Z6436,Z3543,Z3543⟩⟩,⟨⟨(R (R Z1198 u71 71) u88 88),Z5071,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z2215,(R Z5401 u20 20),Z2215,Z2215⟩,⟨Z2828,Z5775,Z2828,Z2828⟩,⟨Z3793,Z6634,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R Z6670 u64 64),(R u65 Z28 65)⟩,⟨Z1343,(R Z5094 u103 103),Z1343,Z1343⟩,⟨Z2242,(R (R Z5432 u26 26) u32 32),Z2242,Z2242⟩,⟨(R u104 Z2872 104),(R Z5818 u103 103),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4254 u20 20),(R (R Z6873 u64 64) u68 68),(R u65 Z447 65)⟩,⟨(R u93 Z1591 93),Z5178,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2364 109),(R Z5519 u26 26),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3105,(R (R Z6032 u70 70) u71 71),Z3105,Z3105⟩⟩,⟨⟨Z741,(R (R Z4422 u26 26) u27 27),(R Z7382 u64 64),Z741⟩,⟨(R Z1840 u40 40),(R Z5251 u27 27),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2529 49),(R (R Z5606 u26 26) u32 32),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3333,Z6256,Z3333,Z3333⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4602,(R Z7767 u64 64),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z5332 u20 20) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2743,(R Z5703 u27 27),Z2743,Z2743⟩,⟨Z3645,(R Z6486 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4124,(R Z6706 u64 64),(R u65 Z69 65)⟩,⟨(R Z1409 u92 92),Z5113,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z5450 u27 27),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z2942,Z5849,Z2942,Z2942⟩⟩,⟨⟨(R Z509 u76 76),(R Z4296 u20 20),(R (R Z7033 u64 64) u70 70),(R Z509 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5199 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2420 109),(R Z5536 u32 32),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3195,(R Z6080 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4468 u26 26),Z7547,(R u80 (R u72 Z823 72) 80)⟩,⟨Z1894,Z5272,Z1894,Z1894⟩,⟨(R u49 Z2577 49),(R (R Z5631 u26 26) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3434,(R Z6356 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z1108,Z4660,Z7823,Z1108⟩,⟨Z2164,(R (R Z5359 u20 20) u27 27),Z2164,Z2164⟩,⟨Z2775,(R Z5724 u32 32),Z2775,Z2775⟩,⟨Z3703,Z6556,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4167,(R (R Z6778 u64 64) u68 68),(R u65 Z129 65)⟩,⟨(R u93 Z1488 93),(R Z5132 u27 27),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z5474,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2996 u124 124),(R (R Z5956 u68 68) u70 70),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4336,(R Z7165 u71 71),(R Z559 u76 76)⟩,⟨Z1760,Z5216,Z1760,Z1760⟩,⟨(R u80 Z2474 80),Z5558,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3242,(R Z6130 u71 71),Z3242,Z3242⟩⟩,⟨⟨Z922,(R Z4516 u32 32),(R Z7649 u88 88),Z922⟩,⟨(R u104 Z1961 104),(R Z5291 u103 103),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u113 Z2615 113),(R (R (R Z5655 u27 27) u32 32) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3498,(R Z6402 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z1156,(R Z5057 u20 20),Z1156,Z1156⟩,⟨Z2187,(R Z5380 u20 20),Z2187,Z2187⟩,⟨Z2801,(R Z5743 u32 32),Z2801,Z2801⟩,⟨Z3758,Z6586,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z314,(R Z4211 u32 32),(R Z6843 u68 68),Z314⟩,⟨(R u93 Z1528 93),Z5152,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z5498,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3046 u124 124),(R Z5996 u68 68),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4376 u27 27),Z7316,(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1813 u103 103),Z5234,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2512 113),Z5583,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3305,Z6200,Z3305,Z3305⟩⟩,⟨⟨Z968,(R Z4547 u32 32),Z7734,Z968⟩,⟨(R u104 Z2070 104),(R (R Z5315 u20 20) u27 27),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R Z2678 u124 124),(R Z5678 u27 27),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3550,Z6444,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R Z5075 u20 20) u26 26),(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨Z2220,(R Z5408 u20 20),Z2220,Z2220⟩,⟨(R Z2836 u103 103),(R Z5792 u103 103),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3803,Z6640,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R Z6650 u64 64),(R u1 Z8 1)⟩,⟨Z1254,(R Z5081 u20 20),Z1254,Z1254⟩,⟨Z2225,(R Z5418 u26 26),Z2225,Z2225⟩,⟨Z2841,Z5800,Z2841,Z2841⟩⟩,⟨⟨Z320,(R Z4224 u103 103),(R Z6850 u68 68),Z320⟩,⟨(R u93 Z1534 93),Z5161,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),Z5505,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3051,(R Z6010 u68 68),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4382,(R Z7336 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1820,(R (R Z5239 u26 26) u103 103),Z1820,Z1820⟩,⟨(R u113 Z2517 113),(R (R Z5592 u26 26) u27 27),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3315 u124 124),Z6214,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z979,(R Z4560 u103 103),(R Z7740 u64 64),Z979⟩,⟨(R u104 (R u72 Z2075 72) 104),(R Z5320 u20 20),(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,⟨(R u49 Z2687 49),(R (R Z5686 u27 27) u103 103),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3595,(R Z6458 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3879,Z6682,Z35⟩,⟨(R Z1356 u92 92),Z5101,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u12 Z2249 12),(R Z5437 u26 26),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u104 Z2883 104),(R Z5826 u103 103),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4265 u20 20) u27 27),(R Z6925 u70 70),(R u12 Z472 12)⟩,⟨Z1604,Z5185,Z1604,Z1604⟩,⟨(R u45 Z2384 45),(R (R Z5524 u27 27) u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6048 u70 70),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4436 u26 26),(R Z7505 u88 88),(R u80 Z757 80)⟩,⟨(R u104 Z1849 104),(R Z5257 u27 27),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2550 113),(R Z5618 u26 26),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3352,Z6272,Z3352,Z3352⟩⟩,⟨⟨(R u29 Z1044 29),Z4620,(R Z7781 u64 64),(R u29 Z1044 29)⟩,⟨Z2136,(R Z5338 u20 20),Z2136,Z2136⟩,⟨Z2752,(R Z5711 u32 32),Z2752,Z2752⟩,⟨Z3654,Z6535,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4140 u26 26),(R (R Z6744 u68 68) u71 71),(R u1 Z89 1)⟩,⟨(R u29 Z1471 29),(R (R Z5119 u26 26) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2289 u124 124),(R (R Z5456 u32 32) u103 103),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u60 Z2958 60),Z5864,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u12 Z519 12),Z4314,(R Z7064 u71 71),(R u12 Z519 12)⟩,⟨Z1730,(R Z5204 u20 20),Z1730,Z1730⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5543 u103 103),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3206,(R Z6090 u70 70),Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4477 u27 27),(R (R Z7577 u64 64) u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1930,Z5278,Z1930,Z1930⟩,⟨(R u49 Z2588 49),(R Z5639 u26 26),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3458,Z6376,Z3458,Z3458⟩⟩,⟨⟨Z1128,Z4692,(R Z7832 u64 64),Z1128⟩,⟨Z2174,(R (R Z5366 u20 20) u32 32),Z2174,Z2174⟩,⟨Z2780,(R (R Z5730 u32 32) u103 103),Z2780,Z2780⟩,⟨Z3716,Z6564,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4176,(R Z6804 u68 68),(R u65 Z239 65)⟩,⟨(R u93 Z1493 93),(R Z5138 u32 32),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z5480,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3005 60),(R Z5966 u68 68),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z564,Z4345,(R Z7203 u88 88),Z564⟩,⟨Z1770,(R Z5222 u26 26),Z1770,Z1770⟩,⟨(R u104 (R u80 Z2481 80) 104),Z5566,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3259,(R Z6150 u71 71),Z3259,Z3259⟩⟩,⟨⟨Z927,(R (R Z4523 u32 32) u103 103),(R Z7667 u88 88),Z927⟩,⟨Z1989,Z5299,Z1989,Z1989⟩,⟨(R u60 Z2639 60),(R (R Z5661 u27 27) u32 32),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3521,Z6416,Z3521,Z3521⟩⟩,⟨⟨Z1172,(R Z5062 u32 32),Z1172,Z1172⟩,⟨Z2203,(R (R Z5390 u20 20) u103 103),Z2203,Z2203⟩,⟨Z2807,(R Z5752 u32 32),Z2807,Z2807⟩,⟨Z3763,Z6594,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z6656,(R u65 Z21 65)⟩,⟨(R u93 Z1287 93),(R Z5086 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2235,(R Z5423 u103 103),Z2235,Z2235⟩,⟨(R (R Z2861 u40 40) u64 64),Z5806,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4235,(R Z6863 u68 68),(R u1 Z408 1)⟩,⟨(R u29 Z1567 29),(R Z5166 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2356 109),(R Z5511 u26 26),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u60 (R u28 Z3061 28) 60),(R Z6018 u68 68),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4400,Z7355,(R Z693 u16 16)⟩,⟨Z1827,(R Z5243 u26 26),Z1827,Z1827⟩,⟨Z2522,(R (R Z5598 u26 26) u32 32),Z2522,Z2522⟩,⟨Z3319,Z6228,Z3319,Z3319⟩⟩,⟨⟨Z984,Z4572,(R Z7753 u64 64),Z984⟩,⟨(R u45 Z2084 45),(R Z5325 u20 20),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2714 113),(R Z5693 u27 27),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3632,(R Z6470 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,Z6690,(R u1 Z39 1)⟩,⟨Z1400,Z5105,Z1400,Z1400⟩,⟨Z2253,(R Z5442 u26 26),Z2253,Z2253⟩,⟨(R u49 Z2901 49),(R Z5831 u103 103),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z502,(R Z4273 u20 20),(R (R (R Z6981 u64 64) u70 70) u88 88),Z502⟩,⟨Z1659,Z5192,Z1659,Z1659⟩,⟨(R u45 Z2394 45),(R Z5528 u27 27),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3175,(R (R Z6056 u70 70) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u80 Z806 80),(R Z4445 u26 26),Z7527,(R u80 Z806 80)⟩,⟨(R u104 Z1856 104),(R Z5261 u32 32),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2554 113),(R Z5623 u26 26),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3372,Z6280,Z3372,Z3372⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4631 u103 103),Z7788,(R u93 Z1077 93)⟩,⟨Z2151,(R (R Z5347 u20 20) u26 26),Z2151,Z2151⟩,⟨Z2764,(R Z5716 u32 32),Z2764,Z2764⟩,⟨Z3675,Z6544,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4148 u32 32),(R Z6760 u68 68),(R u1 Z99 1)⟩,⟨(R u29 Z1476 29),(R Z5125 u26 26),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5460 u32 32),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z2989,(R Z5879 u70 70),Z2989,Z2989⟩⟩,⟨⟨Z550,(R Z4320 u26 26),(R (R (R Z7117 u64 64) u71 71) u88 88),Z550⟩,⟨Z1737,(R Z5209 u26 26),Z1737,Z1737⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5549,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3211,(R Z6102 u71 71),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4495 u27 27),Z7615,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1945 u40 40),Z5283,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2602 113),(R Z5645 u26 26),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3464,Z6384,Z3464,Z3464⟩⟩,⟨⟨(R (R Z1144 u70 70) u88 88),Z4703,Z7844,(R (R Z1144 u70 70) u88 88)⟩,⟨Z2178,(R (R Z5371 u20 20) u32 32),Z2178,Z2178⟩,⟨Z2784,(R Z5734 u32 32),Z2784,Z2784⟩,⟨Z3724,Z6574,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z264,Z4188,(R (R Z6820 u68 68) u88 88),Z264⟩,⟨(R u93 Z1497 93),(R Z5142 u32 32),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R Z5484 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3037,(R Z5978 u68 68),Z3037,Z3037⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4352,Z7275,(R u28 (R u12 Z573 12) 28)⟩,⟨Z1788,Z5226,Z1788,Z1788⟩,⟨(R u49 Z2505 49),Z5573,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3292,(R Z6162 u71 71),Z3292,Z3292⟩⟩,⟨⟨Z933,(R Z4529 u32 32),(R (R Z7672 u64 64) u88 88),Z933⟩,⟨Z1996,Z5305,Z1996,Z1996⟩,⟨Z2664,(R Z5668 u27 27),Z2664,Z2664⟩,⟨Z3536,Z6428,Z3536,Z3536⟩⟩,⟨⟨(R (R Z1195 u71 71) u88 88),Z5067,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2211,(R (R Z5396 u20 20) u103 103),Z2211,Z2211⟩,⟨Z2818,Z5769,Z2818,Z2818⟩,⟨Z3771,(R Z6600 u64 64),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,Z6664,(R u65 Z25 65)⟩,⟨Z1304,(R Z5090 u27 27),Z1304,Z1304⟩,⟨Z2239,Z5429,Z2239,Z2239⟩,⟨Z2868,Z5812,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z440 65),Z4248,(R (R Z6868 u64 64) u68 68),(R u65 Z440 65)⟩,⟨(R u93 Z1581 93),(R Z5171 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2361 109),(R Z5515 u26 26),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u60 (R u28 Z3068 28) 60),(R (R Z6026 u64 64) u68 68),(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨(R u80 Z710 80),Z4413,Z7378,(R u80 Z710 80)⟩,⟨Z1834,(R Z5248 u27 27),Z1834,Z1834⟩,⟨(R u49 Z2526 49),(R (R Z5602 u26 26) u32 32),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R Z6246 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1019,(R Z4592 u103 103),Z7761,Z1019⟩,⟨Z2107,(R (R Z5329 u20 20) u32 32),Z2107,Z2107⟩,⟨Z2731,(R Z5698 u27 27),Z2731,Z2731⟩,⟨Z3641,(R Z6478 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3938,(R Z6698 u64 64),(R u1 Z43 1)⟩,⟨Z1406,Z5109,Z1406,Z1406⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z5447 u27 27),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u113 Z2933 113),Z5838,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4280 u20 20),(R (R Z7021 u64 64) u70 70),(R Z506 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5196 u20 20) u27 27),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2398 45),(R Z5533 u32 32),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3181 u64 64),(R Z6074 u70 70),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4452 u26 26),Z7532,(R u80 (R u72 Z817 72) 80)⟩,⟨Z1871,(R Z5266 u32 32),Z1871,Z1871⟩,⟨(R u113 Z2558 113),(R (R Z5627 u26 26) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3384,(R Z6292 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z1095,(R Z4648 u103 103),Z7818,Z1095⟩,⟨Z2158,(R (R Z5353 u20 20) u27 27),Z2158,Z2158⟩,⟨Z2771,(R Z5720 u32 32),Z2771,Z2771⟩,⟨Z3688,Z6550,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4159 u103 103),(R Z6772 u68 68),(R u1 Z103 1)⟩,⟨(R u93 Z1485 93),(R Z5129 u27 27),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),(R Z5465 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2993 u124 124),Z5942,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z556,Z4332,(R Z7154 u71 71),Z556⟩,⟨Z1755,Z5213,Z1755,Z1755⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5554,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨(R Z3233 u64 64),(R Z6120 u71 71),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z4508 u27 27),(R Z7643 u88 88),(R (R Z907 u20 20) u26 26)⟩,⟨(R u104 Z1951 104),(R Z5287 u103 103),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2612 113),(R Z5652 u26 26),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3489,Z6394,Z3489,Z3489⟩⟩,⟨⟨Z1148,Z4716,(R Z7848 u64 64),Z1148⟩,⟨Z2184,(R Z5376 u20 20),Z2184,Z2184⟩,⟨Z2795,(R Z5739 u32 32),Z2795,Z2795⟩,⟨Z3738,Z6580,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4202 u26 26),(R Z6839 u68 68),(R Z268 u8 8)⟩,⟨(R u29 Z1509 29),(R Z5147 u32 32),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z5493,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3043,(R Z5990 u68 68),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z580 12),(R Z4369 u26 26),Z7285,(R u12 Z580 12)⟩,⟨Z1800,Z5230,Z1800,Z1800⟩,⟨(R u113 Z2509 113),Z5579,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3299,Z6194,Z3299,Z3299⟩⟩,⟨⟨(R Z959 u20 20),(R Z4536 u32 32),(R Z7680 u88 88),(R Z959 u20 20)⟩,⟨(R Z2001 u40 40),Z5312,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2675 u124 124),(R Z5674 u27 27),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3545,Z6438,Z3545,Z3545⟩⟩,⟨⟨(R (R Z1199 u71 71) u88 88),Z5072,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2217,(R Z5403 u20 20),Z2217,Z2217⟩,⟨Z2831,Z5781,Z2831,Z2831⟩,⟨Z3794,Z6635,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3874,(R Z6672 u64 64),(R u65 Z30 65)⟩,⟨Z1350,Z5096,Z1350,Z1350⟩,⟨Z2243,(R Z5433 u26 26),Z2243,Z2243⟩,⟨(R u104 Z2874 104),(R Z5819 u103 103),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z455,(R Z4257 u20 20),(R Z6875 u68 68),Z455⟩,⟨(R u93 Z1592 93),Z5179,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2365 109),(R Z5520 u26 26),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6034 u70 70),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4425 u26 26) u32 32),Z7390,(R Z746 u16 16)⟩,⟨(R Z1844 u40 40),(R Z5252 u27 27),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2530 49),(R (R Z5607 u26 26) u32 32),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3335,Z6258,Z3335,Z3335⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4603,(R Z7768 u64 64),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u109 Z2121 109),(R Z5333 u20 20),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2748,(R Z5707 u27 27),Z2748,Z2748⟩,⟨Z3647,(R Z6488 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4126 u20 20),(R Z6707 u64 64),(R u65 Z70 65)⟩,⟨(R Z1410 u92 92),Z5114,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z5452 u27 27),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z2946,Z5856,Z2946,Z2946⟩⟩,⟨⟨(R Z511 u76 76),(R Z4300 u20 20),(R Z7049 u71 71),(R Z511 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5200 u20 20) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2421 109),(R Z5537 u32 32),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3196,(R Z6082 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4469 u27 27) u32 32),(R Z7551 u64 64),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u109 Z1905 109),Z5273,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2578 49),(R Z5632 u26 26),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3451,Z6362,Z3451,Z3451⟩⟩,⟨⟨Z1111,Z4675,Z7825,Z1111⟩,⟨Z2165,(R (R Z5361 u20 20) u27 27),Z2165,Z2165⟩,⟨Z2776,(R (R Z5725 u32 32) u103 103),Z2776,Z2776⟩,⟨Z3704,Z6559,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4168,(R (R Z6794 u68 68) u88 88),(R u65 Z130 65)⟩,⟨(R u93 Z1489 93),(R Z5133 u27 27),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z5475,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2998 u124 124),(R (R Z5958 u68 68) u71 71),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4337 u103 103),(R (R Z7169 u64 64) u71 71),(R Z560 u76 76)⟩,⟨Z1761,Z5217,Z1761,Z1761⟩,⟨(R u104 (R u80 Z2476 80) 104),(R Z5560 u103 103),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3243,(R Z6134 u71 71),Z3243,Z3243⟩⟩,⟨⟨Z923,(R Z4517 u32 32),(R (R Z7651 u64 64) u88 88),Z923⟩,⟨(R u104 Z1962 104),Z5293,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2616 113),(R (R Z5656 u27 27) u32 32),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3500,(R Z6404 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z1158,Z5058,Z1158,Z1158⟩,⟨Z2188,(R Z5381 u20 20),Z2188,Z2188⟩,⟨Z2802,(R Z5745 u32 32),Z2802,Z2802⟩,⟨Z3759,Z6588,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z315,(R Z4212 u32 32),(R Z6844 u68 68),Z315⟩,⟨(R u93 Z1530 93),Z5153,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),Z5499,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3047 u124 124),(R Z6002 u68 68),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z618,(R Z4377 u32 32),Z7318,Z618⟩,⟨(R Z1814 u103 103),(R (R Z5235 u26 26) u27 27),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2513 113),Z5586,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3311 u124 124),Z6206,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z969,(R Z4548 u32 32),Z7735,Z969⟩,⟨(R u104 (R u72 Z2071 72) 104),(R (R Z5316 u20 20) u32 32),(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,⟨(R Z2679 u124 124),(R Z5679 u27 27),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3559,(R Z6446 u64 64),Z3559,Z3559⟩⟩,⟨⟨(R (R Z1224 u8 8) u20 20),(R (R Z5076 u20 20) u27 27),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2221,(R Z5410 u20 20),Z2221,Z2221⟩,⟨(R Z2837 u103 103),(R Z5794 u103 103),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3813,Z6643,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R Z6651 u64 64),(R u1 Z18 1)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5082 u20 20),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2229,(R Z5419 u27 27),Z2229,Z2229⟩,⟨Z2844,Z5801,Z2844,Z2844⟩⟩,⟨⟨(R Z321 u8 8),Z4227,(R Z6851 u68 68),(R Z321 u8 8)⟩,⟨(R u93 Z1535 93),Z5163,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z5508,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u60 Z3054 60),(R Z6012 u68 68),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4384,(R Z7339 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1821,(R Z5240 u26 26),Z1821,Z1821⟩,⟨(R u113 Z2518 113),(R (R Z5593 u26 26) u27 27),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3316 u124 124),Z6216,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z980,Z4564,Z7748,Z980⟩,⟨(R u104 (R u72 Z2076 72) 104),(R Z5321 u20 20),(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,⟨Z2705,(R Z5688 u27 27),Z2705,Z2705⟩,⟨Z3596,(R Z6460 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,Z6684,(R u1 Z36 1)⟩,⟨(R Z1357 u92 92),(R Z5102 u26 26),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u60 Z2250 60),(R Z5438 u26 26),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z2888 u88 88),(R Z5827 u103 103),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z491,(R (R Z4270 u20 20) u32 32),(R Z6952 u70 70),Z491⟩,⟨(R u80 Z1642 80),Z5186,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u45 Z2385 45),(R Z5525 u27 27),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6050 u70 70),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z4437 u26 26) u103 103),(R Z7506 u88 88),(R u80 Z760 80)⟩,⟨(R u104 Z1850 104),(R Z5258 u32 32),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2551 113),(R Z5619 u26 26),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3353,Z6274,Z3353,Z3353⟩⟩,⟨⟨Z1065,(R Z4624 u103 103),Z7782,Z1065⟩,⟨Z2144,(R Z5339 u20 20),Z2144,Z2144⟩,⟨Z2754,(R Z5712 u32 32),Z2754,Z2754⟩,⟨Z3656,Z6536,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4142 u27 27),(R Z6748 u68 68),(R u1 Z90 1)⟩,⟨(R u29 Z1472 29),(R Z5121 u26 26),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2290 u76 76),(R Z5457 u32 32),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2978,Z5865,Z2978,Z2978⟩⟩,⟨⟨(R u12 Z521 12),Z4316,(R Z7100 u71 71),(R u12 Z521 12)⟩,⟨Z1734,(R Z5206 u20 20),Z1734,Z1734⟩,⟨(R (R Z2457 u16 16) u40 40),Z5545,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3207,(R Z6092 u70 70),Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4481 u27 27) u103 103),Z7590,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1931,Z5279,Z1931,Z1931⟩,⟨(R u49 Z2589 49),(R Z5641 u26 26),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3460,Z6378,Z3460,Z3460⟩⟩,⟨⟨Z1139,Z4694,Z7835,Z1139⟩,⟨Z2175,(R (R Z5367 u20 20) u32 32),Z2175,Z2175⟩,⟨Z2781,(R (R Z5731 u32 32) u103 103),Z2781,Z2781⟩,⟨Z3718,(R Z6566 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z4183,(R (R Z6805 u64 64) u68 68),(R (R Z244 u70 70) u71 71)⟩,⟨(R u93 Z1494 93),(R Z5139 u32 32),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),(R Z5481 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3007 60),(R Z5968 u68 68),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4349,(R Z7235 u88 88),(R u12 Z567 12)⟩,⟨Z1782,(R Z5223 u27 27),Z1782,Z1782⟩,⟨(R u49 Z2490 49),Z5567,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3260,(R Z6154 u71 71),Z3260,Z3260⟩⟩,⟨⟨Z929,(R (R Z4524 u32 32) u103 103),(R Z7668 u88 88),Z929⟩,⟨Z1990,Z5301,Z1990,Z1990⟩,⟨(R u60 Z2645 60),(R (R Z5662 u27 27) u32 32),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3527,Z6422,Z3527,Z3527⟩⟩,⟨⟨Z1174,Z5064,Z1174,Z1174⟩,⟨Z2205,(R (R Z5391 u20 20) u103 103),Z2205,Z2205⟩,⟨Z2810,Z5756,Z2810,Z2810⟩,⟨Z3765,Z6596,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3856,Z6658,(R u65 Z22 65)⟩,⟨(R u93 Z1292 93),(R Z5087 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2236,Z5425,Z2236,Z2236⟩,⟨(R (R Z2864 u40 40) u64 64),Z5807,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z415 1),Z4236,(R Z6864 u68 68),(R u1 Z415 1)⟩,⟨(R u29 Z1568 29),(R Z5167 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2358 109),(R Z5512 u26 26),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u60 (R u28 Z3062 28) 60),(R Z6020 u68 68),(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4403,Z7357,(R Z694 u16 16)⟩,⟨Z1828,(R Z5245 u26 26),Z1828,Z1828⟩,⟨(R u49 Z2523 49),(R (R Z5599 u26 26) u32 32),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3320,(R Z6232 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z985,Z4584,Z7754,Z985⟩,⟨(R u45 Z2090 45),(R Z5326 u20 20),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2719 113),(R Z5694 u27 27),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3633,(R Z6472 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,Z6692,(R u1 Z40 1)⟩,⟨Z1401,Z5106,Z1401,Z1401⟩,⟨(R u60 Z2254 60),(R (R Z5443 u27 27) u32 32),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u49 Z2907 49),(R Z5833 u103 103),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z503,(R Z4274 u20 20),(R (R Z7000 u64 64) u70 70),Z503⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5193 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2395 45),(R Z5530 u27 27),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3176,(R Z6062 u70 70),Z3176,Z3176⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4449 u26 26),Z7528,(R u80 (R u72 Z811 72) 80)⟩,⟨Z1858,(R Z5262 u32 32),Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R Z5624 u26 26),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3373,Z6284,Z3373,Z3373⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4632 u103 103),Z7789,(R u93 Z1082 93)⟩,⟨Z2152,(R (R Z5350 u20 20) u26 26),Z2152,Z2152⟩,⟨Z2768,(R (R Z5717 u32 32) u103 103),Z2768,Z2768⟩,⟨Z3677,Z6546,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4152,(R (R Z6763 u64 64) u68 68),(R u1 Z100 1)⟩,⟨(R u29 Z1477 29),(R Z5126 u26 26),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),(R Z5462 u32 32),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,(R Z5883 u71 71),Z2990,Z2990⟩⟩,⟨⟨Z551,(R Z4325 u32 32),(R Z7132 u71 71),Z551⟩,⟨Z1749,(R Z5210 u27 27),Z1749,Z1749⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5550,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3228,(R Z6106 u71 71),Z3228,Z3228⟩⟩,⟨⟨Z883,(R Z4496 u27 27),(R Z7617 u64 64),Z883⟩,⟨(R Z1947 u40 40),Z5284,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2603 113),(R Z5646 u26 26),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3465,Z6386,Z3465,Z3465⟩⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z4704,(R Z7845 u64 64),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2179,(R (R Z5372 u20 20) u32 32),Z2179,Z2179⟩,⟨Z2785,(R Z5736 u32 32),Z2785,Z2785⟩,⟨Z3733,Z6575,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z265,Z4194,(R (R Z6822 u68 68) u88 88),Z265⟩,⟨(R u93 Z1498 93),(R Z5143 u32 32),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),(R Z5486 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3038,(R Z5980 u68 68),Z3038,Z3038⟩⟩,⟨⟨(R u12 Z574 12),Z4356,(R Z7277 u64 64),(R u12 Z574 12)⟩,⟨Z1789,(R Z5227 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2506 113),Z5575,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3293,Z6172,Z3293,Z3293⟩⟩,⟨⟨Z934,(R Z4531 u32 32),(R Z7673 u88 88),Z934⟩,⟨(R Z1998 u40 40),Z5306,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2667,(R Z5671 u27 27),Z2667,Z2667⟩,⟨Z3540,Z6430,Z3540,Z3540⟩⟩,⟨⟨(R Z1196 u88 88),Z5068,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2212,(R Z5398 u20 20),Z2212,Z2212⟩,⟨Z2820,Z5770,Z2820,Z2820⟩,⟨Z3773,Z6630,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,Z6666,(R u65 Z26 65)⟩,⟨Z1341,(R Z5091 u32 32),Z1341,Z1341⟩,⟨Z2240,Z5430,Z2240,Z2240⟩,⟨(R u104 Z2869 104),Z5813,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4251,(R Z6869 u68 68),(R u65 Z441 65)⟩,⟨(R u93 Z1583 93),Z5176,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2362 109),(R Z5516 u26 26),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u60 (R u28 Z3072 28) 60),(R (R Z6028 u64 64) u68 68),(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨(R Z722 u70 70),Z4416,Z7379,(R Z722 u70 70)⟩,⟨Z1838,(R Z5249 u27 27),Z1838,Z1838⟩,⟨(R u49 Z2527 49),(R (R Z5603 u26 26) u32 32),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3327,(R Z6248 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4596,(R Z7762 u64 64),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R u109 Z2110 109),(R Z5330 u20 20),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2734,(R Z5700 u27 27),Z2734,Z2734⟩,⟨Z3642,(R Z6480 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3950,Z6702,(R u1 Z44 1)⟩,⟨(R Z1407 u92 92),Z5110,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u60 Z2259 60),(R Z5448 u27 27),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u113 Z2934 113),Z5843,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4284 u20 20) u103 103),(R Z7029 u70 70),(R Z507 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5197 u20 20) u32 32),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2409 109),(R (R Z5534 u32 32) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3182 u64 64),(R Z6076 u70 70),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4462 u26 26),Z7534,(R u80 (R u72 Z818 72) 80)⟩,⟨(R u45 Z1873 45),(R Z5267 u32 32),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2575,(R (R Z5628 u26 26) u103 103),Z2575,Z2575⟩,⟨Z3385,Z6350,Z3385,Z3385⟩⟩,⟨⟨Z1098,Z4655,Z7819,Z1098⟩,⟨Z2159,(R (R Z5356 u20 20) u27 27),Z2159,Z2159⟩,⟨Z2773,(R Z5721 u32 32),Z2773,Z2773⟩,⟨Z3697,Z6552,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4160 u103 103),(R Z6774 u68 68),(R u1 Z104 1)⟩,⟨(R u93 Z1486 93),(R (R Z5130 u27 27) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),Z5467,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2994 u124 124),(R Z5951 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z557,Z4333,(R (R Z7157 u64 64) u71 71),Z557⟩,⟨Z1756,(R Z5214 u103 103),Z1756,Z1756⟩,⟨(R u104 Z2472 104),Z5555,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨(R Z3234 u64 64),(R (R Z6122 u71 71) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z920,(R Z4512 u27 27),(R Z7645 u88 88),Z920⟩,⟨(R u104 Z1953 104),(R Z5288 u103 103),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u113 Z2613 113),(R (R Z5653 u27 27) u32 32),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3491,(R Z6398 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z1154,Z4720,Z1154,Z1154⟩,⟨Z2185,(R Z5377 u20 20),Z2185,Z2185⟩,⟨Z2796,(R Z5741 u32 32),Z2796,Z2796⟩,⟨Z3741,Z6582,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z4204 u26 26),(R Z6841 u68 68),(R Z269 u8 8)⟩,⟨(R u29 Z1510 29),Z5150,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,Z5495,Z2329,Z2329⟩,⟨Z3044,(R Z5992 u68 68),Z3044,Z3044⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z4372 u26 26),(R Z7286 u64 64),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1811,Z5231,Z1811,Z1811⟩,⟨(R u113 Z2510 113),Z5580,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3300,Z6196,Z3300,Z3300⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z4539 u32 32),(R (R Z7681 u64 64) u88 88),(R (R Z960 u20 20) u27 27)⟩,⟨(R Z2002 u40 40),(R Z5313 u20 20),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2676 u124 124),(R Z5675 u27 27),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3546,Z6440,Z3546,Z3546⟩⟩,⟨⟨(R Z1200 u71 71),(R Z5073 u20 20),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2218,(R Z5406 u20 20),Z2218,Z2218⟩,⟨(R Z2834 u103 103),Z5784,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3799,Z6636,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,Z6674,(R u65 Z31 65)⟩,⟨Z1353,Z5097,Z1353,Z1353⟩,⟨(R u60 Z2245 60),(R Z5434 u26 26),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2877,(R Z5822 u103 103),Z2877,Z2877⟩⟩,⟨⟨Z459,(R Z4259 u20 20),(R Z6876 u68 68),Z459⟩,⟨(R u93 Z1593 93),Z5181,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2381,(R (R Z5521 u27 27) u32 32),Z2381,Z2381⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6038 u70 70),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4427 u26 26) u32 32),(R Z7394 u64 64),(R Z747 u16 16)⟩,⟨(R u104 Z1845 104),(R Z5253 u27 27),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2531 49),(R (R Z5609 u26 26) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3337,Z6260,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4604,Z7776,(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R u109 Z2122 109),(R Z5334 u20 20),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2749,(R Z5708 u32 32),Z2749,Z2749⟩,⟨Z3649,(R (R Z6490 u64 64) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4128 u20 20),(R Z6708 u64 64),(R u65 Z71 65)⟩,⟨(R Z1411 u92 92),(R (R Z5115 u26 26) u27 27),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2269,(R Z5453 u27 27),Z2269,Z2269⟩,⟨(R u60 Z2947 60),Z5858,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z512,(R Z4305 u20 20),(R Z7055 u71 71),Z512⟩,⟨Z1712,(R Z5201 u20 20),Z1712,Z1712⟩,⟨(R u109 Z2424 109),(R Z5538 u32 32),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3197,(R Z6084 u70 70),Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4471 u27 27) u32 32),Z7559,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1906 109),Z5275,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2579 49),(R Z5633 u26 26),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3452,Z6366,Z3452,Z3452⟩⟩,⟨⟨Z1114,Z4676,(R Z7826 u64 64),Z1114⟩,⟨Z2166,(R (R Z5362 u20 20) u27 27),Z2166,Z2166⟩,⟨Z2777,(R (R Z5726 u32 32) u103 103),Z2777,Z2777⟩,⟨Z3706,Z6560,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4171,(R Z6797 u68 68),(R (R Z139 u68 68) u71 71)⟩,⟨(R u93 Z1490 93),(R Z5134 u27 27),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z5476,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,(R (R Z5960 u68 68) u71 71),Z2999,Z2999⟩⟩,⟨⟨(R Z561 u76 76),(R Z4338 u103 103),Z7181,(R Z561 u76 76)⟩,⟨Z1762,Z5218,Z1762,Z1762⟩,⟨(R u104 Z2478 104),(R Z5561 u103 103),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3245,(R Z6142 u71 71),Z3245,Z3245⟩⟩,⟨⟨Z924,(R Z4519 u32 32),(R Z7653 u88 88),Z924⟩,⟨(R u104 Z1964 104),Z5294,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u113 Z2617 113),(R (R Z5657 u27 27) u32 32),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3501,Z6410,Z3501,Z3501⟩⟩,⟨⟨Z1164,Z5059,Z1164,Z1164⟩,⟨Z2189,(R Z5385 u20 20),Z2189,Z2189⟩,⟨Z2804,(R Z5746 u32 32),Z2804,Z2804⟩,⟨Z3760,Z6590,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z317,Z4216,(R Z6845 u68 68),Z317⟩,⟨(R u93 Z1531 93),(R Z5157 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),Z5501,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3048 u124 124),(R Z6004 u68 68),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4379 u32 32),(R Z7320 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1815,(R (R Z5236 u26 26) u32 32),Z1815,Z1815⟩,⟨(R u113 Z2514 113),(R (R (R Z5587 u26 26) u27 27) u32 32),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3312 u124 124),Z6208,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨Z970,(R Z4551 u32 32),Z7736,Z970⟩,⟨(R u104 (R u72 Z2072 72) 104),(R Z5317 u20 20),(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,⟨(R Z2680 u124 124),(R (R Z5682 u27 27) u103 103),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3561,(R Z6448 u64 64),Z3561,Z3561⟩⟩,⟨⟨(R (R Z1225 u8 8) u32 32),(R (R Z5077 u20 20) u32 32),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨Z2222,(R Z5411 u20 20),Z2222,Z2222⟩,⟨(R Z2838 u103 103),(R Z5795 u103 103),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3816,Z6644,Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R Z6652 u64 64),(R u65 Z19 65)⟩,⟨(R u93 Z1281 93),(R Z5083 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2230,(R Z5420 u32 32),Z2230,Z2230⟩,⟨Z2847,Z5803,Z2847,Z2847⟩⟩,⟨⟨(R Z323 u8 8),Z4228,(R Z6853 u68 68),(R Z323 u8 8)⟩,⟨(R u93 Z1536 93),Z5164,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2338 45),(R (R Z5509 u26 26) u27 27),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u60 Z3055 60),(R Z6014 u68 68),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4388,(R (R Z7342 u64 64) u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1822,(R Z5241 u26 26),Z1822,Z1822⟩,⟨(R u113 Z2519 113),(R (R Z5596 u26 26) u27 27),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3317,Z6218,Z3317,Z3317⟩⟩,⟨⟨Z981,Z4568,Z7749,Z981⟩,⟨(R u104 (R Z2077 u103 103) 104),(R Z5322 u20 20),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u113 Z2708 113),(R Z5689 u27 27),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3613,(R Z6466 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R Z6686 u64 64),(R u1 Z37 1)⟩,⟨Z1358,(R Z5103 u27 27),Z1358,Z1358⟩,⟨(R u12 Z2251 12),(R Z5439 u26 26),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2893,(R Z5828 u103 103),Z2893,Z2893⟩⟩,⟨⟨Z492,(R (R Z4271 u20 20) u32 32),(R (R Z6972 u70 70) u88 88),Z492⟩,⟨(R u80 Z1648 80),Z5188,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u45 Z2386 45),(R Z5526 u27 27),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6052 u70 70),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4440 u26 26) u103 103),(R (R Z7511 u64 64) u88 88),(R Z776 u71 71)⟩,⟨Z1852,(R Z5259 u32 32),Z1852,Z1852⟩,⟨(R u113 Z2552 113),(R Z5620 u26 26),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3357,Z6276,Z3357,Z3357⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4625 u103 103),Z7783,(R u93 Z1070 93)⟩,⟨Z2146,(R (R (R Z5340 u20 20) u26 26) u27 27),Z2146,Z2146⟩,⟨Z2757,(R Z5713 u32 32),Z2757,Z2757⟩,⟨Z3661,Z6542,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4144 u27 27),(R Z6757 u68 68),(R u1 Z91 1)⟩,⟨(R u29 Z1473 29),(R Z5122 u26 26),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5458 u32 32),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2979,Z5868,Z2979,Z2979⟩⟩,⟨⟨Z525,(R Z4317 u26 26),(R (R Z7106 u64 64) u71 71),Z525⟩,⟨Z1735,(R Z5207 u20 20),Z1735,Z1735⟩,⟨(R (R Z2458 u16 16) u64 64),Z5546,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3208,(R Z6094 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4484 u27 27) u103 103),Z7599,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1934,Z5280,Z1934,Z1934⟩,⟨(R u49 Z2590 49),(R Z5642 u26 26),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3462,Z6380,Z3462,Z3462⟩⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z4695,(R Z7836 u64 64),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2176,(R (R Z5368 u20 20) u32 32),Z2176,Z2176⟩,⟨Z2782,(R Z5732 u32 32),Z2782,Z2782⟩,⟨Z3719,(R Z6567 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z255,Z4184,(R Z6809 u68 68),Z255⟩,⟨(R u93 Z1495 93),(R (R Z5140 u32 32) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),(R Z5482 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3011,(R Z5974 u68 68),Z3011,Z3011⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4350,(R (R Z7237 u64 64) u88 88),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1783,(R Z5224 u32 32),Z1783,Z1783⟩,⟨(R u49 Z2494 49),Z5571,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3261,(R Z6156 u71 71),Z3261,Z3261⟩⟩,⟨⟨Z931,(R Z4527 u32 32),(R Z7669 u88 88),Z931⟩,⟨Z1993,Z5302,Z1993,Z1993⟩,⟨(R Z2651 u20 20),(R Z5666 u27 27),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3528,Z6424,Z3528,Z3528⟩⟩,⟨⟨Z1187,(R Z5065 u103 103),Z1187,Z1187⟩,⟨Z2209,(R (R Z5392 u20 20) u103 103),Z2209,Z2209⟩,⟨Z2815,(R Z5763 u103 103),Z2815,Z2815⟩,⟨Z3767,(R Z6598 u64 64),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,Z6660,(R u65 Z23 65)⟩,⟨(R u93 Z1293 93),Z5088,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2237,Z5426,Z2237,Z2237⟩,⟨(R (R Z2865 u40 40) u64 64),Z5809,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z4240,(R Z6865 u68 68),(R u1 Z420 1)⟩,⟨(R u29 Z1569 29),(R Z5168 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2359 109),(R (R Z5513 u26 26) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u60 Z3066 60),(R Z6022 u68 68),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4404,Z7363,(R Z695 u16 16)⟩,⟨Z1832,(R Z5246 u26 26),Z1832,Z1832⟩,⟨(R u49 Z2524 49),(R (R (R Z5600 u26 26) u32 32) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,Z6238,Z3321,Z3321⟩⟩,⟨⟨Z986,Z4588,(R Z7758 u64 64),Z986⟩,⟨(R u45 Z2095 45),(R (R Z5327 u20 20) u26 26),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2720 113),(R Z5696 u27 27),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3635,(R Z6474 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,Z6694,(R u1 Z41 1)⟩,⟨Z1403,(R Z5107 u103 103),Z1403,Z1403⟩,⟨(R u12 Z2255 12),(R Z5445 u27 27),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u113 Z2921 113),(R Z5834 u103 103),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z504,(R Z4276 u20 20),(R Z7016 u70 70),Z504⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5194 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2396 45),(R Z5531 u27 27),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3179 u64 64),(R Z6066 u70 70),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4450 u26 26),Z7529,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u104 Z1861 104),(R Z5263 u32 32),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2556 113),(R (R Z5625 u26 26) u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3375,Z6288,Z3375,Z3375⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4636 u103 103),(R Z7790 u64 64),(R u93 Z1083 93)⟩,⟨Z2156,(R (R Z5351 u20 20) u26 26),Z2156,Z2156⟩,⟨Z2769,(R Z5718 u32 32),Z2769,Z2769⟩,⟨Z3680,Z6547,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4155,(R Z6766 u68 68),(R u1 Z101 1)⟩,⟨(R u29 Z1483 29),(R (R Z5127 u27 27) u32 32),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2298 45),(R Z5463 u32 32),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2991,Z5930,Z2991,Z2991⟩⟩,⟨⟨Z554,(R Z4327 u32 32),(R (R Z7136 u64 64) u71 71),Z554⟩,⟨Z1753,(R Z5211 u32 32),Z1753,Z1753⟩,⟨(R u80 Z2468 80),(R Z5551 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3229,(R Z6114 u71 71),Z3229,Z3229⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z4500 u27 27),Z7625,(R (R Z904 u20 20) u26 26)⟩,⟨(R Z1948 u40 40),(R Z5285 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2604 113),(R Z5648 u26 26),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3467,Z6388,Z3467,Z3467⟩⟩,⟨⟨(R Z1146 u70 70),Z4707,Z7846,(R Z1146 u70 70)⟩,⟨Z2182,(R (R Z5374 u20 20) u103 103),Z2182,Z2182⟩,⟨Z2786,(R Z5737 u32 32),Z2786,Z2786⟩,⟨Z3735,Z6576,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z266,Z4196,(R (R Z6823 u68 68) u88 88),Z266⟩,⟨(R u93 Z1499 93),(R Z5144 u32 32),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),(R Z5487 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3041,(R (R Z5982 u68 68) u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4364,Z7280,(R u28 (R u12 Z575 12) 28)⟩,⟨Z1791,Z5228,Z1791,Z1791⟩,⟨(R u113 Z2507 113),Z5576,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3294,Z6178,Z3294,Z3294⟩⟩,⟨⟨Z936,(R Z4532 u32 32),(R Z7676 u88 88),Z936⟩,⟨(R Z1999 u40 40),Z5308,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2670,(R (R Z5672 u27 27) u103 103),Z2670,Z2670⟩,⟨Z3542,Z6434,Z3542,Z3542⟩⟩,⟨⟨(R (R Z1197 u71 71) u88 88),Z5069,(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z2214,(R Z5399 u20 20),Z2214,Z2214⟩,⟨Z2822,Z5774,Z2822,Z2822⟩,⟨Z3774,Z6632,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,Z6668,(R u65 Z27 65)⟩,⟨Z1342,Z5093,Z1342,Z1342⟩,⟨Z2241,(R (R Z5431 u26 26) u27 27),Z2241,Z2241⟩,⟨Z2871,Z5816,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z446 65),Z4252,(R Z6870 u68 68),(R u65 Z446 65)⟩,⟨(R u93 Z1590 93),Z5177,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),(R Z5517 u26 26),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6030 u70 70) u71 71),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z724,Z4420,Z7381,Z724⟩,⟨(R Z1839 u40 40),(R (R Z5250 u27 27) u103 103),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2528 49),(R (R Z5604 u26 26) u32 32),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3331,Z6254,Z3331,Z3331⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4600,(R Z7765 u64 64),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z2115 109),(R Z5331 u20 20),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2742,(R Z5701 u27 27),Z2742,Z2742⟩,⟨Z3644,(R Z6482 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4123,Z6704,(R u1 Z45 1)⟩,⟨(R Z1408 u92 92),Z5111,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u12 Z2260 12),(R Z5449 u27 27),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2939 113),Z5846,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4293 u20 20),(R (R Z7030 u64 64) u70 70),(R Z508 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5198 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2411 109),(R Z5535 u32 32),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3183,(R Z6078 u70 70),Z3183,Z3183⟩⟩,⟨⟨(R u80 Z819 80),(R Z4466 u26 26),(R Z7538 u64 64),(R u80 Z819 80)⟩,⟨(R u45 Z1880 45),(R Z5269 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2576 49),(R (R Z5630 u26 26) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3388,(R Z6354 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z1107,Z4656,(R Z7822 u64 64),Z1107⟩,⟨Z2162,(R (R Z5358 u20 20) u27 27),Z2162,Z2162⟩,⟨Z2774,(R Z5723 u32 32),Z2774,Z2774⟩,⟨Z3701,Z6554,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4164,(R Z6777 u68 68),(R u65 Z128 65)⟩,⟨(R u93 Z1487 93),(R Z5131 u27 27),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),(R Z5473 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2995 u124 124),(R (R Z5954 u68 68) u70 70),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z558,Z4334,(R (R Z7162 u64 64) u71 71),Z558⟩,⟨Z1759,Z5215,Z1759,Z1759⟩,⟨Z2473,Z5557,Z2473,Z2473⟩,⟨(R Z3235 u64 64),(R (R Z6124 u71 71) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z921,(R Z4515 u32 32),(R Z7646 u88 88),Z921⟩,⟨Z1956,(R Z5290 u103 103),Z1956,Z1956⟩,⟨(R u113 Z2614 113),(R (R Z5654 u27 27) u32 32),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3495,(R Z6400 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z1155,Z4732,Z1155,Z1155⟩,⟨Z2186,(R Z5378 u20 20),Z2186,Z2186⟩,⟨Z2797,(R Z5742 u32 32),Z2797,Z2797⟩,⟨Z3756,Z6584,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4208 u27 27),(R Z6842 u68 68),(R Z270 u8 8)⟩,⟨(R u93 Z1527 93),Z5151,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z5497,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3045,(R Z5994 u68 68),Z3045,Z3045⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z4373 u27 27),(R Z7308 u88 88),(R u28 (R u12 Z585 12) 28)⟩,⟨(R Z1812 u103 103),Z5233,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2511 113),Z5582,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3304,Z6198,Z3304,Z3304⟩⟩,⟨⟨Z967,(R Z4540 u32 32),(R (R Z7684 u64 64) u88 88),Z967⟩,⟨(R u104 (R u72 Z2069 72) 104),(R (R Z5314 u20 20) u26 26),(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨Z2677,(R Z5676 u27 27),Z2677,Z2677⟩,⟨Z3547,Z6442,Z3547,Z3547⟩⟩,⟨⟨Z1205,(R Z5074 u20 20),Z1205,Z1205⟩,⟨Z2219,(R Z5407 u20 20),Z2219,Z2219⟩,⟨Z2835,(R Z5791 u103 103),Z2835,Z2835⟩,⟨Z3800,Z6638,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,Z6676,(R u65 Z32 65)⟩,⟨(R Z1354 u92 92),Z5098,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u12 Z2246 12),(R (R Z5435 u26 26) u103 103),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u104 Z2878 104),(R Z5823 u103 103),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4260 u20 20),(R (R Z6877 u64 64) u68 68),(R u12 Z460 12)⟩,⟨(R u93 Z1594 93),Z5182,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2382,(R Z5522 u27 27),Z2382,Z2382⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6040 u70 70),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4428 u26 26) u32 32),(R Z7502 u88 88),(R Z748 u16 16)⟩,⟨Z1846,(R Z5254 u27 27),Z1846,Z1846⟩,⟨(R u49 Z2532 49),(R Z5612 u26 26),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3339,Z6268,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4608,Z7777,(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R u109 Z2128 109),(R Z5335 u20 20),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2750,(R (R Z5709 u32 32) u103 103),Z2750,Z2750⟩,⟨Z3651,(R (R Z6492 u64 64) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4132,(R Z6710 u64 64),(R (R Z87 u68 68) u70 70)⟩,⟨Z1412,(R (R Z5116 u26 26) u32 32),Z1412,Z1412⟩,⟨Z2270,(R Z5454 u32 32),Z2270,Z2270⟩,⟨(R u60 Z2949 60),Z5859,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4306 u20 20),(R (R Z7056 u71 71) u88 88),(R u12 Z513 12)⟩,⟨Z1723,(R Z5202 u20 20),Z1723,Z1723⟩,⟨(R Z2433 u103 103),(R Z5540 u32 32),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3198,(R Z6086 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4472 u27 27) u32 32),(R Z7560 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1920 u103 103),Z5276,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2586 49),(R Z5634 u26 26),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3455,Z6368,Z3455,Z3455⟩⟩,⟨⟨Z1117,Z4677,(R Z7829 u64 64),Z1117⟩,⟨Z2170,(R (R Z5364 u20 20) u32 32),Z2170,Z2170⟩,⟨Z2778,(R (R Z5727 u32 32) u103 103),Z2778,Z2778⟩,⟨Z3708,Z6562,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4172,(R Z6799 u68 68),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1491 93),(R Z5136 u27 27),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z5477,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3000 60),(R Z5962 u68 68),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4340 u103 103),Z7183,(R Z562 u76 76)⟩,⟨Z1763,Z5220,Z1763,Z1763⟩,⟨(R u104 (R u80 Z2479 80) 104),(R Z5564 u103 103),(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨Z3254,(R Z6146 u71 71),Z3254,Z3254⟩⟩,⟨⟨Z925,(R Z4520 u32 32),(R Z7654 u88 88),Z925⟩,⟨Z1967,Z5296,Z1967,Z1967⟩,⟨Z2628,(R (R Z5658 u27 27) u32 32),Z2628,Z2628⟩,⟨Z3505,Z6412,Z3505,Z3505⟩⟩,⟨⟨Z1167,(R Z5060 u26 26),Z1167,Z1167⟩,⟨Z2197,(R Z5388 u20 20),Z2197,Z2197⟩,⟨Z2805,(R Z5748 u32 32),Z2805,Z2805⟩,⟨Z3761,Z6591,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z318,Z4220,(R (R Z6847 u64 64) u68 68),Z318⟩,⟨(R u93 Z1532 93),Z5158,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),Z5502,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3049 u124 124),(R Z6006 u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4380 u32 32),Z7323,(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1817 u103 103),(R Z5237 u26 26),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2515 113),(R (R Z5589 u26 26) u27 27),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3313 u124 124),Z6210,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z971,(R Z4552 u32 32),Z7737,Z971⟩,⟨(R u104 Z2073 104),(R Z5318 u20 20),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2681,(R (R Z5683 u27 27) u103 103),Z2681,Z2681⟩,⟨Z3589,(R Z6454 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z1226 u8 8) u20 20) u32 32),(R Z5078 u20 20),(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨Z2223,(R Z5413 u20 20),Z2223,Z2223⟩,⟨(R Z2839 u103 103),Z5796,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3820,Z6646,Z3820,Z3820⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37733 ok37733)
