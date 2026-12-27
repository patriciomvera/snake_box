import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s38230 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326231) (lf 8781289765007005958152) (lf 57349)) (node (lf 15503581351) (lf 900827140743299136) (lf 1153040260453302292) (lf 15503581351)) (node (lf 48933166964745) (lf 98966650126366) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925283) (lf 828747552714588168) (lf 1925283) (lf 1925283))) (node (node (lf 13490135177) (lf 3473749) (lf 7969876220142187741192) (lf 13490135177)) (node (lf 3288719405) (lf 16107044931) (lf 8707691955289546227748) (lf 3288719405)) (node (lf 16040681671) (lf 8265096202707324796972) (lf 16040681671) (lf 16040681671)) (node (lf 9224444023324234301610) (lf 1044920335231418382) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47832447000599) (lf 109962102112323) (lf 1152998479011119116) (lf 47832447000599)) (node (lf 12953526455) (lf 105563317338136) (lf 1062957271447273520) (lf 12953526455)) (node (lf 135804250415255) (lf 112162266251316) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248952559) (lf 91269867372582) (lf 17248952559) (lf 17248952559))) (node (node (lf 1286173) (lf 918821190502998046) (lf 8560172033800502018062) (lf 1286173)) (node (lf 12953575583) (lf 7084369465202851627036) (lf 8781623064364780814404) (lf 12953575583)) (node (lf 1810525) (lf 139650862661696) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 972886381565771846) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597587) (lf 3227943) (lf 1107960283042840584) (lf 1597587)) (node (lf 127555698213028) (lf 1008916280780783688) (lf 882787994900496406) (lf 127555698213028)) (node (lf 128106595147913) (lf 9298077834343338311710) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 1130537656016338952) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049477) (lf 3490145) (lf 8781623031379431981064) (lf 95118293049477)) (node (lf 1482805) (lf 7084252369413516525592) (lf 8707908128071660404772) (lf 1482805)) (node (lf 131956429390024) (lf 98967723868206) (lf 131956429390024) (lf 131956429390024)) (node (lf 132507057823917) (lf 138001057775636) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118208171532435) (lf 918817891968114712) (lf 9076770938758344933388) (lf 118208171532435)) (node (lf 1548459) (lf 117657945423896) (lf 1153040260453302320) (lf 1548459)) (node (lf 53332287348809) (lf 8265006136212335362102) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329415221) (lf 138001057775664) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 2080612377) (lf 783720897659125804) (lf 9445795893325266255886) (lf 2080612377)) (node (lf 1153027620231151800) (lf 7527172387765978988572) (lf 9002983994349209714758) (lf 1153027620231151800)) (node (lf 16980353237) (lf 116561923440716) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099733975230) (lf 1098997064119549979) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221601413) (lf 3211577) (lf 7969732104954111623176) (lf 13221601413)) (node (lf 59926672416805) (lf 13690830915) (lf 8707745990788493377558) (lf 59926672416805)) (node (lf 1663115) (lf 9372080983420424912926) (lf 1663115) (lf 1663115)) (node (lf 7449927719) (lf 882790748511567884) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222795) (lf 3285391) (lf 9445831918823750402056) (lf 11745222795)) (node (lf 31339772698647) (lf 9297870665461944008728) (lf 9445561719338782097446) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 7822320302841473335342) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826572574767) (lf 85222217875478) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1677910025) (lf 774704902311346204) (lf 7305586271203111387150) (lf 1677910025)) (node (lf 4362575917) (lf 8264852999531353325596) (lf 8781532985775163473976) (lf 4362575917)) (node (lf 119311441666201) (lf 8855446061760190873654) (lf 119311441666201) (lf 119311441666201)) (node (lf 1103514964915290292) (lf 135250333057072) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 794649) (lf 11544059948) (lf 101158828245012) (lf 794649)) (node (lf 97926681079912863791333380) (lf 8855401011470265925660) (lf 8781713147352444665944) (lf 97926681079912863791333380)) (node (lf 1827031) (lf 9298239993616737894484) (lf 1827031) (lf 1827031)) (node (lf 141304359002305) (lf 1130537662727225452) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 891787497708060680) (lf 13355786375)) (node (lf 1433647) (lf 14362632278) (lf 9445840933719586553878) (lf 1433647)) (node (lf 15906611405) (lf 7084369473998944649260) (lf 15906611405) (lf 15906611405)) (node (lf 1621357445551800420) (lf 1130538755796418572) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1543675923) (lf 3187075) (lf 7969732107153134878732) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 8855220865286147522584) (lf 8707908129171172032550) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 131953073193006) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926084202605) (lf 137999715532836) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 101715094462601) (lf 10940022812) (lf 882783596853985294) (lf 101715094462601)) (node (lf 12684992669) (lf 9371720694350722990108) (lf 9003056044246666379320) (lf 12684992669)) (node (lf 104576584825608356753915930) (lf 9371864829330008408128) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 891820488761327684) (lf 1024123) (lf 1024123))) (node (node (lf 11611185285) (lf 1080971125033140276) (lf 1044942872669356052) (lf 11611185285)) (node (lf 12027664485213765386246) (lf 8264916051025648255006) (lf 9076897092324469669996) (lf 12027664485213765386246)) (node (lf 1153045214564942040) (lf 139654083887216) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293443) (lf 7969624018563054534664) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 675614712372822024) (lf 1138821)) (node (lf 8486322024707295297670) (lf 954870336271843392) (lf 1099008059235991572) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 100066161770526) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 891797947497889800) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3211609) (lf 9002893888271801679880) (lf 13624254603)) (node (lf 7583703087) (lf 1144046259834699888) (lf 9002893903664964468772) (lf 7583703087)) (node (lf 16040648847) (lf 8265105209906579554348) (lf 16040648847) (lf 16040648847)) (node (lf 68727060930661) (lf 1071941932995690510) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 84023517438318590189256710) (lf 711652308504789016) (lf 8707691942095406694412) (lf 84023517438318590189256710)) (node (lf 106115288703129) (lf 7896107267041817853976) (lf 1153029265336860720) (lf 106115288703129)) (node (lf 135804653068487) (lf 117659824472116) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248952553) (lf 1130511269750145062) (lf 17248952553) (lf 17248952553))) (node (node (lf 120956816408716) (lf 1008893184392585246) (lf 7969885230639977381902) (lf 120956816408716)) (node (lf 17114325175) (lf 8264961085922410414108) (lf 8707908145663846449220) (lf 17114325175)) (node (lf 6510321693) (lf 8265096218100487585864) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345000124) (lf 1062958374113345606) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409359877) (lf 3375405) (lf 6789077433839769534472) (lf 1409359877)) (node (lf 127555698196616) (lf 13423370312) (lf 1062931982679670806) (lf 127555698196616)) (node (lf 128107668906181) (lf 8265105202209998159902) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 1153059502443986952) (lf 15906676901) (lf 15906676901))) (node (node (lf 774704907278172292) (lf 3309923) (lf 8707908112678497615880) (lf 774704907278172292)) (node (lf 64325255864341) (lf 8855139800492854706200) (lf 9445804912619148918820) (lf 64325255864341)) (node (lf 16309199059) (lf 7896026214343152943150) (lf 16309199059) (lf 16309199059)) (node (lf 139104127590605) (lf 138001997414420) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782145159) (lf 963853888912908312) (lf 8781713105571002810380) (lf 118209782145159)) (node (lf 1564843) (lf 9298167903037351002136) (lf 1153049056546455600) (lf 1564843)) (node (lf 53332287332377) (lf 7896107283534492270646) (lf 53332287332377) (lf 53332287332377)) (node (lf 13724904574675183108148) (lf 138001997414448) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 253977) (lf 864785690951942188) (lf 9445840929321540042766) (lf 253977)) (node (lf 140750441906360) (lf 7822338307344378200092) (lf 9076843028238220197958) (lf 140750441906360)) (node (lf 16980353181) (lf 8855446073854818779212) (lf 16980353181) (lf 16980353181)) (node (lf 70927023841393) (lf 1153059507812696152) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1006706695) (lf 3522875) (lf 9002749773083725561864) (lf 1006706695)) (node (lf 90673421184014633310388236) (lf 1135019269370642508) (lf 8560181045397803286550) (lf 90673421184014633310388236)) (node (lf 12249124504285601153092) (lf 7822203208151649861676) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040927463) (lf 972862741059141644) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206178758790) (lf 3408241) (lf 882782497342128140) (lf 783713206178758790)) (node (lf 65424633159703) (lf 7379472332187444281368) (lf 8781532975879558823974) (lf 65424633159703)) (node (lf 121510599237829) (lf 8265060175009817395246) (lf 121510599237829) (lf 121510599237829)) (node (lf 140203907735787) (lf 1130512368188047382) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 48929945346057) (lf 810733699330375708) (lf 9445408583757311688718) (lf 48929945346057)) (node (lf 4094074909) (lf 9371657643955939688476) (lf 7969885253729721565240) (lf 4094074909)) (node (lf 123709622395033) (lf 131953610063926) (lf 123709622395033) (lf 123709622395033)) (node (lf 69826975031351) (lf 1130511270958104632) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 319523) (lf 1144008871808360492) (lf 127550328537108) (lf 319523)) (node (lf 112713432342661) (lf 123155772080156) (lf 9003083083436616695896) (lf 112713432342661)) (node (lf 1826975) (lf 123159664394326) (lf 1826975) (lf 1826975)) (node (lf 141304224686273) (lf 1130537662861443182) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11208417415) (lf 3375433) (lf 1071931485487235080) (lf 11208417415)) (node (lf 61026049777679) (lf 1144031961552699459) (lf 9445480653445977653284) (lf 61026049777679)) (node (lf 121509793800333) (lf 8265006130714777223212) (lf 121509793800333) (lf 121509793800333)) (node (lf 1621357445551784008) (lf 1130485979371716622) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 945853788618670227) (lf 3416479) (lf 7969741114352389636108) (lf 945853788618670227)) (node (lf 1515577) (lf 8264952076524132401176) (lf 9445831935316424818726) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 139649654702126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926084202545) (lf 891802896575283236) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 101165338640520) (lf 1135014318951071772) (lf 1098956382188994574) (lf 101165338640520)) (node (lf 1564735) (lf 7527055294175667142684) (lf 9445795916415010439224) (lf 1564735)) (node (lf 2056413) (lf 8855401031261475225664) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 1044942876092203076) (lf 2089211) (lf 2089211))) (node (node (lf 99517413499013) (lf 1135006070465912884) (lf 1153029265336860692) (lf 99517413499013)) (node (lf 14430052551) (lf 6715398556030482104350) (lf 9445840982098098176110) (lf 14430052551)) (node (lf 106994141370981130044981282) (lf 698136016694919176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 9076428662987640897544) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 828737101985120264) (lf 1138823)) (node (lf 12416508041) (lf 12886237248) (lf 738672805482364950) (lf 12416508041)) (node (lf 119310502125765) (lf 8855301933377975222302) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258149) (lf 1044920334828765192) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3440987) (lf 8560181037701221892104) (lf 1155085)) (node (lf 11216124835161333678124) (lf 17046986878) (lf 9002902910864219226148) (lf 11216124835161333678124)) (node (lf 1974477) (lf 9298167914032467279916) (lf 1974477) (lf 1974477)) (node (lf 62129722466349) (lf 1153059502846640142) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118207768879251) (lf 810731500307120152) (lf 8707745985290935238668) (lf 118207768879251)) (node (lf 516157) (lf 7896125281440327368728) (lf 1098987168514752560) (lf 516157)) (node (lf 9076798002144061571222) (lf 9371954894725486215220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 111830139851395719213236274) (lf 1062940781927301158) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 2080563215) (lf 10940039198) (lf 8560262105793049591822) (lf 2080563215)) (node (lf 1581121) (lf 7379562406379015110684) (lf 9445795923012080205892) (lf 1581121)) (node (lf 8389369933) (lf 123158724870216) (lf 8389369933) (lf 8389369933)) (node (lf 70927023792239) (lf 1130537660177088582) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 8781325793804024987656) (lf 4630618117)) (node (lf 11611234443) (lf 954875276826345539) (lf 7231952421693516349462) (lf 11611234443)) (node (lf 14564270217) (lf 8855446048566051340318) (lf 14564270217) (lf 14564270217)) (node (lf 9003074085041038983332) (lf 738675560435449868) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046286980775231620) (lf 3260777) (lf 8781713103371979554824) (lf 7527046286980775231620)) (node (lf 134702591025317) (lf 6346391613663047041048) (lf 891803990382477350) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 7379562416274619760686) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368016167084) (lf 130852286480404) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7896026202252887867526) (lf 10939990040) (lf 9445804899425009385484) (lf 7896026202252887867526)) (node (lf 1466523) (lf 138548666662936) (lf 1153052355081388080) (lf 1466523)) (node (lf 12691792317210438565912) (lf 112162400469046) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 139104664576181) (lf 138004279394352) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 794655) (lf 918828892922937388) (lf 1062931982679457812) (lf 794655)) (node (lf 680003) (lf 112160655638556) (lf 9076870049835984470086) (lf 680003)) (node (lf 8523620447) (lf 131955086458956) (lf 8523620447) (lf 8523620447)) (node (lf 70927023743041) (lf 1130537662458789992) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 7231871349203642138632) (lf 2617368583)) (node (lf 130303739125901) (lf 1080980466318344259) (lf 9076770944255903072278) (lf 130303739125901)) (node (lf 100344827939107644646129676) (lf 7379508371979579588652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577847527) (lf 1062934733606715404) (lf 16577847527) (lf 16577847527))) (node (node (lf 122889) (lf 3195253) (lf 1098955282677137420) (lf 122889)) (node (lf 135802102669479) (lf 94568200896536) (lf 8560181054193896308774) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 9298113871936450363438) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203907735727) (lf 1130533258909286422) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5972893717) (lf 900805692213452828) (lf 9002749776382260445198) (lf 5972893717)) (node (lf 8389107741) (lf 7379472334386467536924) (lf 9076689898154307928120) (lf 8389107741)) (node (lf 1008925627905540248) (lf 8265042170506912530496) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140204310323383) (lf 1062950677531951160) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1466531) (lf 1008901984982138926) (lf 140746078683156) (lf 1466531)) (node (lf 8412670172896167502018) (lf 9298239962830412316700) (lf 9445840970003470270552) (lf 8412670172896167502018)) (node (lf 8657838169) (lf 139652339056726) (lf 8657838169) (lf 8657838169)) (node (lf 1157564759124345024) (lf 1153055655428358260) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 1122313) (lf 3375437) (lf 7231952413996934955016) (lf 1122313)) (node (lf 131403384938639) (lf 15033720928) (lf 972867685371478052) (lf 131403384938639)) (node (lf 1958091) (lf 7527172396562072010796) (lf 1958091) (lf 1958091)) (node (lf 15638241481) (lf 1130494775464869902) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801155093) (lf 3539325) (lf 882782497342357516) (lf 46732801155093)) (node (lf 35737953542169) (lf 7822239225953552613400) (lf 972878680487821360) (lf 35737953542169)) (node (lf 103367511432038389123694614) (lf 100067638165556) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 70926084153393) (lf 1062939682415673380) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 972878684850667656) (lf 878296495940796446) (lf 7305739393590442262542) (lf 972878684850667656)) (node (lf 8523358271) (lf 8855220867485170778140) (lf 7969885260326791331908) (lf 8523358271)) (node (lf 2056415) (lf 8855446067257749012544) (lf 2056415) (lf 2056415)) (node (lf 70926889558125) (lf 1071964473856475204) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 30239724199943) (lf 900827140072210486) (lf 1098987168514752532) (lf 30239724199943)) (node (lf 14430036103) (lf 8264925058224903012382) (lf 14430036103) (lf 14430036103)) (node (lf 1876163) (lf 698140414741495816) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 6051171642093026263048) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 1044909887320129544) (lf 1204363)) (node (lf 15637880997) (lf 1144019866924638272) (lf 7969741119849947774998) (lf 15637880997)) (node (lf 15638012103) (lf 109961766567966) (lf 15638012103) (lf 15638012103)) (node (lf 7852564517) (lf 1071941932593037320) (lf 7852564517) (lf 7852564517))) (node (node (lf 5167751181) (lf 3375457) (lf 9076689871766028861448) (lf 5167751181)) (node (lf 16308936883) (lf 1144052856904466556) (lf 8781623046772594769956) (lf 16308936883)) (node (lf 15101173961) (lf 138550008840236) (lf 15101173961) (lf 15101173961)) (node (lf 139104396091627) (lf 91269867290644) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 100615582834823) (lf 878307490654584856) (lf 8707754992490189996044) (lf 100615582834823)) (node (lf 516139) (lf 8265096191712208519192) (lf 1062968266563715120) (lf 516139)) (node (lf 1777753) (lf 139650057355316) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 1130537658029604902) (lf 16577880243) (lf 16577880243))) (node (node (lf 999886538786652302) (lf 1135014319085289502) (lf 9076770939857856561166) (lf 999886538786652302)) (node (lf 8657575985) (lf 8855301932278463594524) (lf 9445840959008353992772) (lf 8657575985)) (node (lf 15101305037) (lf 138551887888456) (lf 15101305037) (lf 15101305037)) (node (lf 115457101795695841518534718) (lf 1130531064315183192) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 738665108900970504) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 1008918479804039244) (lf 9445561710542689075222) (lf 8633859947400709554314)) (node (lf 1663051) (lf 9298239963929923944478) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 85221546786828) (lf 7047274567) (lf 7047274567))) (node (node (lf 3154370575) (lf 3244397) (lf 9003083039456151584776) (lf 3154370575)) (node (lf 1098979476296319140) (lf 7526983234382605828120) (lf 1107976775717486630) (lf 1098979476296319140)) (node (lf 64327403610133) (lf 8855301942174068244526) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298240007367613317292) (lf 140747891277844) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1677910037) (lf 1143997876692082712) (lf 1062927584632930318) (lf 1677910037)) (node (lf 2056347) (lf 7084261378811794538524) (lf 7305793459875714990136) (lf 2056347)) (node (lf 123709622509781) (lf 8855401025763917086774) (lf 123709622509781) (lf 123709622509781)) (node (lf 134705544077493) (lf 138004547862576) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 532509) (lf 963864884029186092) (lf 1153011673150554132) (lf 532509)) (node (lf 1728707) (lf 8855392004271011168284) (lf 8707908156658962727000) (lf 1728707)) (node (lf 15101321431) (lf 9298122900026426048596) (lf 15101321431) (lf 15101321431)) (node (lf 70926889394241) (lf 1071986464089030764) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 9002758780282980319240) (lf 4765048839)) (node (lf 1062944631225090188) (lf 1135023662652096579) (lf 9076861016248450646038) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 8855247897879028072492) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781927) (lf 1098955282677194764) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288440841) (lf 3252619) (lf 8707538819708075819020) (lf 3288440841)) (node (lf 135802505322663) (lf 7084333434206809341976) (lf 8781623047872106397734) (lf 135802505322663)) (node (lf 1098999269653364932) (lf 8855446057362144362542) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114718383) (lf 1153006726825377814) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410057) (lf 954848888547205148) (lf 7231871352502177021966) (lf 3825410057)) (node (lf 16980123837) (lf 8264916049926136627228) (lf 8781623057767711047736) (lf 16980123837)) (node (lf 761883) (lf 8265060184905422045248) (lf 761883) (lf 761883)) (node (lf 1144050111280234678) (lf 1130537659237564472) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10773348923200854310916) (lf 13087653934) (lf 1062950674377408532) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 9372080982320913285148) (lf 9445831971600308535400) (lf 8412670172895966150788)) (node (lf 15101305049) (lf 138553498501216) (lf 15101305049) (lf 15101305049)) (node (lf 1157563658807279808) (lf 630578715964833800) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 110511187370119) (lf 3490125) (lf 8707691939896383438856) (lf 110511187370119)) (node (lf 1071961176664260750) (lf 1135030259721961539) (lf 1098968476816900132) (lf 1071961176664260750)) (node (lf 1630351) (lf 7822338316140471222316) (lf 1630351) (lf 1630351)) (node (lf 16040960235) (lf 882790748645785614) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237015) (lf 3441023) (lf 1062926485121531916) (lf 1237015)) (node (lf 1405158271937314840) (lf 7379562404179991855128) (lf 1153022668266995760) (lf 1405158271937314840)) (node (lf 122610110881991) (lf 109963242962996) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419363565) (lf 1098968479434702884) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1286299) (lf 864777994370547742) (lf 9002839848374808018958) (lf 1286299)) (node (lf 8523341871) (lf 7822230220953321111580) (lf 9076689904751377694788) (lf 8523341871)) (node (lf 1728667) (lf 131954281152576) (lf 1728667) (lf 1728667)) (node (lf 114852565098911132447113276) (lf 1130538759554515012) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10847144907794593103878) (lf 12214362166) (lf 1062968266563715092) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 7084360459103108497438) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 747682759421771784) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 7231763262812585050120) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 548871) (lf 3375389) (lf 9002650693891923230728) (lf 548871)) (node (lf 12282290311) (lf 918839882200670272) (lf 1062977062656868372) (lf 12282290311)) (node (lf 57729259986953) (lf 7084369466302363254814) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 1130504670667014152) (lf 1990851) (lf 1990851))) (node (node (lf 900803497552822404) (lf 3359063) (lf 8560172030501967134728) (lf 900803497552822404)) (node (lf 62125695688749) (lf 16107724912) (lf 9445561718239270469668) (lf 62125695688749)) (node (lf 13624729743) (lf 8855392013067104190508) (lf 13624729743) (lf 13624729743)) (node (lf 1941613) (lf 1130531059349127182) (lf 1941613) (lf 1941613))) (node (node (lf 47830836371475) (lf 734172511369134104) (lf 7231952416195958210572) (lf 47830836371475)) (node (lf 106115288719513) (lf 9298023787849274884120) (lf 1071964470836232240) (lf 106115288719513)) (node (lf 135804116164807) (lf 9298077846437966217268) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303419347177) (lf 137999849750566) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1946329101) (lf 954849988058832926) (lf 8707745986390446866446) (lf 1946329101)) (node (lf 17114341567) (lf 7527091322972686172188) (lf 9002983993249698086980) (lf 17114341567)) (node (lf 6510321749) (lf 9372081002112122585152) (lf 6510321749) (lf 6510321749)) (node (lf 141304224653501) (lf 1130522267014070342) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 1152996279987634184) (lf 7158066364012550996100)) (node (lf 127554490237064) (lf 1080973874818842696) (lf 891795194289455126) (lf 127554490237064)) (node (lf 14564270277) (lf 8855392005370522796062) (lf 14564270277) (lf 14564270277)) (node (lf 15638241445) (lf 1107970729612066824) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093893) (lf 3514795) (lf 9002983960264349253640) (lf 112710479093893)) (node (lf 29140480991253) (lf 7379400274593406222360) (lf 9445777891021384646692) (lf 29140480991253)) (node (lf 5839167571) (lf 7084369475098456277038) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091597) (lf 107756703146004) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100615985488007) (lf 954852741401444376) (lf 8707908114877520871436) (lf 100615985488007)) (node (lf 1548443) (lf 9298122867041077215256) (lf 1062977062656868400) (lf 1548443)) (node (lf 53332287348761) (lf 8855301946572114755638) (lf 53332287348761) (lf 53332287348761)) (node (lf 64329148440629) (lf 107762541953072) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 253981) (lf 878297596391964716) (lf 9445804900524521013262) (lf 253981)) (node (lf 1153027620231151800) (lf 109961632350236) (lf 9076770970644182138950) (lf 1153027620231151800)) (node (lf 14832803997) (lf 9298113888429124780108) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099197104318) (lf 1130537661385048152) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221798021) (lf 3277113) (lf 8560027915313891016712) (lf 13221798021)) (node (lf 59926672416781) (lf 13691805772) (lf 9076680872263355498518) (lf 59926672416781)) (node (lf 15772246155) (lf 6641611587432091074604) (lf 15772246155) (lf 15772246155)) (node (lf 7986798663) (lf 1130511268005314572) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911367) (lf 3309935) (lf 9445840926023005159432) (lf 96217938911367)) (node (lf 65424767508519) (lf 9371657641756916432920) (lf 7305793449980110340134) (lf 65424767508519)) (node (lf 119311307530437) (lf 109962840309806) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438291503) (lf 137998776008726) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3825410071) (lf 878296495806578716) (lf 7969669057857863204878) (lf 3825410071)) (node (lf 4362575901) (lf 8855148809891132719132) (lf 9002893914660080746552) (lf 4362575901)) (node (lf 123709622493385) (lf 123157516910646) (lf 123709622493385) (lf 123709622493385)) (node (lf 9298262528114529304756) (lf 138005219033136) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6510092313) (lf 11543273516) (lf 107756703318036) (lf 6510092313)) (node (lf 97926681115941660810297348) (lf 117658213859356) (lf 9003074076237361938520) (lf 97926681115941660810297348)) (node (lf 17114587351) (lf 138552693194836) (lf 17114587351) (lf 17114587351)) (node (lf 141304358904033) (lf 1108015261108060268) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 10134610055) (lf 3260743) (lf 972852292208689160) (lf 10134610055)) (node (lf 26941189316623) (lf 14362001475) (lf 747687701318516772) (lf 26941189316623)) (node (lf 14832738445) (lf 7896026213243641315372) (lf 14832738445) (lf 14832738445)) (node (lf 13282160193960349040712) (lf 1153059502712422412) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013723795) (lf 3219847) (lf 8707601870102859120652) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 95667712540696) (lf 9076861025044543668262) (lf 9076626847213796245654)) (node (lf 65426915254295) (lf 9298239972726016966702) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856946225) (lf 828752501791981604) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 119307280507017) (lf 10469531676) (lf 891790796242944014) (lf 119307280507017)) (node (lf 16980091053) (lf 6715398554930970476572) (lf 9445777902016500924472) (lf 16980091053)) (node (lf 1827037) (lf 116561118134336) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 1130512371275055172) (lf 1040507) (lf 1040507))) (node (node (lf 15369347237) (lf 12080930868) (lf 1062957271447273492) (lf 15369347237)) (node (lf 12027736542807803314182) (lf 8855211861385427648542) (lf 9445831973799331790956) (lf 12027736542807803314182)) (node (lf 843877) (lf 139654889193596) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 8559919828922833928200) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 738665108095533064) (lf 1204357)) (node (lf 12416508069) (lf 1008913531800387648) (lf 1108015258624950292) (lf 12416508069)) (node (lf 57730333745161) (lf 7527136360068471586846) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 1130512367248523272) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3277145) (lf 9076680864566774104072) (lf 11476787339)) (node (lf 4362477613) (lf 16912769148) (lf 9445615761434799013924) (lf 4362477613)) (node (lf 1071978770662473870) (lf 117659287601196) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722662989) (lf 1130534357884059662) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 84023517546404981246148614) (lf 878288798956634136) (lf 7305793435686459179020) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 109961363914776) (lf 972886377069330480) (lf 12416622745)) (node (lf 135804116066455) (lf 8855446060660679245876) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153054011731837160) (lf 1130512369261789222) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 120958896808090) (lf 1008913529518686238) (lf 8560181040999756775438) (lf 120958896808090)) (node (lf 12819226783) (lf 100066027552796) (lf 9076843027138708570180) (lf 12819226783)) (node (lf 6241820749) (lf 116561655005256) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513899808129212) (lf 1130533262130511942) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 7305586267904576503816) (lf 2483101701)) (node (lf 3154485291) (lf 1135017070347386952) (lf 1098960780235505686) (lf 3154485291)) (node (lf 119310502109321) (lf 8855401012569777553438) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 698136016963354636) (lf 16443547845) (lf 16443547845))) (node (node (lf 918820095354028164) (lf 3342691) (lf 9003056017858387312648) (lf 918820095354028164)) (node (lf 64324987297813) (lf 85772107743256) (lf 9445840941416167948324) (lf 64324987297813)) (node (lf 14295916691) (lf 8264961095818015064110) (lf 14295916691) (lf 14295916691)) (node (lf 139104127590573) (lf 127553751547924) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6715326495144419672198) (lf 1008889885857701912) (lf 9003074034455920082956) (lf 6715326495144419672198)) (node (lf 1564827) (lf 131951596797976) (lf 1099008059235991600) (lf 1564827)) (node (lf 48933972287513) (lf 8265042165009354391606) (lf 48933972287513) (lf 48933972287513)) (node (lf 112434676543674628493180980) (lf 118757658394672) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 4362330137) (lf 878307491996762156) (lf 82466593488916) (lf 4362330137)) (node (lf 565315) (lf 7896125283639350624284) (lf 9445777909713082318918) (lf 565315)) (node (lf 9298167940976408625308) (lf 123158993305676) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023841377) (lf 1062977065811017832) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 9076536749378697986056) (lf 1543577607)) (node (lf 90673421238059478307651596) (lf 1144026463994478659) (lf 9445624760937472376854) (lf 90673421238059478307651596)) (node (lf 12249052438445024641036) (lf 8264925065921484406828) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577798375) (lf 1130522263121756172) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739465) (lf 3457393) (lf 891789696731086860) (lf 1006739465)) (node (lf 93696104730989123407855638) (lf 7527046284777389129752) (lf 9002893904764476096550) (lf 93696104730989123407855638)) (node (lf 134705007239381) (lf 8265096203806836424750) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175194347) (lf 1130522263792844822) (lf 16175194347) (lf 16175194347))) (node (node (lf 48932092846103) (lf 864776894858919964) (lf 738668407435853838) (lf 48932092846103)) (node (lf 8389107765) (lf 6420241642551826022428) (lf 8560181064089500958776) (lf 8389107765)) (node (lf 1008925627905638600) (lf 138550679928886) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 13798732086116386390070) (lf 1130512370469748792) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1351843) (lf 819750794189783086) (lf 129749620228116) (lf 1351843)) (node (lf 117111478853765) (lf 9298167905236374257692) (lf 9076870059731589120088) (lf 117111478853765)) (node (lf 17114587295) (lf 131955757547606) (lf 17114587295) (lf 17114587295)) (node (lf 141304224555201) (lf 1130538762373087342) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13355901063) (lf 3408201) (lf 1098953083654111240) (lf 13355901063)) (node (lf 91277957943850287122169894) (lf 1080987066810892384) (lf 828752495148138532) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 8855301941074556616748) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145191) (lf 738675560569667598) (lf 16175145191) (lf 16175145191))) (node (node (lf 29139004465171) (lf 3441021) (lf 8707610877302113878028) (lf 29139004465171)) (node (lf 35737953558581) (lf 98966247473176) (lf 9445840942515679576102) (lf 35737953558581)) (node (lf 103366625961301253300994070) (lf 7084369478396991160372) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 70926084186217) (lf 1130512369127571492) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 118757524684936) (lf 1144000075715338268) (lf 1107963581577953294) (lf 118757524684936)) (node (lf 4362592311) (lf 7822203199355556839452) (lf 9445804923614265196600) (lf 4362592311)) (node (lf 1810587) (lf 117660629778496) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 1130531062973005892) (lf 2056435) (lf 2056435))) (node (node (lf 125906229502117) (lf 1144013269854871604) (lf 972886377069330452) (lf 125906229502117)) (node (lf 127008023060679) (lf 7084333437505344225310) (lf 9445840985396633059444) (lf 127008023060679)) (node (lf 1892581) (lf 1130481580922486792) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 9445363544462503018504) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 882780298318872584) (lf 1204359)) (node (lf 15637880999) (lf 12885450816) (lf 7969732112650693017622) (lf 15637880999)) (node (lf 128106595147973) (lf 105563719991326) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 1130531058946473992) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957888523) (lf 3473755) (lf 8707754990291166740488) (lf 24740957888523)) (node (lf 3691421747) (lf 17046683715) (lf 9445624768634053771300) (lf 3691421747)) (node (lf 1843401) (lf 9371954890327439704108) (lf 1843401) (lf 1843401)) (node (lf 68726792233005) (lf 85222217662484) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 87421443301511) (lf 819744752580083736) (lf 9076680866765797359628) (lf 87421443301511)) (node (lf 499755) (lf 8265060162915189489688) (lf 1107994367903711280) (lf 499755)) (node (lf 9076770979996205891734) (lf 131953475846196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896691) (lf 1130533259983028262) (lf 16577896691) (lf 16577896691))) (node (node (lf 86441664369572064459407374) (lf 10603749406) (lf 8707836058382994440206) (lf 86441664369572064459407374)) (node (lf 4362543153) (lf 7527136358968959959068) (lf 9076870048736472842308) (lf 4362543153)) (node (lf 6241755165) (lf 9298167929425630068808) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634747966) (lf 1130538759688732742) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2483200005) (lf 3457327) (lf 9076473698983914684424) (lf 2483200005)) (node (lf 15772000427) (lf 963882476215304259) (lf 7305739397988488773654) (lf 15772000427)) (node (lf 15638012041) (lf 123155906297886) (lf 15638012041) (lf 15638012041)) (node (lf 1892455) (lf 1130493675819008012) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453707908) (lf 3309929) (lf 9003074032256896827400) (lf 918828892453707908)) (node (lf 846777897163571364) (lf 6420178589958019465240) (lf 972868784883105830) (lf 846777897163571364)) (node (lf 1744981) (lf 7527136368864564609070) (lf 1744981) (lf 1744981)) (node (lf 8855504637150434525356) (lf 134150821412884) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7896026205551489900678) (lf 10201096216) (lf 9076897039547911536652) (lf 7896026205551489900678)) (node (lf 2056371) (lf 139648178307096) (lf 1108019656671526960) (lf 2056371)) (node (lf 12691760790363645214744) (lf 8265096208204882935862) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 139104664461525) (lf 129749620228123) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6510092319) (lf 918841537910636588) (lf 1153003976569045012) (lf 6510092319)) (node (lf 1614019) (lf 9298077833243826683932) (lf 9445804931310846591046) (lf 1614019)) (node (lf 8523604055) (lf 138552156323916) (lf 8523604055) (lf 8523604055)) (node (lf 70927023611969) (lf 1130538761970434152) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 7305658325498614562824) (lf 4764852231)) (node (lf 130303739076749) (lf 14228414548) (lf 9445705825730765193238) (lf 130303739076749)) (node (lf 12249124504285601103884) (lf 7527082324569524437036) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040911047) (lf 1130533258238197772) (lf 16040911047) (lf 16040911047))) (node (node (lf 3288457225) (lf 3277173) (lf 1152998479010889740) (lf 3288457225)) (node (lf 135802102669463) (lf 9297933715856727310360) (lf 9445624769733565399078) (lf 135802102669463)) (node (lf 990910679573217476) (lf 9371900848231422787630) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 17114718443) (lf 1130534358420930582) (lf 17114718443) (lf 17114718443))) (node (node (lf 31337759285257) (lf 900827138327379996) (lf 9445471634152094990350) (lf 31337759285257)) (node (lf 12953559221) (lf 7527046286976412385308) (lf 9445624779629170049080) (lf 12953559221)) (node (lf 1008925627771322520) (lf 109964048269376) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 140204310192311) (lf 1130533261190987832) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351717) (lf 1080971124630487086) (lf 882806686598234132) (lf 1351717)) (node (lf 7822338331541218279556) (lf 9372026939125384740892) (lf 8781713156148537688168) (lf 7822338331541218279556)) (node (lf 12987084341976450695256) (lf 131956428636256) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1157564759124213952) (lf 1153059509691744372) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 4899151881) (lf 3391821) (lf 7305739390291907379208) (lf 4899151881)) (node (lf 855780147877691534) (lf 15033172035) (lf 1044925280483147812) (lf 855780147877691534)) (node (lf 1663119) (lf 7896107278036934131756) (lf 1663119) (lf 1663119)) (node (lf 16175145161) (lf 85221681004558) (lf 16175145161) (lf 16175145161))) (node (node (lf 29139004465157) (lf 3359103) (lf 891789696731316236) (lf 29139004465157)) (node (lf 1405158271937331252) (lf 7896026202248525037592) (lf 1062950674377408560) (lf 1405158271937331252)) (node (lf 119311441748167) (lf 8265006135112823734324) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577380161132323242032) (lf 1130533259848810532) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 118759605084296) (lf 878297595452440606) (lf 7969822180245194080270) (lf 118759605084296)) (node (lf 4228309039) (lf 95667980976156) (lf 8560181070686570725444) (lf 4228309039)) (node (lf 1826971) (lf 123158187999296) (lf 1826971) (lf 1826971)) (node (lf 114852675792889672658419772) (lf 1130534361507938372) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 56628540203047) (lf 963877534855512118) (lf 1107994367903711252) (lf 56628540203047)) (node (lf 127008023044231) (lf 8855220868584682405918) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876131) (lf 1130485978969063432) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 6124958618387998687240) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335435) (lf 3326245) (lf 1062924286098046984) (lf 1335435)) (node (lf 15637717129) (lf 918844288233209928) (lf 9076545764274534137878) (lf 15637717129)) (node (lf 13490512009) (lf 8265060166213724373022) (lf 13490512009) (lf 13490512009)) (node (lf 6778560549) (lf 1130534357481406472) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217805837) (lf 3408225) (lf 9445624753240890982408) (lf 42334217805837)) (node (lf 12282388627) (lf 5829873772398985314328) (lf 9002983975657512042532) (lf 12282388627)) (node (lf 16174915785) (lf 139649520484396) (lf 16174915785) (lf 16174915785)) (node (lf 132507057873069) (lf 137999849668628) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118207768879239) (lf 900809545872900120) (lf 9076689873965052117004) (lf 118207768879239)) (node (lf 94905178124558540946620442) (lf 116558433779736) (lf 1071975465952673840) (lf 94905178124558540946620442)) (node (lf 53332287348821) (lf 7379562420672666271798) (lf 53332287348821) (lf 53332287348821)) (node (lf 16309182643) (lf 1130538757541249062) (lf 16309182643) (lf 16309182643))) (node (node (lf 999903581552459926) (lf 1144001175226966046) (lf 9445705821332718682126) (lf 999903581552459926)) (node (lf 96718788228421268288241712) (lf 105563585773596) (lf 8560262136579375169606) (lf 96718788228421268288241712)) (node (lf 16980386013) (lf 139651399532616) (lf 16980386013) (lf 16980386013)) (node (lf 141304358953199) (lf 1062968269717995608) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 6789140484234552836104) (lf 11074084997)) (node (lf 1417261) (lf 1080976071694614604) (lf 7305793441184017317910) (lf 1417261)) (node (lf 1679563) (lf 9372026940224896368670) (lf 1679563) (lf 1679563)) (node (lf 7047274535) (lf 137998104920076) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961448981879698046982) (lf 3309933) (lf 9076870015751124008968) (lf 9961448981879698046982)) (node (lf 1098981675319574692) (lf 8264852997332330070040) (lf 1153012772662280230) (lf 1098981675319574692)) (node (lf 64327135043605) (lf 105564793733166) (lf 64327135043605) (lf 64327135043605)) (node (lf 1957999) (lf 140754333728788) (lf 1957999) (lf 1957999))) (node (node (lf 13745439023113) (lf 711654507528044572) (lf 1098956382188765198) (lf 13745439023113)) (node (lf 9224227824150015983770) (lf 7526983236581629083676) (lf 7969876246530466807864) (lf 9224227824150015983770)) (node (lf 119311441764505) (lf 117659958689846) (lf 119311441764505) (lf 119311441764505)) (node (lf 1135041812513980628) (lf 130852286480432) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 794653) (lf 1008913530458210348) (lf 91262686642196) (lf 794653)) (node (lf 1613893) (lf 116558702215196) (lf 8781695132953935151192) (lf 1613893)) (node (lf 1843423) (lf 8855446078252865290324) (lf 1843423) (lf 1843423)) (node (lf 70926084087873) (lf 1130534364192292972) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 9445480638052814864392) (lf 9597689991)) (node (lf 1062952877763674252) (lf 1008923970718318659) (lf 9445795897723312766998) (lf 1062952877763674252)) (node (lf 14832738501) (lf 98967589650476) (lf 14832738501) (lf 14832738501)) (node (lf 15503777959) (lf 1098963530625744908) (lf 15503777959) (lf 15503777959))) (node (node (lf 401421) (lf 3277175) (lf 9076473701182937939980) (lf 401421)) (node (lf 135801968320663) (lf 7379481339386699038744) (lf 9002983976757023670310) (lf 135801968320663)) (node (lf 1098999269854716100) (lf 123156980039726) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9372026984762366017710) (lf 1153059503383511062) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5972893705) (lf 963856087936163868) (lf 7969741115451901263886) (lf 5972893705)) (node (lf 12685058221) (lf 8855211860285916020764) (lf 9002983986652628320312) (lf 12685058221)) (node (lf 778315) (lf 8855355995265201438784) (lf 778315) (lf 778315)) (node (lf 1112522164304265398) (lf 1130538758749208632) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10773348927598900822020) (lf 864790088998453300) (lf 1153022668266995732) (lf 10773348927598900822020)) (node (lf 1630279) (lf 6420241643651337650206) (lf 9445840978799563292776) (lf 1630279)) (node (lf 141302345474265) (lf 139653010145376) (lf 141302345474265) (lf 141302345474265)) (node (lf 3187075) (lf 5534653800828964536328) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10268778629) (lf 3375445) (lf 9002839845076273135624) (lf 10268778629)) (node (lf 1071961176664227982) (lf 1135030264486920288) (lf 1107975676205858852) (lf 1071961176664227982)) (node (lf 1958111) (lf 7896125292435443646508) (lf 1958111) (lf 1958111)) (node (lf 15906726091) (lf 1130512367651176462) (lf 15906726091) (lf 15906726091))) (node (node (lf 17044108140563) (lf 3473791) (lf 1071933684510490636) (lf 17044108140563)) (node (lf 106115288719541) (lf 7527136356769936703512) (lf 891820483057057840) (lf 106115288719541)) (node (lf 122610110881943) (lf 7822338320538517733428) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175194349) (lf 1130537657895387172) (lf 16175194349) (lf 16175194349))) (node (node (lf 1302683) (lf 878307491057238046) (lf 9445561706144642564110) (lf 1302683)) (node (lf 8523341855) (lf 8264952078723155656732) (lf 9445624786226239815748) (lf 8523341855)) (node (lf 2056395) (lf 9298239982621621616704) (lf 2056395) (lf 2056395)) (node (lf 141304224719085) (lf 1153029265336860699) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10847144912192639614982) (lf 13087719478) (lf 1071975465952673812) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 7896017198347805163550) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 1130494775062216712) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 7305550239107557474312) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 9076437670186895654920) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 918841539252813888) (lf 1108013059601661972) (lf 15503646887)) (node (lf 57730333745221) (lf 8264961087021922041886) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990819) (lf 882790748243132424) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3408215) (lf 8707745983091911983112) (lf 1006739467)) (node (lf 4362477615) (lf 1135039058432458864) (lf 7305793448880598712356) (lf 4362477615)) (node (lf 16040681615) (lf 116559775957036) (lf 16040681615) (lf 16040681615)) (node (lf 62129722712141) (lf 1062934733740933134) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 47832447049751) (lf 702645109250031640) (lf 7305739392490930634764) (lf 47832447049751)) (node (lf 12416639129) (lf 9371810764144247308312) (lf 1098986069003108400) (lf 12416639129)) (node (lf 118211661586583) (lf 8265096207105371308084) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175177961) (lf 1130504672680280102) (lf 16175177961) (lf 16175177961))) (node (node (lf 85837127663780156267462668) (lf 954870333990141982) (lf 9076680867865308987406) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 7822239228152575868956) (lf 9076770969544670511172) (lf 12819292335)) (node (lf 6510321741) (lf 7896125307828606435400) (lf 6510321741) (lf 6510321741)) (node (lf 141304224522429) (lf 1044943975603830854) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1089541) (lf 3309863) (lf 6124994647185017716744) (lf 1089541)) (node (lf 1044936279761125512) (lf 13423108168) (lf 972859988790083606) (lf 1044936279761125512)) (node (lf 15638012101) (lf 116558836432926) (lf 15638012101) (lf 15638012101)) (node (lf 16443613413) (lf 1130538755527983112) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835717) (lf 3162467) (lf 9076770936559321677832) (lf 112711552835717)) (node (lf 31339638464533) (lf 7895909108658213191704) (lf 9076861023945032040484) (lf 31339638464533)) (node (lf 7718232147) (lf 7379517380278345973806) (lf 7718232147) (lf 7718232147)) (node (lf 139104396091565) (lf 107762541953044) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118208171532423) (lf 954846689523949592) (lf 9076842996352382992396) (lf 118208171532423)) (node (lf 2056381) (lf 8855446045267516456984) (lf 1099005860212703280) (lf 2056381)) (node (lf 48934106505241) (lf 105565330604086) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727329169461) (lf 138001863180336) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 4362330141) (lf 810742501865848876) (lf 9076897040647423164430) (lf 4362330141)) (node (lf 140750441922748) (lf 9298059818845317169180) (lf 9445705852119044259910) (lf 140750441922748)) (node (lf 16980353229) (lf 9371900864724097204300) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 1130538760896692312) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 882795696314450053) (lf 3359035) (lf 8707601867903835865096) (lf 882795696314450053)) (node (lf 59926403915789) (lf 1135019267223158860) (lf 9445615753738217619478) (lf 59926403915789)) (node (lf 1679437) (lf 7084333445201925619756) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 891797947766325260) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671480967) (lf 3342703) (lf 8707502790911056789516) (lf 10671480967)) (node (lf 65424767508503) (lf 6420241640352802766872) (lf 7969876236634862157862) (lf 65424767508503)) (node (lf 134704738771155) (lf 7822338317239982850094) (lf 134704738771155) (lf 134704738771155)) (node (lf 13503521126143666995246) (lf 1130504671606538262) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5972893719) (lf 783715955829489692) (lf 8707538820807587446798) (lf 5972893719)) (node (lf 8389140541) (lf 86871887822876) (lf 9076680890955053170744) (lf 8389140541)) (node (lf 123709622493337) (lf 9298167919530025418806) (lf 123709622493337) (lf 123709622493337)) (node (lf 1135041811574325428) (lf 140747891277872) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 794689) (lf 13087637548) (lf 108856349163540) (lf 794689)) (node (lf 97926681115943859833552900) (lf 9298122869240100470812) (lf 9076861052532334362712) (lf 97926681115943859833552900)) (node (lf 14967038111) (lf 139652204838996) (lf 14967038111) (lf 14967038111)) (node (lf 141304358904001) (lf 1130538762238869612) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 1044909887320358920) (lf 11208351879)) (node (lf 61026184060967) (lf 14362894422) (lf 7231871364596804927524) (lf 61026184060967)) (node (lf 15906480269) (lf 8264961094718503436332) (lf 15906480269) (lf 15906480269)) (node (lf 1621353597059760200) (lf 85221680775182) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14161207443) (lf 3375485) (lf 9002749775282748817420) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 9297942723055982067736) (lf 9445795906519405789222) (lf 9076653869361651826838)) (node (lf 65426781003847) (lf 9372026949020989390894) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926084202601) (lf 882795697320525860) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 119309428007063) (lf 13087506460) (lf 972855590743572494) (lf 119309428007063)) (node (lf 16980091037) (lf 7084333436405832597532) (lf 9003074058645175894072) (lf 16980091037)) (node (lf 1810643) (lf 9298113881832055013440) (lf 1810643) (lf 1810643)) (node (lf 1007731) (lf 972885282054144068) (lf 1007731) (lf 1007731))) (node (node (lf 12148056197) (lf 12080144436) (lf 1098986069003108372) (lf 12148056197)) (node (lf 98531217821732469624815622) (lf 94568603549726) (lf 9445840980998586548332) (lf 98531217821732469624815622)) (node (lf 942181) (lf 698134917183275016) (lf 942181) (lf 942181)) (node (lf 3449251) (lf 8707493781512778776584) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 747672307484491784) (lf 1335429)) (node (lf 11208532105) (lf 1080969471201927232) (lf 1108019656671526932) (lf 11208532105)) (node (lf 12101460469257547055112) (lf 7822284265248361283614) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7852597349) (lf 972862740790706184) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3359067) (lf 9445615746041636225032) (lf 13624270987)) (node (lf 7583703085) (lf 16912449603) (lf 7969885242734605287460) (lf 7583703085)) (node (lf 1679561) (lf 8855446056262632734764) (lf 1679561) (lf 1679561)) (node (lf 68727060930637) (lf 1130537656418992142) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 87421443301523) (lf 774708756306296856) (lf 7969876222341210996748) (lf 87421443301523)) (node (lf 12953526425) (lf 9298059816646293913624) (lf 1044943972181000240) (lf 12953526425)) (node (lf 9076798002144061571270) (lf 123157382692916) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1990771) (lf 1130522264866586662) (lf 1990771) (lf 1990771))) (node (node (lf 990895282651873420) (lf 1080950779504255006) (lf 9076689875064563744782) (lf 990895282651873420)) (node (lf 17114325167) (lf 9297978754052024352796) (lf 9445777908613570691140) (lf 17114325167)) (node (lf 8389369941) (lf 8855401035659521736776) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 1130534361642156102) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 7969669054559328321544) (lf 4630585349)) (node (lf 3154468875) (lf 1144024264971190339) (lf 1107967979624464406) (lf 3154468875)) (node (lf 128106595131529) (lf 117658348077086) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 85221546557452) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891447050372) (lf 3178857) (lf 9076842994153359736840) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 9297861658262689251352) (lf 828753594659766310) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 8855256906177794457646) (lf 16309215443) (lf 16309215443)) (node (lf 139104127393965) (lf 138004279394324) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7895918115861830975622) (lf 1008913529116033048) (lf 9076861010750892507148) (lf 7895918115861830975622)) (node (lf 2056383) (lf 9298239960631389061144) (lf 1108015258624950320) (lf 2056383)) (node (lf 53332287234073) (lf 109963377180726) (lf 53332287234073) (lf 53332287234073)) (node (lf 13724936101521842143284) (lf 138003205521456) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 6509813785) (lf 900814494413422636) (lf 828744798566531092) (lf 6509813785)) (node (lf 581699) (lf 8265060165114212745244) (lf 9076861042636729712710) (lf 581699)) (node (lf 1826911) (lf 9298167931624653324364) (lf 1826911) (lf 1826911)) (node (lf 70927023841345) (lf 1130533264412213352) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 9445471630853560107016) (lf 2617319431)) (node (lf 90673421238059478307602444) (lf 963886881576763476) (lf 8560262110191096102934) (lf 90673421238059478307602444)) (node (lf 12249124496039062568972) (lf 8855220876281263800364) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15638257863) (lf 1044920335097200652) (lf 15638257863) (lf 15638257863))) (node (node (lf 122893) (lf 3482023) (lf 972854491231715340) (lf 122893)) (node (lf 93696104730988573316399126) (lf 8264916047727113371672) (lf 9445615762534310641702) (lf 93696104730988573316399126)) (node (lf 134704738771141) (lf 8855392014166615818286) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194343) (lf 1130531059885998102) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677893641) (lf 878307490923020316) (lf 6789140487533087719438) (lf 1677893641)) (node (lf 4094009373) (lf 6715389547731715719196) (lf 8707755016679445807160) (lf 4094009373)) (node (lf 1008925627905638552) (lf 139650191573046) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 13798700558169410289718) (lf 1130522266074546232) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1368227) (lf 900827139535339566) (lf 134148203610132) (lf 1368227)) (node (lf 125908377247941) (lf 9371954881531346681884) (lf 9445804941206451241048) (lf 125908377247941)) (node (lf 1843297) (lf 9372026971011221946454) (lf 1843297) (lf 1843297)) (node (lf 141303419248833) (lf 1153059509289091182) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13356032135) (lf 3424585) (lf 1107960283043069960) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 1080987068958376032) (lf 882795691481890852) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 105564659515436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257865) (lf 1130493675953225742) (lf 15638257865) (lf 15638257865))) (node (node (lf 29139004497941) (lf 3473789) (lf 9445480640251838119948) (lf 29139004497941)) (node (lf 31339772813337) (lf 9297969744653746339864) (lf 882806686598234160) (lf 31339772813337)) (node (lf 103367511432038939215151126) (lf 7896026217641687826484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722695729) (lf 1130522264732368932) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118759605084310) (lf 774708756708950046) (lf 1152999578522746894) (lf 118759605084310)) (node (lf 4362592303) (lf 7895990175650529263644) (lf 9445831945212029468728) (lf 4362592303)) (node (lf 1827027) (lf 9298122889031309770816) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 1062957274601717828) (lf 2056427) (lf 2056427))) (node (node (lf 8412526040113556504708) (lf 864791194952532022) (lf 1044943972181000212) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 7527055295275178770462) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 85221278121992) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 639585915219591176) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 891787497707831304) (lf 1335431)) (node (lf 15637733513) (lf 13087801408) (lf 747680004737122326) (lf 15637733513)) (node (lf 110514274869385) (lf 9298023791147809767454) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 1062934733338279944) (lf 7315693605) (lf 7315693605))) (node (node (lf 3020136461) (lf 3490139) (lf 8781541966586139164680) (lf 3020136461)) (node (lf 12282405043) (lf 17047249022) (lf 8560262117887677497380) (lf 12282405043)) (node (lf 1974473) (lf 131952938975276) (lf 1974473) (lf 1974473)) (node (lf 110016824881924623630630956) (lf 137998775795732) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 100615985504407) (lf 819738699561877528) (lf 7969885229540465754124) (lf 100615985504407)) (node (lf 499739) (lf 112160387203096) (lf 1153030364848504880) (lf 499739)) (node (lf 9076798002144061472918) (lf 9298239976024551850036) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662547) (lf 1071947981182058534) (lf 16443662547) (lf 16443662547))) (node (node (lf 105014031999119) (lf 13087522846) (lf 8781623034677966864398) (lf 105014031999119)) (node (lf 70922862534705) (lf 7822284264148849655836) (lf 9445804930211334963268) (lf 70922862534705)) (node (lf 8389369885) (lf 9371954905720602493000) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634616894) (lf 1153059506604736582) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630683653) (lf 3178801) (lf 9445408580458776805384) (lf 4630683653)) (node (lf 11745452171) (lf 1008918477656555596) (lf 7969822184643240591382) (lf 11745452171)) (node (lf 128107668906121) (lf 9298167906335885885470) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944167) (lf 747682759690207244) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3342697) (lf 9076861008551869251592) (lf 1171471)) (node (lf 9002857885867424759972) (lf 6641539518842936737816) (lf 1062940778772693030) (lf 9002857885867424759972)) (node (lf 64327403610181) (lf 7822284274044454305838) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298240007368015970476) (lf 138005084798996) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7896026205551422750854) (lf 13087473688) (lf 9445831921022773657612) (lf 7896026205551422750854)) (node (lf 1400987) (lf 9372080980121890029592) (lf 1153055653616320560) (lf 1400987)) (node (lf 12691792317210438467608) (lf 116560447045686) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 139104664461493) (lf 129752774836272) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 237593) (lf 954857684640227372) (lf 90163174998036) (lf 237593)) (node (lf 1630403) (lf 7896161312436369653788) (lf 9445831952908610863174) (lf 1630403)) (node (lf 6376054815) (lf 139651667968076) (lf 6376054815) (lf 6376054815)) (node (lf 70926889525345) (lf 1153049058358591592) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 7969741112153366380552) (lf 2617434119)) (node (lf 846771849111306380) (lf 14227767363) (lf 9076843001849941131286) (lf 846771849111306380)) (node (lf 13758980293) (lf 7822230229749414133804) (lf 13758980293) (lf 13758980293)) (node (lf 16040911015) (lf 1071941932861472780) (lf 16040911015) (lf 16040911015))) (node (node (lf 401423) (lf 3342709) (lf 7305586270103599759372) (lf 401423)) (node (lf 135801968418983) (lf 9371720692151699734552) (lf 8560262118987189125158) (lf 135801968418983)) (node (lf 1098999269854716114) (lf 8265105211006091182126) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 17114718439) (lf 1130537656955863062) (lf 17114718439) (lf 17114718439))) (node (node (lf 48929945329673) (lf 918820090991370268) (lf 747675606690611214) (lf 48929945329673)) (node (lf 12953559213) (lf 7822194192156302082076) (lf 8560262128882793775160) (lf 12953559213)) (node (lf 778333) (lf 9371846814931498893376) (lf 778333) (lf 778333)) (node (lf 1144050111280365782) (lf 1130534360702631992) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10773132750418740527108) (lf 11678277678) (lf 891813885987192852) (lf 10773132750418740527108)) (node (lf 8412634141899923931268) (lf 138548935098396) (lf 9003074085033454960744) (lf 8412634141899923931268)) (node (lf 15101321433) (lf 9298240000213807661152) (lf 15101321433) (lf 15101321433)) (node (lf 9482770506746634698944) (lf 1153056754939986038) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 9740205143286557491204) (lf 3440973) (lf 7969822176946659196936) (lf 9740205143286557491204)) (node (lf 1071961176664260774) (lf 15033983072) (lf 1062939679261065252) (lf 1071961176664260774)) (node (lf 1827015) (lf 8265042159511796252716) (lf 1827015) (lf 1827015)) (node (lf 1080992019110461640) (lf 137998239137806) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46732801187861) (lf 3383707) (lf 972854491231944716) (lf 46732801187861)) (node (lf 1405154423445291032) (lf 8264961083723387158552) (lf 1098979471933243440) (lf 1405154423445291032)) (node (lf 135804250415315) (lf 105565196386356) (lf 135804250415315) (lf 135804250415315)) (node (lf 13577380161132188991536) (lf 1071946881670430756) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 237595) (lf 810734798842003486) (lf 8707691943194918322190) (lf 237595)) (node (lf 4228309023) (lf 9297942725255005323292) (lf 8707755023276515573828) (lf 4228309023)) (node (lf 1728715) (lf 9298167925027583557696) (lf 1728715) (lf 1728715)) (node (lf 114852675792889672658288700) (lf 1098986069003108379) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10846928735012479320070) (lf 1080971125167358006) (lf 1153030364848504852) (lf 10846928735012479320070)) (node (lf 8486466154191170060422) (lf 95668115193886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 738675560167014408) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 639585917098639368) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597579) (lf 3162407) (lf 1071931485487005704) (lf 1597579)) (node (lf 15637880969) (lf 963880277192015939) (lf 9445480645749396258838) (lf 15637880969)) (node (lf 128107668906183) (lf 8855355976573503766558) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 1098953083653939208) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049483) (lf 3440993) (lf 8560262102494514708488) (lf 95118293049483)) (node (lf 16308953267) (lf 6346382606463792283672) (lf 9076770951952484466724) (lf 16308953267)) (node (lf 16175079629) (lf 7822230230848925761582) (lf 16175079629) (lf 16175079629)) (node (lf 139104127639757) (lf 10402267156) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782161559) (lf 900803493190197272) (lf 8560262104693537964044) (lf 118209782161559)) (node (lf 1564861) (lf 9298113859841822457880) (lf 1098997064119550000) (lf 1564861)) (node (lf 48934106603593) (lf 7527136373262611120182) (lf 48934106603593) (lf 48934106603593)) (node (lf 9224480056519836713138) (lf 1153059504457252902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 999903581552459918) (lf 1144021518340046878) (lf 8707908115977032499214) (lf 999903581552459918)) (node (lf 141300197728441) (lf 9298023790048298139676) (lf 8707836089169320017990) (lf 141300197728441)) (node (lf 15101304989) (lf 8265096220299510841420) (lf 15101304989) (lf 15101304989)) (node (lf 141304358887647) (lf 1130533263338471512) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 7231862342004387381256) (lf 13221568645)) (node (lf 59926403964965) (lf 1080976073842098252) (lf 7969876227838769135638) (lf 59926403964965)) (node (lf 13758980235) (lf 138549069316126) (lf 13758980235) (lf 13758980235)) (node (lf 7986864231) (lf 828747552983023628) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911371) (lf 3162479) (lf 9445804897225986129928) (lf 96217938911371)) (node (lf 1098981675520925860) (lf 8855148807692109463576) (lf 7969822193439333613606) (lf 1098981675520925860)) (node (lf 102762974726248130400632900) (lf 9298023799943902789678) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826572574827) (lf 738675561106538518) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 31337759301653) (lf 878288799225069596) (lf 675618012652552206) (lf 31337759301653)) (node (lf 1548349) (lf 7822131141761518780444) (lf 8560172056890246201400) (lf 1548349)) (node (lf 123709622509769) (lf 9298122883533751631926) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513980596) (lf 138004682096688) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6510092317) (lf 1080958479508570156) (lf 972868784883023892) (lf 6510092317)) (node (lf 46734412161093) (lf 9298113862040845713436) (lf 9076843038133824847960) (lf 46734412161093)) (node (lf 17114603743) (lf 123159530176596) (lf 17114603743) (lf 17114603743)) (node (lf 141304359002353) (lf 1099008059235991579) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 828737101985349640) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 1008923977362178134) (lf 9445804904922567524374) (lf 8707709974640019669132)) (node (lf 15906480325) (lf 9297969755648862617644) (lf 15906480325) (lf 15906480325)) (node (lf 9076870068535266164902) (lf 1107962482066153484) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 401417) (lf 3342711) (lf 738667307924226060) (lf 401417)) (node (lf 7010591510958326464662) (lf 7822203197156533583896) (lf 9076770953051996094502) (lf 7010591510958326464662)) (node (lf 1761367) (lf 9298167915131978907694) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 1130494776941264932) (lf 1974385) (lf 1974385))) (node (node (lf 5973155865) (lf 1008913529384468508) (lf 9445480641351349747726) (lf 5973155865)) (node (lf 12685058205) (lf 94568469331996) (lf 9076770962947600744504) (lf 12685058205)) (node (lf 778267) (lf 112163071557696) (lf 778267) (lf 778267)) (node (lf 1144050110474928310) (lf 1153022670079524920) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 88255274414894044026257412) (lf 954870335466537012) (lf 891820483057057812) (lf 88255274414894044026257412)) (node (lf 56630687899719) (lf 7084324430306089467934) (lf 9076870070726705397868) (lf 56630687899719)) (node (lf 17248821469) (lf 9372081019704308629600) (lf 17248821469) (lf 17248821469)) (node (lf 3195139) (lf 630578717843881992) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110511187370117) (lf 3391829) (lf 9445561702846107680776) (lf 110511187370117)) (node (lf 8781505959233624260750) (lf 1144037463741677664) (lf 1153011673150652452) (lf 8781505959233624260750)) (node (lf 1826959) (lf 8265060173910305767468) (lf 1826959) (lf 1826959)) (node (lf 15906726059) (lf 972862741193359374) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650343447) (lf 3506559) (lf 1098955282677366796) (lf 30238650343447)) (node (lf 12416639157) (lf 8265006119719660945432) (lf 972885277557686320) (lf 12416639157)) (node (lf 135804250415303) (lf 8265060178308352278580) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419363561) (lf 1130538757407031332) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269907) (lf 900809546275553310) (lf 7305793436785970806798) (lf 1269907)) (node (lf 12953575607) (lf 98966515908636) (lf 8560262135479863541828) (lf 12953575607)) (node (lf 1663131) (lf 9372026958916594040896) (lf 1663131) (lf 1663131)) (node (lf 141304224719069) (lf 1153029267149291588) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88859811120685952352403462) (lf 1144014369366499382) (lf 1098997064119549972) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 8264952079822667284510) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 85221278351368) (lf 1990891) (lf 1990891)) (node (lf 3162391) (lf 7969633025762309292040) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 1106053) (lf 3473693) (lf 9445372551661757775880) (lf 1106053)) (node (lf 15503515783) (lf 954868679756505152) (lf 1153049056546455572) (lf 15503515783)) (node (lf 48933166948361) (lf 8855256897381701435422) (lf 48933166948361) (lf 48933166948361)) (node (lf 8929278100447367282850) (lf 1130511267736879112) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3424599) (lf 8781532959386884407304) (lf 9597722763)) (node (lf 62126769446959) (lf 1135039060579942512) (lf 7969876235535350530084) (lf 62126769446959)) (node (lf 14966907023) (lf 9371900847131911159852) (lf 14966907023) (lf 14966907023)) (node (lf 68726792478797) (lf 1130533258372415502) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 84022336846697872777953286) (lf 878287699444989976) (lf 7969822179145682452492) (lf 84022336846697872777953286)) (node (lf 12953526453) (lf 7527172385566955733016) (lf 1107993268392067120) (lf 12953526453)) (node (lf 135804116164759) (lf 116560312827956) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248952557) (lf 882796796832153638) (lf 17248952557) (lf 17248952557))) (node (node (lf 103364630364300) (lf 963857187447791646) (lf 9445615749340171108366) (lf 103364630364300)) (node (lf 12819292319) (lf 7896026204447548293148) (lf 9445705851019532632132) (lf 12819292319)) (node (lf 8389402717) (lf 112163608428616) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 1130531063107223622) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 872488965) (lf 3326247) (lf 675614714117668872) (lf 872488965)) (node (lf 127555698213000) (lf 13422362691) (lf 1044917583901753366) (lf 127555698213000)) (node (lf 13490495625) (lf 9298113863140357341214) (lf 13490495625) (lf 13490495625)) (node (lf 15906676933) (lf 1153006725885853704) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552966797) (lf 3195235) (lf 9445705818034183798792) (lf 112711552966797)) (node (lf 64325255864357) (lf 8264843990133075312664) (lf 9445795905419894161444) (lf 64325255864357)) (node (lf 14430150867) (lf 7822239238048180518958) (lf 14430150867) (lf 14430150867)) (node (lf 132507057627309) (lf 138001863180308) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782210711) (lf 954870333587488792) (lf 9445777877827245113356) (lf 118209782210711)) (node (lf 1564851) (lf 123155503644696) (lf 1108013059601662000) (lf 1564851)) (node (lf 53332287332425) (lf 9298023804341949300790) (lf 53332287332425) (lf 53332287332425)) (node (lf 13724936101522781667380) (lf 108862053597232) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 6509813789) (lf 810742495423397932) (lf 9445831922122285285390) (lf 6509813789)) (node (lf 140750441922744) (lf 9371846795140289593372) (lf 8707908146763358076998) (lf 140750441922744)) (node (lf 14832738461) (lf 117661435084876) (lf 14832738461) (lf 14832738461)) (node (lf 2105473) (lf 1153040262265569368) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1105927) (lf 3391803) (lf 8781388844198808289288) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 1135019264605519939) (lf 7969885235038023893014) (lf 90673421238059478307651620)) (node (lf 59928551661581) (lf 7527055302971760164908) (lf 59928551661581) (lf 59928551661581)) (node (lf 6912794663) (lf 1130512367516958732) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745353871) (lf 3375473) (lf 675616911396077580) (lf 11745353871)) (node (lf 65424633258023) (lf 7084324427007554584600) (lf 8707745999584586399782) (lf 65424633258023)) (node (lf 134704470319301) (lf 7896125293534955274286) (lf 134704470319301) (lf 134704470319301)) (node (lf 13503584176538450182190) (lf 1130511268676403222) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 31337759301641) (lf 878297595318222876) (lf 9076473702282449567758) (lf 31337759301641)) (node (lf 4094074925) (lf 9297870667660967264284) (lf 9445615772429915291704) (lf 4094074925)) (node (lf 119311307448473) (lf 9371954895824997842998) (lf 119311307448473) (lf 119311307448473)) (node (lf 2023543) (lf 140754333728816) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 1135014320024813612) (lf 118753161773076) (lf 303139)) (node (lf 117111747322053) (lf 8855446047466539712540) (lf 9445795934007196483672) (lf 117111747322053)) (node (lf 2089183) (lf 9372081013107238862932) (lf 2089183) (lf 2089183)) (node (lf 141304358772929) (lf 1153059509154873452) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 1062924286098276360) (lf 13355835527)) (node (lf 61026184060943) (lf 1135024762163740739) (lf 7969741127546529169444) (lf 61026184060943)) (node (lf 130306960629957) (lf 7527136367765052981292) (lf 130306960629957) (lf 130306960629957)) (node (lf 1621357445551800392) (lf 698140415144149006) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 14161436819) (lf 3391869) (lf 9445471633052583362572) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 9371729699350954491928) (lf 9445804913718660546598) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 138550143057966) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856913457) (lf 1130511269615927332) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119309428007049) (lf 1134992876326379548) (lf 1062927584633159694) (lf 119309428007049)) (node (lf 9298023808193998979228) (lf 7379481341585722294300) (lf 9076861034940148318264) (lf 9298023808193998979228)) (node (lf 1810635) (lf 8265105220901695832128) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 1130522266879852612) (lf 2072827) (lf 2072827))) (node (node (lf 15369412773) (lf 13087703092) (lf 1107993268392067092) (lf 15369412773)) (node (lf 12027736550504384708614) (lf 9297933719155262193694) (lf 9445831974898843418734) (lf 12027736550504384708614)) (node (lf 942183) (lf 1130480481410842632) (lf 942183) (lf 942183)) (node (lf 3482023) (lf 9002641686692668473352) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 74770012078088) (lf 1597573)) (node (lf 15637733541) (lf 1080971125838446656) (lf 1153056753127964692) (lf 15637733541)) (node (lf 13490512069) (lf 8265006123018195828766) (lf 13490512069) (lf 13490512069)) (node (lf 7047258181) (lf 1130522262853320712) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 7969885227341442498568) (lf 7453250302387237781643)) (node (lf 7583834161) (lf 16913031292) (lf 8560181053094384680996) (lf 7583834161)) (node (lf 1843405) (lf 123156845821996) (lf 1843405) (lf 1843405)) (node (lf 68727060930605) (lf 1130538755930636302) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615582834835) (lf 774702703288090648) (lf 8560172032700990390284) (lf 100615582834835)) (node (lf 864792845495992472) (lf 7822338305145354944536) (lf 1062958370958917680) (lf 864792845495992472)) (node (lf 8191327264458147414166) (lf 9298167918430513791028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913395) (lf 1130531060959739942) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302559) (lf 1080971123556745246) (lf 9445624756539425865742) (lf 1302559)) (node (lf 17114325151) (lf 9371765730346996776988) (lf 9076861041537218084932) (lf 17114325151)) (node (lf 6241820701) (lf 117661166649416) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 1098987168514752539) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3506477) (lf 8707538817509052563464) (lf 2483134469)) (node (lf 11745468587) (lf 1144024269602144328) (lf 1153003976569258006) (lf 11745468587)) (node (lf 15638143177) (lf 9298122870339612098590) (lf 15638143177) (lf 15638143177)) (node (lf 15369543845) (lf 698140415009931276) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828892453707914) (lf 3211625) (lf 9445777875628221857800) (lf 918828892453707914)) (node (lf 134702322573477) (lf 9371648634557661675544) (lf 882796790993518630) (lf 134702322573477)) (node (lf 14430134419) (lf 100067235512366) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167116) (lf 129752774836244) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7896026205551489900690) (lf 1080947480969371672) (lf 9445795892225754628108) (lf 7896026205551489900690)) (node (lf 1466539) (lf 9372026936926361485336) (lf 1153051255569743920) (lf 1466539)) (node (lf 103971162662587912732344344) (lf 8265060179407863906358) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 139104664576213) (lf 127553751547952) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 532511) (lf 900827139401121836) (lf 972859988789870612) (lf 532511)) (node (lf 614467) (lf 8855355975473992138780) (lf 9445795924111591833670) (lf 614467)) (node (lf 6510338135) (lf 9371954907919625748556) (lf 6510338135) (lf 6510338135)) (node (lf 70927023743073) (lf 1130534363923857512) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 747672308155727880) (lf 4764803079)) (node (lf 95119232770189) (lf 1008922877850550356) (lf 8707836062781040951318) (lf 95119232770189)) (node (lf 12249124504285601153036) (lf 95669054717996) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15638257831) (lf 1130531059214909452) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288457229) (lf 3391859) (lf 1062926485121302540) (lf 3288457229)) (node (lf 101717107859607) (lf 8855211858086892765208) (lf 7969885243834116915238) (lf 101717107859607)) (node (lf 134705007206597) (lf 116559910174766) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114734831) (lf 1062934734277804054) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410069) (lf 900809546141335580) (lf 7969732108252646506510) (lf 3825410069)) (node (lf 8389107757) (lf 7084324429206577840156) (lf 9002902921859335503928) (lf 8389107757)) (node (lf 977398781112287384) (lf 7896107289032050409536) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 140204310421687) (lf 1130531062167699512) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1400995) (lf 918841538044854318) (lf 135247849455636) (lf 1400995)) (node (lf 117111747289221) (lf 131951865233436) (lf 9445831962804215513176) (lf 117111747289221)) (node (lf 6510338137) (lf 138552827412566) (lf 6510338137) (lf 6510338137)) (node (lf 1157564759124345056) (lf 1130538762775740532) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 7305658333200028598407) (lf 3457353) (lf 1152996279987863560) (lf 7305658333200028598407)) (node (lf 131403384971407) (lf 15033172003) (lf 891802890870849572) (lf 131403384971407)) (node (lf 1663175) (lf 9371810775139363586092) (lf 1663175) (lf 1663175)) (node (lf 16175145189) (lf 747682759824424974) (lf 16175145189) (lf 16175145189))) (node (node (lf 46731190542357) (lf 3506557) (lf 828739301008605196) (lf 46731190542357)) (node (lf 35737953558553) (lf 7084369463003828371480) (lf 891813885987192880) (lf 35737953558553)) (node (lf 103367511405016791359471638) (lf 8264961099116549947444) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 70926084186161) (lf 1130531060825522212) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 972878684850667656) (lf 774706001822973982) (lf 7231952417295469838350) (lf 972878684850667656)) (node (lf 4362592287) (lf 8264925057125391384604) (lf 9445840952411284226104) (lf 4362592287)) (node (lf 1827019) (lf 9371909865326282195008) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 1130533261996294212) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 900819985864613942) (lf 1062958370958917652) (lf 1368103)) (node (lf 15503909063) (lf 7895990176750040891422) (lf 15503909063) (lf 15503909063)) (node (lf 1990885) (lf 137997836255240) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 5534662808028219293704) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 972852292208459784) (lf 1597575)) (node (lf 12416491657) (lf 1135012667535679552) (lf 7305658333195195957270) (lf 12416491657)) (node (lf 14564270279) (lf 9371810767442782191646) (lf 14564270279) (lf 14564270279)) (node (lf 7852564549) (lf 1130533257969762312) (lf 7852564549) (lf 7852564549))) (node (node (lf 5167620109) (lf 3318163) (lf 9002902895471056437256) (lf 5167620109)) (node (lf 12148170899) (lf 1144052852273938499) (lf 8707836070477622345764) (lf 12148170899)) (node (lf 1974497) (lf 9298239971626505338924) (lf 1974497) (lf 1974497)) (node (lf 110016382146554406048989228) (lf 137999715434516) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118208171548823) (lf 864774695835664408) (lf 8560181039900245147660) (lf 118208171548823)) (node (lf 1007677) (lf 9298077831044803428376) (lf 1044953867785797680) (lf 1007677)) (node (lf 9076798001593970114710) (lf 138550545711156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880275) (lf 1130534359494672422) (lf 16577880275) (lf 16577880275))) (node (node (lf 855771350710796430) (lf 1134993975838007326) (lf 9002983963562884136974) (lf 855771350710796430)) (node (lf 8657575993) (lf 8265006121918684200988) (lf 9445831951809099235396) (lf 8657575993)) (node (lf 15101305045) (lf 131954818023496) (lf 15101305045) (lf 15101305045)) (node (lf 115457138711704186097745982) (lf 1044953871208480856) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4630814725) (lf 3211569) (lf 6125057697579801018376) (lf 4630814725)) (node (lf 15771984011) (lf 1008918473160097859) (lf 8560117995003019984918) (lf 15771984011)) (node (lf 8560262138234951729288) (lf 131951999451166) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986815079) (lf 1130494775330652172) (lf 7986815079) (lf 7986815079))) (node (node (lf 2080497675) (lf 3178861) (lf 9445795890026731372552) (lf 2080497675)) (node (lf 1098981675520925874) (lf 7084261376612771282968) (lf 1098969576328527910) (lf 1098981675520925874)) (node (lf 48933972254741) (lf 8265006131814288850990) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298226494919463764140) (lf 138005219033108) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253401) (lf 1134990677303123992) (lf 9445840928222028414988) (lf 1253401)) (node (lf 2056363) (lf 6346391615862070296604) (lf 1153056753127964720) (lf 2056363)) (node (lf 12691792317210304249880) (lf 8265105215404137693238) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 139104664330421) (lf 129750627352624) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6509797401) (lf 954870334929666092) (lf 1062939679260966932) (lf 6509797401)) (node (lf 1663171) (lf 8265096193911231774748) (lf 9445840960107865620550) (lf 1663171)) (node (lf 8523603999) (lf 117661971955796) (lf 8523603999) (lf 8523603999)) (node (lf 70926889525313) (lf 1153059508886437992) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 8707610875103090622472) (lf 4764917767)) (node (lf 1062952877763674276) (lf 14228676692) (lf 9445777883324803252246) (lf 1062952877763674276)) (node (lf 130305886871749) (lf 8264952087519248678956) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781959) (lf 1130534357749841932) (lf 16577781959) (lf 16577781959))) (node (node (lf 106505) (lf 3162487) (lf 7969669056758351577100) (lf 106505)) (node (lf 135801968418967) (lf 6715398552731947221016) (lf 8707836071577133973542) (lf 135801968418967)) (node (lf 1098997070630109380) (lf 117659421818926) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140203773452463) (lf 1130538756467507222) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 48932092846101) (lf 918841536836894748) (lf 6789149494732342476814) (lf 48932092846101)) (node (lf 12953559197) (lf 7895981168451274506268) (lf 8707836081472738623544) (lf 12953559197)) (node (lf 761931) (lf 7896125303430559924288) (lf 761931) (lf 761931)) (node (lf 1144050111280365750) (lf 1098979474550980664) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10773348927599370608674) (lf 11677491246) (lf 972878680487821332) (lf 10773348927599370608674)) (node (lf 8412670170696942895236) (lf 139648446742556) (lf 9076861061328427384936) (lf 8412670170696942895236)) (node (lf 17248821471) (lf 9372026976508780085344) (lf 17248821471) (lf 17248821471)) (node (lf 1157564758318907584) (lf 1153059509825962102) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 10268778631) (lf 3457357) (lf 8560117987306438590472) (lf 10268778631)) (node (lf 1071952929991475342) (lf 1135030262339436640) (lf 1071946878650023972) (lf 1071952929991475342)) (node (lf 1958087) (lf 109962706092076) (lf 1958087) (lf 1958087)) (node (lf 7449976939) (lf 1130504671069667342) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840614172431630340) (lf 3408255) (lf 1044912086343614476) (lf 83418980840614172431630340)) (node (lf 1405158271937331224) (lf 100065759117336) (lf 1107986671322202160) (lf 1405158271937331224)) (node (lf 119311441748119) (lf 8265042163909842763828) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107241) (lf 1130534359360454692) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 253979) (lf 819741998096760862) (lf 8781478919489890746382) (lf 253979)) (node (lf 8523341879) (lf 7527082315773431414812) (lf 9002902928456405270596) (lf 8523341879)) (node (lf 2056403) (lf 9371954901322555981888) (lf 2056403) (lf 2056403)) (node (lf 114852675792889672121417788) (lf 1130537660042870852) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10847144912193109418018) (lf 12215148598) (lf 1044953867785797652) (lf 10847144912193109418018)) (node (lf 1646665) (lf 9297942726354516951070) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 1130493675550572552) (lf 1990887) (lf 1990887)) (node (lf 3244303) (lf 6789041405042750504968) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 1098953083653881864) (lf 1335443)) (node (lf 101166211170440) (lf 963880284506996808) (lf 828744798566744086) (lf 101166211170440)) (node (lf 119310502125705) (lf 112160789856286) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 1098963530357309448) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093899) (lf 3473761) (lf 8707836055084459556872) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 6420169582758764707864) (lf 9445705833427346587684) (lf 8929043885775664726162)) (node (lf 16175079625) (lf 8264952088618760306734) (lf 16175079625) (lf 16175079625)) (node (lf 139104127639725) (lf 16844718100) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 100615985488019) (lf 900827138058944536) (lf 8707836057283482812428) (lf 100615985488019)) (node (lf 1548467) (lf 8265105198911463276568) (lf 1108004263508508720) (lf 1548467)) (node (lf 48934106603545) (lf 7822284278442500816950) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007157) (lf 101165472088112) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 783720904101576748) (lf 9076861011850404134926) (lf 8191210140077751713934)) (node (lf 106115624304824) (lf 9371810766343270563868) (lf 8781623065464292442182) (lf 106115624304824)) (node (lf 14832804045) (lf 8855392030659290234956) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106334) (lf 1130534362850115672) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074117765) (lf 3178809) (lf 7305649318299359805448) (lf 11074117765)) (node (lf 26941055082509) (lf 13691543628) (lf 8560172038198548529174) (lf 26941055082509)) (node (lf 1925323) (lf 139648580960286) (lf 1925323) (lf 1925323)) (node (lf 7449927751) (lf 1130504670935449612) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671480971) (lf 3244399) (lf 9076897037348888281096) (lf 10671480971)) (node (lf 1499191) (lf 86871619387416) (lf 8707691956389057855526) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 9371810776238875213870) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826572574823) (lf 1130494776001740822) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 48929945346069) (lf 774708756574732316) (lf 7231799294908138962958) (lf 48929945346069)) (node (lf 4362575925) (lf 7895918118056491204636) (lf 8707746009480191049784) (lf 4362575925)) (node (lf 123709622509721) (lf 9371909859828724056118) (lf 123709622509721) (lf 123709622509721)) (node (lf 1135041812513849524) (lf 138005084799024) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 532505) (lf 1080971124496269356) (lf 1062940778772611092) (lf 532505)) (node (lf 97926681115943860034904130) (lf 9371900838335818137628) (lf 9445777919608686968920) (lf 97926681115943860034904130)) (node (lf 15101321375) (lf 131955623329876) (lf 15101321375) (lf 15101321375)) (node (lf 141304359002337) (lf 1099008061853302892) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 882780298319101960) (lf 11208302727)) (node (lf 1062952877763625100) (lf 1080981565829988419) (lf 9076897045045469675542) (lf 1062952877763625100)) (node (lf 13758931085) (lf 9371756731943835041836) (lf 13758931085) (lf 13758931085)) (node (lf 1908841) (lf 1107970729880502284) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 3449251) (lf 6789140486433576091660) (lf 1204243)) (node (lf 9076653869361651925158) (lf 8264925054926368129048) (lf 9445705834526858215462) (lf 9076653869361651925158)) (node (lf 65426915254343) (lf 9371954891426951331886) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946281) (lf 90170355744804) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 48932092846089) (lf 1080949679992627228) (lf 828740400520232974) (lf 48932092846089)) (node (lf 16980091061) (lf 9297933718055750565916) (lf 9445705844422462865464) (lf 16980091061)) (node (lf 679963) (lf 9298077853035035983936) (lf 679963) (lf 679963)) (node (lf 9372058511608756486326) (lf 1153059505665212472) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12148121765) (lf 963869282075697204) (lf 972885277557686292) (lf 12148121765)) (node (lf 12027736550504451858498) (lf 7527046288075924013086) (lf 9445804952201567518828) (lf 12027736550504451858498)) (node (lf 17248821465) (lf 138554572243056) (lf 17248821465) (lf 17248821465)) (node (lf 3219847) (lf 6789032397843495747592) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13490004101) (lf 3424597) (lf 7305793433487435923464) (lf 13490004101)) (node (lf 35737416622125) (lf 16107462768) (lf 7969822192339821985828) (lf 35737416622125)) (node (lf 1958031) (lf 112161729380396) (lf 1958031) (lf 1958031)) (node (lf 16040943787) (lf 1130522263255973902) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830836387863) (lf 3539327) (lf 1107962482066325516) (lf 47830836387863)) (node (lf 101717107974297) (lf 8855301930079440338968) (lf 1044942872669356080) (lf 101717107974297)) (node (lf 119311441649815) (lf 8855355988668131672116) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175194345) (lf 1153059504323035172) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269899) (lf 900806791725080606) (lf 7969876223440722624526) (lf 1269899)) (node (lf 12953575599) (lf 9297969746852769595420) (lf 8707836088069808390212) (lf 12953575599)) (node (lf 9224371956932425629850) (lf 138551351017536) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719037) (lf 1153059506470518852) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282355879) (lf 900825483422752832) (lf 1108004263508508692) (lf 12282355879)) (node (lf 57730333745223) (lf 8855247890182446678046) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925315) (lf 137997836484616) (lf 1925315) (lf 1925315)) (node (lf 3277079) (lf 8707502788712033533960) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p38230 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4caa3c62b0e790676191831d0b7e0672aa2c0bf004508261c3838b0411550eaa18aff035e2af2aa1c1a9037e3042aa0c38505b954fe2f585ed0db554f60d88ab2a82309b43b19410a917522c17c552d909622d2415d52d105554ee33287db8fb622b20ecc1c7005e09140ec55398e26546aa9bc087019154d62e0857eaa67021c0565531838a54be0e08b008ebb1da43b387d28eb31d642fb875caa5b23a447b542b82f650ac2bf552baa562c940d88abcaa5706a40e08c30aa530734a8ac6590411542ea8a81c12a15529ea5381b51552068c55e552786fe51a2a92d5231556068c55f5523835206d45a2419b8b92066aa8fd51f2a4307040df8d72aa3f2c040e28b26aa3b0c8419483a490a723fc424c31b10a62122165c2cb107b23e446f883caa3719443cd8756aa330704a8bc1bb15555456a8581a9186551861c59460aa271d5c3aa82db0a1d5446169850eaa1f542ca86c1a9037e304aa85cabf03622c9aa84cab72a0f06d40df8b9a956f2aac0dc8b00831b05e40c64aa1954206fc0d781b915352a86a838aa103462adaa83c1a9036a2ce257ecafd2a0b0714a81c1bb17355406a5294ff979206d459354fd810e02aaa7dc17f02f202aa468c8e311a153e6242857ea9ef073c1188022a9eb0b0c0fd54f386fe0e7aa78c7ed0fb71f6c42f83e2a9df005430354ed8c8e0f8e1d683e2a9d70eb402c83e4a9d3013402c90968e5718640ee872b11a7205c46088d2a9cf0a5419d54e5839a195430354e381ca13dc25854e1864615faa5ac05b2969537e47187eea9bb198c0fc94dba82622b2a6cc8e11069535e42f88e10fd953561178272a9a712f4475887f91be21faa03c761280d53461d9842b299f00f41eb54cd8c0e1dac38b857ea9970db41cd43c187560f02a64c02f006e4322a63c3ad07bd531640894c391c2217aa60c1c703b11dce3b08772a35b01740414e93829a05040ac91ac9be33a4c6f881391bd93a4e0a681411d2552fe3b0834b0ee51c563b587150afd52f615286110066076aa5dc60f080a1992a5cc2f5296f2074470883ea96b08bc04580c8a9671cdc3c440b38b960e3c3d140af815e00240595417870e505aa58c7690b861d4c3d047338e661cbc30354ab869e1a4c3bb478b82f6066a2abc769070616f43e387a10ca20d642cd878b0cf20ea2229c5bd29551136226855708a552be2c185270ba552b62c8868d280d52ae3b487c729530e0c3d154a7955206a45a154a58382528e0dd81b11535375e6eb8d771ae21ea46ba4dd7a946375c3d68dd4a9471ec43db8ddc95fb528c55381b915f9528e0da81bf172d52862d2878a8fbf10fc3b685c70da61e8c194868087531d9c3c4878b0e26189430343a787520c741d347dd800a1f7c3ee549fa8062262a4ec38d0f49526e31083d0a9331b9c31a8666a92f18440ec481b876a206aa4ac11d1615133e27e83f4898f131c267857ea9270b4c3ad547b899215fa001c003000251eaa48c29d0675523e4098840a91b0d7c1b181eca7f34fe45d8809916b91e963b487a4a91722c4421c8c1108552161d99484a9130ecc0e580430045521e253857ea90b0f6424683d6a907167c2bf5481a90219923fcc8e30ff122f647088bc9d1711bc23a85050afd3a267458e890afd520640988aea8ff18bc02183d490b7225c42d481391c6204aa3ec7130eb5206e27f841707e91f8e3f1881a811f05fc047547b8c1e1994a2383c2a8f3025c04c8b5aa8ef22c4445c8c1111551d623c847704f151ce3b482090caa19643d25471839a0822a37c36128cd51b623c8f26a8d717f439e5469845e09e2a33c5a3031551962cf84d2a8c70c34a1d54618b9205ec063819ca8a305e4a28545f8ed2171c36c87a2a8bb073432d8208a8b70d5c1d2545986b20e9237ac60f0c261bd2a2bc5a309b5513e0bc944e8ff723043fd48b991b222e2a2ac7130e75514e3b3878a910f238c42b48599172236442c488391ea220a3f2c7e5110d51160bc9444a8a3169ca27c3570319513642d88971031512e2d2846c9013169c40454458b525112a24c0030002183c1e08665288f215c47188aea88b0d940c654438cf21ac2465c8cb0de551061178274a87f192c33a543d8c3e1cf42fb8674a84317ac3ab47e98fd223ba479c6510ead232e47988f5118d1f9e3f388ca869b0d34a10543b86aa0e7aa1cc30d073d50de18493fea86b028c0c65433839e074419d5431864209d2356c76706c61ab43c6541986d65062402c8e9100950bea0e839aa85b077c1ad8254a85703940cd483991d220e2a14c3b7077215faa13c4a309d9509605281e904b95016a0286f4a8471a3c12554218b2a1a3c3bb541f845e0d6c19d541d91ce213aa0dc35d03152a8e0df81b91545506614982caa82f05ec08a819aa82b2044a09c8e11039214647f839b0fd71fac42848a58fb622942f45411a8221e5a08cc077023205c2a08c8fb10672334419540f84da231c418c8f5106150360bd819ca817129c26a540983ca0892a03c6f30eee501646488e791d2239a405c8f51015203e47e88a3101d500e47a88f2a8030c1c9ffc353073d4ff61ad8256a7f717a445688e1114920260bc80a706c206323f4c7e910114fe604a809718fd4fde1b293f58b52062a9f9c5fd0bea05ec0cd811727e304543ad418b82f2062a9f7c08102e54fb634083350afd) (ReplayFast.packedGroup 6 0x237c436471191d21c423f0c8e90fc10c6e474831a90e723a4439488d91ea223241dc8f51075224e46088da8e23233c38845e9915617a2448c8a90bd115864488560911f224c2b0488d911a1582423c8950ac11f8644785608637211c18d40058fc20012ac4c77b0c4a5622af2c1792bc955be035956eab630164ad842e5876a0b9216cc40105b108260e68208aaa3072caa841d98c2a0762a71c3b929c5556e3b4955aa9db0164a7654c980665322a50c767294150ee1bf943aa9531da4a54548d83965232a4dc3b32935206e035881a81d305f4074471d8ed61c7211cc1cf04711e7e3b4879e8f431da43d047a38ed21e8a0c3c179030d06260bc818883db072c0f643d387660f4a1ecc3b307b11a063b686808f131d9c3c447878ece1e1a1fac3b507e90a7e0e8829e89630ee4258419982f606620cfc17b033d065e0bd81968f1b1d9c3c643d587660f521e8c3b307a158262e39608ac03195cb0054b1871252c2059c76901655176036945ca8ff0ecca3f46ad8b4a1ab2b1ac45f07a90f7e31c83ad2b1e0f7ab16c4a70a195706086802284bf1014ae041fb8c760724b1681fa84b30964190825eab031014ac056338dce1982af7c0352b01573e20f83b509fa0b92470c6790d5d217e31395ce903b072431c83ad2aaa22b4470881d10be57bc0fd48279096209ab18c5650a19200638784e705922002b10c6512c4153760e482650dce5372a67c639299d58be31c87daab8300d4a5d94472b012006085874d2b822002a45d48b0cc158b6a6d8664ac575634331419b839a08140ff819a90fb23a443e55818756183cac0562989be363ab0dc3ad2c35589e38a857f01ca12c20cdd5370412066ab12c1c904d207e21e1c3ab0785588e3068664abbb07240fd55c7839218ecaee55a78392571c13495a6a9e318e4a7856218f361d52a8ac069039a0b6ca8a561f8c720f8ab0ec02902aa01d2b0dc4e107c9562e0e4958aac3318ecad74089811215fab0bc60f0c6a1b9c33156158c1a5552b09c67b0afd58463c88de0ac1f1dc46ef560da88e5552b05c6250cf21dec357552daa5a1fd2b04c6d92939581e3768662ab9b537c03a45098a125732b02c8270bd2212c455441d80d61072b01c4870afd58061da806b0a160fd2ab2c0552ac952dea5b82f6a97310ec2bf48d9858652e442b48bf91b222faaffc2430c26111caec55fd809e04ec0709562ab4b0594ad255638592139cab195b0abf3191c02c81c904ca57e2afdc4cd0a9d57e633b81f92bef1b14413884b118957d61548aea91ab209c394884b11a957ce40e88e1107e56de0a195b6908b23d4422831aab771934add55f187061f141d255af839256baaf7c10107c957b63898754abd7187433c86f70d6557a615484bb01ed0f861d683e0ab470b04ad844db80b2568cad844d789ae159426d54f580b253d2ad1d5a3104d579e1aa825487af0ecc1eb55e58b460622af1c5750ade1432a6cd4d9103957861908272abbf0df416e831f073d1ff647087fcabbb0b040fd55db8aea1432ae7c3b30082573aad2c50105a604baa7ad5a12b2a215a471d5a500e9215e0e494f48a6f215c25b88e3111214daaecc6770d2d575e38c833aabab13743ac419b833654daab6c0e10215107632683b5083a55b2ae9c4ab0afd57462fc85fb004555ee1d682c92af656c4acad59510c9573e23583d488d311a422c857eab771884add55cd8a0615faae5c50102615666acc885e899f0ed4325841d099d572631f86c4ab8f18fc1f155c591c6215cac255c3809e0f8a16cc04f2b410b5616a82d90675570642588dc914f238c45385e891af238446b55bf83920134a7ac64529e956f633c86b2ab77104c33a55b9875600b41e155b787260bdaac3d5870d5d537ea6f8856ab6b00b4ac255b38392191416481faab63072432381faab5f098c0fc55ad875a072432381fb07ca56ae15f95a989ba1d6aad3c8652b2a07e2ad2c7f52b47212c43394ecab430eb432184df07c9567e1c785cb0f1522d645a8826ab3b0b0415494b92acd566e00380170c5613341eb559991c21fb403a5561910e2182a67d4cf104d041e0e481430582041cab081faab2f1d643ad865108a5565644b8824ab2719443cd951b0bfa1b6aac8c60b0cc913ee27d84f789ee15faac7c6652b1b530c456558b84ca07e2ac4c6b12b0f17f439d55858756185c25a83c2a99f212c43383e28a2b0ed420a94ce8a27144c2b68514ab07129c2885581896e0f0aabfc62b099a5342abec2c92acd22d642588b50cc104261d683e502121ffc4314b0982921384584557b8c86139c1f25579aaaa013c459957780ea1fce44b87f285cb195c03083f485c70b8c19382e4aaeb00e4a9954bd838e52f2ab9c73b05321ae2ab3c1c92acd55c6098800b01051fde46c87f6aadf180c2fb956d89fe0fd2ab5c00b000e04aaab4c0070259559e31d805503f555960e480e1027a0b040fd95638216558641187ff91821ffa15ec1e505730af418f82b8aabf17041f4850caabb168c26a555b8b8e1b3c3cf545f871a517a3a2c4250c4219d2099c345067e0d0462e412f8266004c097473f8e4a2eea35cc7450bde1cfa35ac6b90bda1ad2aacc7610b220264a5586930496555e476882d919a20b2aaac6390cc9554e115826caaa318bc0f6554f8cf21b6aaa6c0870151552e389873caa93)) (q (ReplayFast.packedGroup 6 0x37c0b1932d0106009401d8039254a44b411f94c11022504ca6195b1057e53749f2c4dd07cd4f7602a82c12bb91ffe996848725c6037c31d93e5275a107c3ff965f0cc222b4a0996192b8e467c02a848924b24f740b184ff04ca07dc15f94dcacbf037c307860d2ca34e3cabf93e0ab8f18ecb0c81f9233e0994b4553e5890e4b8c31d932d01be0164ae3938f2afe10ac9f0860d2d2e5a9402d9413233e22b433086dd0de24f942ef84a108be033c89655c7890e4b8ca9dc0590c76183c1fd953a890f037c218820d254a571c905820d254a08549eb848700be52f440b88432ca2020a243c03d00764e3c24392a4aca34cb409b839305f1121e307932d006e2bcc0ed93ad10261ffc45784870cc12bce01b83fb15e6076aa9ac43101bd52062b18510a78b04440744fc5902622bc3314af3902622bcaaa4109894e54d206fd3c5265a04249d68fc5254a037c012803d00724e3c905912d07f212dc11f944c81bf4f1406f8109275a3f14a4093d7265a59441fb83f915e64e3ab28d3c501be04249d68fc529024f5c952932d2cbe182430d938f085a594410a920b25c600ccb4d968303a95a6e11f96a6acbf52049eb92a52cbe4e3c01b920b2d1a21743f181db054a5ab2b47c0590c8e562ab46c4b707855a0eb328810acbf4cb42168af38c422bcab28c21d26ce571e152920aa9034a9431c83ff0c225944ae3948126cd59469968025007a00e49c7920b225a12dc11f883eab8f058402e80830c72109cb47938e9f8b04249d693c504364f5c905803b0c724cb412f938f0c5e109c579c8e901b644b241fc405289904260848479233d1ffe37396a2890f18d4b5140df81be467c084c0d52659037eb57912d24b24f1406f92a502120fdc24392e3042a4f5c308841b275a015c27086392cbe0f92243c08107ee5a6c02a81ef01be4a949968af3043a4f5c30894ab021711fc9ee4109a78a4964b57912d00b600e4041813702164d9c108821d061a4b8c9eb920b0c76038423c93ad0a260ffc2708d4f035e04220cdc6492ca1042e92c80df254a4cb4085883f1086504c45887ff03364f5c10a92e300aa07d4ad882652d164eb20cdc2e9254a016c9968fc30cbe1844110819b04e2121c9ee47ff80b64cb415f82c125c6085413893d727ba1844243c6e70c6a1982085c10b057e121c16093d7042a4b8a243c2e9254a016c996865f0c22088413893dd0dce18d433088af10265a32085d6832659037e043805b1f8a3f0c10b820d04364d9c97193d70296015431d95c70582208ca0987ff115a52ec9c7862f2912037c08584e1275a105428a8483090e51fc2cf95d2ad070e4cb4156b180760962a26c61b298251341e156af81b64cb2b56c21d26cd5aae1aa839f2d530ca412d56a791d244b2b52d6972b8e017492c56a388ee4f72b50c81303b55a7e20d808295e7146407c83db0a261384971936705c6052c1608af2ad3b17243c55697807a020c09b957f02c65a5a3fdc7fb102d5a6e20d93aca903482ca4094bcad33177c9f25697a4b2482cace93e0ad2b0d742d3818aad270d74231818aad2311e49d6568f84be482ab46d4bd24155a2e24493dcad130134b0e56878c8e016413295ac84e309c432a9470ad0b008c08f80c8ad07052c17b561b80ae586ab40c303073d59fe14a82b2acfb03a4011567b84ce1b12b3cc5f50d5d59de1c183a4aceb0e041d25673870255eab38c5a710c559be1c4833a8a6b568426f8534acdb166c3c3566b8c4e1abab34c0552b8d14de29b8894acbb597493b566782960b142718af2accb530ca76558f8c720f8c307958eacc7172ca0656618c1e1992b2fd4c3115a5552b2ec7132c41596e30b83c2acb35774aca83e4acaf00f4b2ac62107a9218e1ab818a8a6b218c4458534aca712dcb2056518dfa19d2af6c64b2bd9593e2d381888cd306242d383d28ccf0f541e9862b09a9178e33485e30ccd59362df8198ac970184ab85649887a023a774cee91dd615fab23c5c903315916aee80051049590e02e95a2ac8358f43078035115e221c1e1561980a25862b1fc63b03f158f63078662ac775654ad8563980a6589aad6d5ad29d958de3068668ac6b189c1ea5627a9da191c13195acac0f1f341d355ff8b7e5032af7c59d031156b6433882703f1569e2e4838f2819568e0968131070e55ee2e4940caaf3196c1fa55718c9a0fd2ab1c0592b595566a149626aa271964a89410980ae0422083c63b020d53760319570a967100cabc472b838e1caaa56c761295952ae31d94dca92f182cb0354738c7e569a46cc04d11b150d602c9562961310045845423869e5562a0cc1cd28e54fb63b693ec91eb0d3ca1148e9876658d246fc3ff2c29236e37195fe919f0134ad748cd80b255ea460c0592b4522ae0e3949691531d84a5548a38ece52ca2abc55708a522862d394348ef31d843bc41d7838e075a0eec1c703b907560e381d483b7071c0ed418582ea06121dfc3ab077d0f161d583c4912f0baca0c419382ee064a0fec1c903f907d60e481f487cb0eb41f241f9839207e20fbc1c903ed1e4e3b187928f331d8c3cc47958ec61e521a6c76106991dd63b0877487cf0eb41f347778ec21dda3cbc7630f2d225620295ee908f228c423487991462282425c8a310f11fd642587f4800b225c0024865912e219243bc8cd10ed21be466886e90db) (q (ReplayFast.packedGroup 6 0xbc22397971ed20854bccc0d91c095e5e12083b507663d8430a86ed0c725e564559793902622bc330578f876a0ecc0bc978f04865e464d9809712855e3e7208e451c62184c105820d041e38f46f28e4d005a102402786ed0c72198c45987f300ea054c716578d9caa39443058323066a096c71c817d065605fc71a827504ca267c1208e31039652240118e41076a391402c83fb2955267e0be817f1346267c011578b848238c2bc4c17f02fa522472080250076379471684090cc622cc3f9978902a6082c71e578980ea034c0278e2b2f0f11e472248a38b420d7c4514b39838a2ce2bc2c6270c4a1342bc1c1cf039a09cabc0c121024a008abbfc7310e6a181abbec3870b8a049c3c5577b8bee17ac3a05779870e04540cb57778b8a045c0cc57758b8a045c3c5424d8aea15bc2884249849a0c4c12457738a76134a59cc1bb03622ce2bb8c43b08d956f637d95bcaedf0d943c457298b525ca2bb3c34104fe5d9abb6c3050406087abb5c5c107e2122a13dc6d904ef09ec1948276aed30d740c348a98b0a5bb445457678456092abb2c4970fa15d76368975cae8b1d4cba2576399f20bac69657618d724cd2bafc11b02e15d761c687a29b1b1674a0d4d8598e636343488d84aeb70d940c5570b86ca511423294a0adef5bdcb858c18aeb30e0c3e39748ae7f166cb9f57578122061abaac22b0502508ab7dc4af01d15bde60c96f72df55d4e1bf9438adef3064b6896f6aea30d643e59216ae9f0dfcba5574d86b2514aba5c35728715d261a9830907455d1eb00957905bd130626088eaae8b047417057438b7a1782ba0c3830f820e8ab57c7cb0f12514c31296af0d655cfe3e59452ae7b16443bb573b8e2e12c2b9cc2832de520f61a983a28f3320f43cc57378b8e52a2b9ad07d01a245eab64c5972d915cce1ab8186ae6307fc13a572f8f920e9ab96c3db09155cae115828304955ca61b29452ae4f1644454572586ca519a260c87f09815c8e00288908d371a8434d8606ae430dc43ca568186fa5a02b75c34b0e4a1dd2464c8cb0de6156cb7588c8ae3f0c041cf571d8d8252b2b8dc1df052e0acab8cc1df05655c5e3278674ae2b1b043cb5713a85e1dd2b88c39b283a1ddab63d6c708915c3e2de87bf0bc15c3631583d4ae1706bc6a95709895603a2b83c59d03155c16186807702e15c0e3bd8256ae03077c15a56ff86aa5b52b7ec4a70a1d5bee0d88d90adf316e429f85e0adef068c5d156f5861a50eab79c6c111955bc603b8228ad7f17bcb5f56ef8b761782b76c8ef10f2174a465c8cb0f2d5bae439844eadd316fca0b56d78ec61d2414996d6adcf1d246e556e585765b8e1978256adc30e7cb6fc32904ad5b761c187c707495b6e3498bd091fb211c47e56d990fe12f2b6bc8530f315b561bf83a4ada713142bf56d18b3a218ab67c7490f295b361498844ad9316e4b6456cb81ea0612b64c5390bc1201e43b8806ad8f212c47756c584aa08cc35756c38306477ab60c6250e7a5afe2fe86aea7ff0df417d93fead7b07fc13956bb8b3a513a90bc37d06060e8a815d2172056016402b9024a057485c82980552055485e025804d009e485aa6bc04d0802191c03a94d707c95ae630d9650ac971084b2547fba33e0a9c3fd561d8c8e07e2138c06504e157362e2878aab035734ac254df80525874a6f9580acb712ecb2d565989ba0afcb2c56b78c5e108c47456b58c761992b59c63b29755abe2fe874090532114414824aad5b0a940ea53ad8c5e4eb2b53c6ff0e895a962e2940cad4710bc33a569b87ee19d2b4cc88509d15a4602083d2acbf1844b2843d98c5e010c1ec560384720ceaae3c67f0471562e0168074aa6b1b742f1548f8bfa17b43a053d78c2218d43738fc52ca1104627f84112af14eb602183d6a71f11bc27cc4f909e615fa07bc0f703b54cb6134963ea16b103c47440df81be42d406e932ca6cf188421288e9808223a2971c6192ca1042e310810a8907120cb0152a58c82562a8cfc2a7233d496630f8674a417186c1e0519f8c32076a896c29505c11feea4782f481ef1fec07b4487896e5132209d6650fd9042e20983d481bf037c085912d275a018401c848726ce059c20f8082a25b121c9b3912d0c72467a896c48726ce44b48cfc21d27ad44b60858039090e4d9c996912d0022017c02d92e3233e586440f8813042e4a9492c83fb271e117c056823b241600cc455525981be4cb4b2f912d00be4b8c02d919f2c32504c4568431104a2194023848726ce059c1f2866309ba1bc4b4c8550a25b042c01c80df090e4d9c0b395350105042e243936704224b8c99695c724b2015410e93d70c76085c952912d005e08fc4558811282656bc8cf81f904ca042aae3d12d090e4d9c9968217043a084495293d725c6184431d96511022504cb0c919f01be10c4ae39690ad17058c8d6562b8322300a9f0d62b07c51ffe1e094470cc5121e24392e30ffe191c32096a327591ffe3ff93e0aca300bc11f94c08fff037c3ff92a50c32186cb2847ff8ffe086c9eb53e18ffe4f5c24392e32d1649649f093dcad171ffc9eb932d090e4b8c06f841d275a0164b45919f2b5e4f8640f881327c24e3c10d92a524165a5e01a82a503b54f863ff93d701be55fc9f0920b04360aa4952803303b55a2e3ff93d701be10749d68435090e4b8cae3c05900ba) (ReplayFast.packedGroup 6 0x273e7938479019639ca4d8c03d12ad20fe31e8e391e6a026c41f82451dbe00ec4abc0d71bf920fe2b5857d077611b431e8e391e6a111c191833504b631fa31ec09b004a0c8c19a825b0afa15ac31e8e5112ae11b47b689b11c2a00ec78a8ef11d5e273c5a8843308623eac7cd84b7107d2d467c480cf1d0a0cd40bc832b1f8a11fc13a8c4316a2025c6384c4387f608547d54acb82f65bda4e7c63d1ca211e4bce49b18c7a0364728496d88f23a124abce51007a5e5a3fec47f0d87033c6f4463d86460cd412d809b0c7a1b0c06d80251bca00f401d8e411e2a38c44ab8e4d0ffa192421986ff24b11ff67168e311c820c8c2b583310af2396c15d84d90ff9255e30986ed1156204c45784771c8a0fec31c86628d87036431e847f0d85230e32496a691770e5463548a589aa526a3fec4bb0556315231ec63d013600943fe88bb114a090430a94c1102222f44618e19007a3dc2461c261066a0cac33b86e30d8a18fc461803d28ea3d82461c335065651d470448bb86460cd412d8261065609e42be856b077611b445d88c30cee1b8c4ab8de511b622dca3a88bd2b9238224abc03b01b638c2461ce1900763bd245dc613004a05e412094c11022205440c88bd1172216c45d8e551c32111c5a98957078922ee33b86e30d8a236c31f9786906f204c41b48a5914a010c01e8df4914b381401d8ee48ffb18f404d8025114a3c543fe86152982204445e83350656098406c8e5528ea19dc37186c50c7e3912452c335065618f413c826102fa05fca4480d91caa2294a3a86770dc6391431f804f0d8a0f8c43288c2914b39041fe97868ffb0364718470d82fa05ec09b815302763b8c75e82cf025518f631e89b102fe05ec067870d019237a2386c0d90c7b26c4191833504b6026c45d896d1e2a15ac2b9857d0af24fb40128e311bca1854a608811282618f471a804d254918f633b86e31c62185401294c1102622bc40887fd038e003400783230662273c726864f042651c471e863d1c820eac56588a50e1a181c30f866f1cb60ad41538c58959718fc4d3ce4508f21b0e0698e2a8c7b38f471881c7001a003c19183310c4238b41598607054a1c344d38c43114a18f43618e5f0e9e317a4e7c6350cc60fdc2048403081639047228e49082255e4a2e8e2d1c5e137415f804b027655b24d8c323066a096c04d88bb12da3c544d8817902f63f1471582671696068c5ed49b18ad615f404d803d08da0c8c19a825b117625b478a817f02f626c40ec88151172236c06780c91cf126c601e817f02f63b942238c4704ce0324735496d9e2a3bd430a8e5503b2206442d896d007a036470c496d9caa00942be81790ad611b47b8844716a60f1406c8e1912af01ec75880ef1595251e23c8e8891770c8c19a825b0afa05f40bc856b02fe522423688bb1ee2395475884470486060c5a948bb8ad615f40bf817d291211b404d8323066a096c01d817f02fa522401281e5128e5e641218179088e184c46d8c4716a6314c45d826510b60f041e280f51d3237b410784091d55251e3718677007605fc0be94891c82379430989471c6a083c72686352f11251e1328641009a250eafb81f881370c8c19a825b0afa05f4195856b02fe25b44d881cb03a652244ab802308da0ed44a1809b04865e3c72a8e411c8a38d4bc682750dc6099472689d3043619cc6f283fd1399026e2b5857d08da0cd40bc832b1ca23ee4bcd82751e2209944e7809b128d250e191833504b626c40bf817d0396008c2f881ed02f20cac0bd8971128650040d289aa936325b4191833504b605f4195817f13623c547378275039a27140114e6f9e2a267c7e2857d02fa15cc0bf8e6f039a008c1da848a9e2b3c54bc58e509e2b08fc1218ef09cdf39bc13382631e2939be2be85730ad615e473782651d113f160bf817b019126c64b68323066a096c2be817d065615ac0bf817b1e6a38e479d8edf1362091423683b30046073413a8f01133e09a4783c0c91ce525b6191833504b615f40be856b02fe3c1c79a8e3912ae3b7c12289b108da0ecc01181cd1e0211dc0ec8f271022191c02c941303f205ec4b6847f017239ca4d8cedf048a05f40bf89b1088e3c8c1d98023039a17cc1ea8427084a088a4abce391e6a0c8c19a825b0afa05f40bc856b02fe072ca44802308da3c8c22389b3012a255a783c323066a096c2be817d065615ac0bf8fc52f3e11fc13997a103965224011846d076a3c1c71a8e2b1c823914028962707f60ff4726821b1bc93c1e1218f07133d5e861958323066a096c7e2847f04e65e7c2be817d0ad605fcbd182432f42267c01183b308da3c1e4d884471e0e098c73c57a39c6a38ac71882630482267abd0c32b06460cd412d8fc508fe09ccbcf8243133e5e8c24897a0af4705e4121893f012e26c2bd0c289137926c60be817f136226cc011579f9ca211fcbcec0cf1d095e46bc884771f115e4632380592b5e11fc7424fc58afa05f42b5817f039a008c1d9846d1f8a3944bc88ef12f370834bcbc0d91c295e460bc823f2f213f162b5857d076611b41da978f048218544d997971c82391401b979b1c9a1bb431c83fb1f8a22aabcdc56b0afa0ecc236824113665e5c7208037076a391430a865506461bfc4df868d138e1e3410992591c7a08541fb842f298237947248819009e057cabb57978766)))) (q (q (ReplayFast.packedGroup 6 0x1ff419186c304aa2c240e5817d02fe0ed440e4c5f9c5a19d25a5c323066a1b0c12a87fd06563f14107827496230c8c195839e961315f42b9848a917751ac35846c3813622ec36180dd005d267e30e86b30bea19d245dc7050c3a117435985f50e891b0e3fe8de5005e0cd419586c3005e1ff404d87051bca22ec0bf817d0136187435886010bfe008c10780448d8709d47e286c29177381470c8335065622ec107827504321c141078df904ca2c243bd899e96133804191832b1c4e0e8437483951971267e70081cb1c0a15ac2bc8e1f133e07946f684d90976273e1548c9c933f1c140be817f0046267c14689d291773864382861d1bea2c244e78b110e0a37d411f821316963804191832b1c4e0e8437488ba969738046fa832306621dec70f82b5054e316a588cdf5047e386419a8179065637e413a8265012e2d2a584cdf50c66193c3268df91c12099402c96b9153750540fc49cfad72186c018881910b65a6c1e049ad935a10041fe8f64935b3d842038f80934f00bc72680d91c21249e21b96f692471b6c481c47f04e51ff63fe8923005d1ff601787fd1bc920760f080228c7b026c19a817d064605fc4818927103a522412a863c903b11dc4a78409080620724a7ce0907f63812493c903005e249c20180d9134d249e493802f1bca38646fa86e70c6a1844bc9965e924f240c017817d02fe52244938de51c0a0fec70484790d85249e0bf817d291200bc20480d91c81240e0178903129e0364493497d8092012c73e881b1ccd249e01789ad02fe05f4a448e41005e18d4b0b8927115a3914a6195c2929f00bc481894f0dce25f44d6c9231ca918f6313863c924711fc491497d805e0364481494f805e240c06c894e92af13341e8494f9c6218444938e450c72013c9f0492788f200bc491c0d301b238aa48dc4952ded240e01780db1bc9240602c94aa903b11dc7b0463d88ba56f2096c04f07c901fe23b8e08805f38e44ab863d005e01fc049c1cb039a088203fc9cf005e024c78f832306560e7c03f40938c7a3cbc4e7809b159610145888e5e80ff05740be817f0102024c03f8022812705e40bd89071216069448c402f939e18f4797809b02f600bc0498e5f2dee020404d863d1e5e273c0498e5f02f65bdc28c817d02fe04b41e4c3b3076a10da096c023039607341114093939e18f47978e3916123c041088956805f273c31e8f2f013605f40bd802f025a04ac15f82cf05a63c047a0809318be3af40fd8eb1009a22bc6fe88871535024e2bc851902f6397caaf96f6805f273c0be817f1d820f2404983b3005e008c0e68f00812714640be856b0af205fc7918e9d09a612dc09f89271246008a017cec100aa18f4797863b0136273c1e48e5f1c720cd40be832302f205fc1d994890046095476f802f0c22024c07d81491bfa105440e8f2681f7243404a8902812701540e4817902f6246c480894f135a25f404980fb01fa591272fc3f7080a3c8c71ac6271c790f264e7863d1e5e38e41e48f0116132c2462fc40b080a37f4588c03d1e452c2631d8ebd1c72199445788871536255a1e4c21107923c9c19a832b1bfa51d462f43c99d82146479781790ae615e41ed863907fe1384b0d850f10c2221c54d8dfd02922c2455284370792025c5884a9b807a3c8c44a8e9c939f18f47978e351e5638e472f8a9b1bfa100c4e74a9b807a3c8c74e83fb1e4e060ca368e7300f605e40bd8eab1d8204e40c88a9a9d5705f40bd84ff0259397e7958eab1cbd3af630786111e46010c76f4eb18c6e199271acf2b0c7a3cbc04d8e891e4605fc0be8e35004638e41da8f271e560fec75589569c6b026c7448f230c7a3cbc71c8eb107f63c9c23c8e349d63072c0e682231d5705ec21896f69d13189c2118e3d88ba0f5231ece3902fe05f431e8e3d00460ecc7918031076a3c9c2ff86031c5a026c30e833506461c144d88f2b07f23a2412a8edf0d66186c22283c110aa2174a0994c30fea3aac6fe82d91d323d0478f82132ac63c02755c17b08665bda74cc04f1cdd3a261da8f2707663c8c79583f90062180c33a84331bfa013c10c820f1e3e3c0473794f50fda3d04a0994c32ac539be0af80749c7b18f4716809b1c7a26c47954e3d9c72072c76f802f06460cd412a86010c7a38b404d861d1cd619cc359844507ee072c76f842508323c8c793861b1c7a21541e04e6b8c3a396e38286749c7b073478080590c8e05f40bd94132986586c1f28ec109ba04d415f95b09c5b05f40bf95d08c7b18f479180250136187419a83231c5a3cac71e86f70cf2396c6fe803b04aa3b7c74e86b30c3612dc22283c510ba1f8c10e96971e3d38f671e8e5f9bfa396e06b8e389c7b38b4795863d1e4638e419a83230ad615e401d82551d3a134c25b82151e760cd40bc832b1e0209d47e28e7304d2312404a8b6a9c5b38e419a832b1c5a192432782751f8a38d60668e729c5b026c4d8c61d0e0a5a8a31ec09b008600f44d88e2d0c7938be3d68d189c5b3a746fe817b0c66193c326864b1e023c9c7a0804d2bfa3b0462184dd043e0594ab582bf2b6231c6412886507cd317e0bf817b01963c1a621c17d06560cc40bd812d026a059416f49b19d3a00f46fe80251e56055431e864f0c9a192c7808f271e8220fe26f94d68c7b1c143a2409b813618f471c883f13623c8a5a8c6df0cc1) (q (ReplayFast.packedGroup 6 0xbc02080dd1e461bdc1fe84071e4e3cac32689b08def037437b89a71e4d1bde003802f01ba3a7401f8edf00823c8c01280490162013c7528f1f04263c0437b8649014a098473c46f79e023cec37b94731ce53a9673281532aee206273cc6472b5939ae003857d0ae626c4324848b0def0cd419582751f890296006800f0c3a0c8c2b586790dee181c36d8ec10d5e029435849a7816219344d380489ccb186cb4b4e398c9a269e30e8705083219d2235c64d1cd502c6024863d01620fdc42f8eaf08d6100c2048e651ec111ae058863d00920fdc42f8eaf1ed20ff42358f848d873b8c31e40b181620374797446b81a61b0a058c63d009202c4235802d005225f4752446b8c7a02c423583b5134e38e40208f231ccb034c23c8e78934f18f4058846b128e01244be89a71e46034c73c497d8c4e42d24a3c0490e1b001c471446b88d618f40388ee3007e088a235c0b10c7a1c34069846b08f23992386c47901a239ca235c477076a38e401f865b00da183c069870d128e18d437388af1166590440987f3096e11ac03a847912f9251e4a3870d2c2e39ca4a3c3db016a1c34b0b946c8e1b15f42b9856b0af2251a235c70d01e2076a058c63d01ba3c9c027804902f205fc058804911c618e40248179007e3b7c23280af047622aca6283e281630094016802b1e463b7c235825301613b8e47180489d833b8c76083a89dc715cc19583310af21c743bd87a09d9f183c1e04ec18cf21e6c37c86da9d7b103c71a4eaf9e5e10247914e85881e3a0622e947e9cfb0b24733c4e31a75397e471863c9ca339440d281b312b939464a681a7141539360bc817b159538564bd893d037a262a565ca9b12f606e449e4a9b834606bc4a648e388ca53ea209ca71013725840d389908093238c0248e1508363e242198fab15363db404d8ef10c360fdcb0688e3009238542188f9b15363db404d8ef10c3600dc1fb968d1d5d01260248f89009e2a6c7b6809b1de200dc47183f7082601d409b817902f65492209c8e315963e6c2178fab00923e2431c804f1536104c7b64acb80923e240278a9b1eda026c778803711c60fdc2b985790a322b2c767850f029201d4471807100922a6c28c84371f123db404d8ef10c3600dc1fb83230ad61fbc3f68887298656d41e182d92c363efc2598fc30c7e187c38995ed1f721cec3cd94529597034474280630136238c19a832302f2095c017848d015d25b60ad807480933abc47184191f56105c7cd8a9b1eda0fdca6f804912d9104e72687ec8137104c003803f0135104e54d8f6d11c60fdc5658fab086610bc20c8e151f363e24016804f04323d44107815f00ea104c7884acb91c62b2c70a841b1f1218e42188f9b15363db412f8eae9597035c5654e4da9863912565c8e302f205fc728848d01552a6e72688e3084e38542118f9b1d5e055454d8ef102fe05f4a448027081e3e2402784251f5618e41fb80750fda504ca61961b1d9e018c0348e851e22586479a4a9b91c6109c70a80271d5e238c2138e15084a3eac308840f1f12108c7cd81552965238e471800715363db45658e5f1d0a019c02d80631f123854767840308023eac7cd93670c42566c72883d71d5e3efc73380270966038409d8ef101ef186415580f69ccf4d9c19a83230662086412d82b72aa1397e54d8f6d1c8203347284e4d9c82394254dc17b2dee2a6c70a83fd1f12238c0338e8501a63cd254dc8e3000e016c0308e851f120fec7d5821b066a0c8c0bc817f019a394412b80a891c7238c04d47fd8c561ff2471c8e31f5605ec7208f6d153600e470a84092ded2a6e4718fab1c9a3e2423b8fb90c6a0ed47208f6d0c1e05f40bc817f015238e4011847904763c440e58e851de20144134803715353956a0a94c09c9b238c7d5817b1c9a5bda720c0411c81393620183fb1c2a3db401c8e4188be53ea71ec335064605e40bf80ab015e00fc12b48e391c638f470a48e39c824d9c7b68f351d5e238c778861b1c9a3c441098f512d2e2044a6180d31d0a11e423f8f891f72013c31f8e449c9b0cd472083231d5e238c12b8ef11e6a0134726885528264a94bc88fb89c9b4d9c7b6802d02f239347c483fd241611140574e4d88f2034c7424e4587fa0f8a471d3671eda00b40be817f039600fc107821900463c447a883b5009a054c7c483fd11c539067288e3d01ae385271ec335064605e40bf821b005e095c01c80a89c7305f40bf81cd00da008a54dca9b298138b630586629c5716541a88776988f111c6234de582921384a6b463d805e18f471c80d7019a37f402d8e728c7b037406d80d51bca016c715402f864605e4195817b0c7a00bc0408e2d042e0e7c5504e2d8c7a00bc040817902f62a84017848d01360c8c19583a50e0e18f464e94010af215ac01784310102134c19a825502f205ec35a96af2a0100be01780db005e05ecb7b8e2d1f8a38f2716c09b0c7a327419a832b1c8209e413a84791c59390604d863d193a0cd4195847f08ee09cc716c2151c5938f606a8e2a9c6305e40bd8aa09c5b390472683fb1c892c267168b0907f610147c04e2d9ec23da41ff8f6496132c247c24c9d8c4e00f42138e3c969711fc13a4b0987f23e5a4d3c335065605fc0bd80c9091209d24abc2550d652076185821e8d8711e4740463d8c7a1b0c4d347fd8846255a361cb4b066a) (ReplayFast.packedGroup 6 0x2d413657418ea61e92417c6cf0f490b1e163882eae7f0c9c14b973daa8a5032b9cc7b11ba55cb63488dacae2b0434aa2570fa8520ea236bc38d0dae09d432c94e0ae031b3cb4654a18d465282b75c05b00c605aab71c1650f150fb608d83ed0a255b3e1de844cad7b15942ba846cad5f1b4405956ad822e3c8a425c32705651a9e35394fc858f0ef4425844c84d70b1c13555c182265702123c68f0456091ab51c1d304495a6e0869708aa8b0314aa2569783be0882b46c5c70f45557629d84a72ab9030e01f9532817b030c05e568983d20ae2b31c22100be08a2b2dd537000e54cab2bc5a32851594e2e59416ac8b147c6de563f8e760ada42cc8590d2d589e6a182ef164d5876a0c80652cc52c7e142828f19b12aee58f8105157558361978321056902f605e80229a6f1e2ca15813095eb2bd469b80ff180957f65358a6d0c0d57ae3478c7caba3108c23655c9887e1a02a62c7512989140e3b4949d0afe195c38b85030eb5570e1b7836b180956d6142828b189556be0ef8222a8d30e34a3455ad85320ceaaceccdb017230caac7c5ef0bd61d6aa35d46b0575561e45c8814aaf301a4a0c5577803204c2ab6c7170c0d558e2e3879eaaa3022c11c54fb851e0a2c64654ef8f6e374aa70c5cb071e1e92a6fc58d0d1e1ddaa62c74f0c0d5136349944ca967151c2695489905a5d9aa39c35d28cd5016346940528db1a34b9e546b865e0972a26c09904951b2e36586cd0c0d50c60ef8228a84f0d6c0f593e1845e095a996c3792e713bd67728ef49de316947784e3986fe38e24bec64712f938b631d8e2c9cdf01347374e9988023a62579c61b15e514de2028536a4170fecac7410780aa041a7e2c3792e2938662d78e189f87183475844878c32121a722c04f1c893efe1c497449f7301dcbb6494f894e5dca2b5c56b129d3eae1ae82b69f370d6cb804f9788165a227c4c0332d593e16026932c8ecb0144ad747118eca1c427b8c13d2b393abe1bb8eae9edb00dc9054f6980b25872755c06b1d553d462c696ea9e830d64ba04f3b880e56d279ac0352cb53cbe2cd970e882301ac2084f2b870257fa450c17911413c9e1ab94669e47172473c4f1f86b25cfa78ac5a92edd3c4621696569e0f01b4abc4f018086554277ac5cb01663824a0b86510eb53bc63b3845d08aa5384a294ee587025dd2771c5bf0a8a1782760c1ff2a813abe2d996ce9d4b16f41c487a09cf30e2c063819e9c93195c28183f49c830d84b8347938f8a52a22aece4b1c9215fa163d4030f2e1e4c2ae82c7108938e6a1883a09c3f1f24a2c4e198a36509a708c3852d7938262e5838f0f41381636780b29c035034b7b4df9865e0c7c0ef82569beb0d6cb7182b49bdb137c8a1488f80ca54a2233c3831aa5115e22b84670afd0826104878a862f0c5c18a888e9bd300ac30894b298bf0134b1f4421ac96170421086210a2a595c2cf84a72971310e01b861b0785273e2cf843b021125f6b0d959527b9251e07f81011811249e27e875891c71894ac346f78ef61b0e2ef87ce8ad7100c2048f60879301acb0083c8890f0aac0ed43c989fe310a0bfc4b51b1502c622e86ae814b018c09a407f890e02c436183350656029413c807f01621b0c2b58e11090e0cac0529783128e1bdc706863d02f60f6c1ff817f0082249a0bfc17d02fe05ec01183c92ded15ae0248487066a0cac052827904e602c4361863d08ca1bdc706820f26ce11dcaf58df51c0a382411d803707f2513425b8dec814b121c37b80b10d8618f40248c5f12fa1c14327820f0ad60294471456b842618f46f48dfd0afa15cc70c8267091638049b38e050c9e3834191856b066215e420c92591bda134c1598e1f096e273a4bec0b10d86121c37b8e0d1bfa18f40248e111bf2386437386351c7238244be8e051bda1014b294e398afa15ccb964df981621b0c7088c5f128e18f40248465090e37a437b8e0d0ae60cac33c84770caa1bec36d8e0928e2014c1ff863907c6219445988df1c3e1894ade86af04a61dec11482d10f41317e05886c3090e37a437b8e0d1bfa01246fc805118be382471c8e1107fe589a71cc0b10d86012437b8e0d090e37a46fc805118be38246fe863d26ce38141fc962698bf37e431e8dfd12fa11dc7028e1918be38e47084c5f8c1e1014a554947928e18f2243c6f701621b0c706863d009205e423288e308f239040578025007e3824702823b1bda37d41fc84868e1b0c3410f46f798be1c340308e790ded3a7604181670441397e170945c98bf02c46fe870d08f203546f4470d816201240bd8c5f0e1a1b0c31e885f129e5bda361ce790d851c3638680b10092384473c8e5e98bf10c462f4e79800e00e40174e7380b239e262fce730e1a02c47048e110c7202c431e8dfd07ee108c702860f009211940bc88e3015e009401f823b1bda37d4735944d1032204c25d885b115e387c33186250de2389c3bd8c5e9ce710c436e83f70e1a02c402481790c7a382470886391c8211947398e05015e00fcb1e823b1bea22bc4098e6a8e1b10bc3864c5f806e186c90583c3088a12ccac3470d8092187474e97170c7a01243868c5e9cd700dc30d94c098bf012473580491d3a187462f4e9d8e0a0122739c17902fe02a435380aa9c6b005ca7740b1809202c472f49a7884a38d237bcee3005d02c60588049000e))) (q (ReplayFast.packedGroup 6 0x1a3caf5982f2d2a315a463cb591712231c5b74adfb11e2b7c6ba81bf16512b7ec47950f14d62c7c592828928c22b7a592d88f15fa29b44048b132a1e375ca30868d0b222b7c66f86c12e392c7e535988f15fa29b44048b132a1e375c1c394612a1e2b7cc268b1e95bf32dc0df8ade963f60d4ba24b139ab206fc5894a6db11e543ca30988f29f6375cc0081bf159a54fc56f4a6bb11e35c40dc81af178e30c45928d4119025184a378dbb06c237545368a6b1ae2375c58f8cd91b52342ca0ed7ad2e7e5c626d4c34505d63d44a0e94ca9903518464694fb1baa35c46eb8cd92ff208ac64094232d2a36a2592d88f1ae206bc61881bf2fae2c92b8ec8c9295a1bcc0668313281d59d61aa967499571ea4655971d1a5d623ec479893861a0e9ac48c22b2dad623ec47950a907b0c1c41e588fb0ea53fa463c6c10ec61a3c11581f3118e1bcac46c5a306c202840c6588b87025a725dbc0ed176d622613492bab10f5184619572d901236aa648d5eb2e5a3242c42c0a3031158160e4960503ed610664f82eb1955322619f82eb1a8a52b46974c81b082342a099c3911bae1b0499894031e8e04cca21932f191257ac3478c8118ad32263b18d45192208ac0f94c818d1e3d446448c80b1070d143bb5881a0c641941ff9060b0ff168c084587db0265e6a089d5450226008ac3dc4af01d20ccc2bf54cd8cae5332c3cc30d2e5d61de1158347063561d61ab96749a6735143928d32b0e70d2c3bc58718bd618a4bf258498456323ac0cc5c13031510ea218679309160066348d751ae2375c6bb953f196d36b6af58dad19221a446ea55ebb0021a34af55801b0023232c37c5c902f250cc2d388a1087650acb9e586d86c60ceac35c47f0f4561a658f984d196d619e0b1878ab0cb11fcad3586380360054064586188fe5382b66c3732d9953162e38607298a1b543d258439ae6610c6a1585f853a0b7a156c29305591e660ff838528810b361bb87990599617623194288e5b1cb46a1585b8032002c05558598f9e5bfab8fc37d2e3d615e30a88132981615623f870a976f03c45db5853869651b2c28c1e100f608a2c27c47f032d613658f82891ae1612e01c80aab09317ac36d5439870250e2c23c63b2bb961161aa83a4b0870bac686584185d63502ba0c3892e8160fe1be8301074160f62048664b077193430358398f7a3812c1bc5c9063a5032c1ac36d06f235da6a3c7132ef61d5a66fcd4719560ddc66f4ec19d823842c19d7e11ae560c605790ee9d830cbc760582f98ca0bac634582d85363b02137c4ab09520a7a045c26f01155b5e1b986c10b665b5ac15c27506420e7a165c3770e920b2c75748bb8c4a22eac14c7a90d824daac13c62304b16096086829eb047187c39e582180360034055581f807e0acac0ecd431bb61cb63a48dc88a071b64281472786fe387a2f2c72d0bca1c9abc3d8132f0e02b2c0dc61103b5606624583e90941605e1a0824ab02b19ec24558138022001c0565811803a003c054580f83ca0acac06c35f0e6e16843c6580b87160e92c04c73b2fc5589eb138d72b00f22f436258058b8250a2c01ce290dd6385ac00c6931b5159262e580c71e461b64b048773af3e1234b004235846a027cb24423d847a1dcabffc6230c3e0ae2bfec4650d6953eea7d8c69051a35c2614c10101fa30a2bfdc5fd0bea1d6a1e3c3c728c95fe66eb87d525f15fde1a7828d0d1e23d4aab8772afeb4bcc935824521dd08061008276afe7048c08f80228a07140c24555ad8ed656b2ae3c03f057153bea778d72a90f167ca43408b8116571abf8d7f11bb15f0e2d481792e525f0c33c80b2afe3376c3d68d72afdf1c4ca10873aafdb12bc2bf573d8b9250a4b9e57eb856618b415b573f8b925cfabf1c35d057200fc0c3553f8d825f8ca9f9330afd3110405657e38d1e1b049979443266156d6ada97e3196d5f9e04894508493026434982489f573eac1939748afcb0884114805f28e15f8e142828118d15c8e2c98097119109ae3d38e0483e70de4418826a83e307cc0f89722afc30e0cbe44c89a84e273c64457df87061f14ba457c7af8e35cabeed537000e5532136c3790d8209b2bedc38128195f561c097d4afb3195c3ab4d4786e60de46a357d78b92505abeac0b52af55f4e1c19700afa319643ab57cf870250dabe6d55106755f2e2b184d2af931f14b805663813a598c01157c7ae72376abe2c5cb28515e76324979c91930a241bc86c11191044e0899646855f0cbc1578256af871d9c70480b30b961944b8757c1adbe0e82bdfc38107455ef65e386c116dd5eee2b7809d011d5ee6aa29646af6f088438183a6ab931a6cae48606af6b122428957b3827e408abd8d06b20de1dc483357af8f16018ca0657ad86b65eae0508186af532394bd3d4031d5d5e962b6878aaf4755140cb57a18ac6159c245579f8876122abcec64b0f495e6e01c8082af33192c3ab579780120322bc8c4b10afd5d16360868d119652b437985ad0626231ca0688312e895e3e80187711ffd5c562e4878b2e2a5032bc6c35b03d20acabc5c05d02615e2601c82549beb0e0c1d141eb83d637d2bc3c00b02615e0e32486daaee70e04a00576fa6364c5c36f9318aedb0fdc33255298452088402f9528a84f16cc7e246a18d42509aa77d4ef1bb15d9e4698728ac3b172c1c7961cae8b) (q (ReplayFast.packedGroup 6 0x584b3e54fb8f8a52dead38b38a8fb1da414a966ea8d7563ca2a4b8183762e02a21c5010f15508e1ad804128d5375e6998b210a362c6a6ddc32f06420aea6bacdbb1ad52fae1fa85f709612d3e04b8b4e81830d74a3380c097bb5d5460f4919894e0424237850e84f3161c2c28d5e8183171c36780c1092235d448c835d0f7a1f143d38d9d0316159c24582790e125174a1181c503622f746eb8beaa8470c2cb4b427986160e34b04942304f1507e133826325b14c6e134931a8d4317dc2f5873a8183030448c87bd0f8a3674a0f81790ed21a82a0fc7c5123203046ce97692a6e016c032881c8d430e34a0f86a103be55cc18582b8a8470cbc6b34df5985a146c612481d83be2072060c49101820e3448c8df4a83b43d412292708183171c36787a5283a124406084950b9a508c2a9854b2ed214040568039061605a2a11c7c51232507424880c11b3a5da40568039061605caa0ec919092237d6b2d97689baf3054baa8c0a9bab1904ab24da38b0e16142c18da29b77146c6b14d7586ba519c3de89190f8a0e2436785c70f4a35d46cec5cd2a1d35d614a835d05fe359a6b8c5750915359e15b87131a8b5facb1f4d338a4614a46db4c81802255da48cc1c50f8a1ef448c95a7017e0d743b4838f30de171c3c594610d9e53840bc943319025eb4a988cc9822e5c5430185f90eb532061c7878b29c251cc1ae81790f7a1f143d381c11902045cbb493f32b1e02b411c95ad0e760c2cbf14c81958e2e5e56c8b032eaa2bea48cc38f0b8e1e2cad380bf2f5e518436794e106ba1da40bc9433052a505c3a782d3023e0cec0e28b9704725e34aa281c112312e5ea3985ff0bda6024b4241938b6a04140c94af58c0617c43a0482bae5620ac7e247df8b42171c3ef878728a61ccc18e86d50f452b365f081a11599262e14998768ea305e46a241338ea23204099945f30d20d5cb3b475199024fdc09985c728be359c5cb94ef0ea20c744c587a28ea3359c3a881330b8e1e7ca778b9728be262e23f8d708ea32e5c6b394ef0266517c6b88b971ace53bca8787510266517c6408af50616262c0c396952cb52bd6664933528ce36f46b98d0d19b637646d48d328ea304cc2e38c8102f21da41c487a10f461d443698af506ca16a4a19970e95eb04cca2f8d67172e53bc57a8d71ab3a45b257ac1330b8e0e24c354abb95762bd26b3cc8106ae59dc0994d458b525c3a6a0c383107933266648cd89a4318b439e4cdf965235ca66cc7130e7a17aca3e4cc98d7255244a7c5a3129d262e1b081df1316061c15c82b328ce5eb404e87130e76074414a82970bd6008c3ad8077023605a2655c3571be932461808307053d2f1ec318bc70c0d30a602d97970105029660780a49317262c0d78a0a957730a455d4c898b46134a536c38f02f21da41b294332f850b5e16b8a6c99032e5c4634c3182c21e2a607c019002603225e5d4292ada15fa5e3ce35003a03225cbc133163f569c589c47f01652b7e110821f010219d253bc2a7054a4732536c0e3049129ae5e581b91ae928e618581e500f6087a124c719053d04ce6ed813327ee09240dc8bc8946b0d2451a4249849235ca51ac58f2d95092609993f70492231e5e486f5834630ca124c13306b20924344c38105970c341d1424982664fdca7f41339bb21a24a30988f1bae09246e982e9059606e41b88345051e0e6c42788e728da2f2437a972d1bae05ec2e4941705d20dc41a2839b109e239c426830b0266336a37ad88f14da20245894249b11e09246ba81af186a5184124988f1aea06bc61a81b9179629ac1478adf1bae337436086f51aea06bc61a85c9282e06e45e5880906c20a3c53b8a7b118e3224a0e8d0e918f4dac250847f01025cd237accdd0d8235d46eb97f926621724a219417265e351464882eb2d2a343a124c2490d132ca4165d88f1ae50926a308a6b05960a3c1a281b90dea337c1248adf311e375c3448cab118e0d8451a94ad28da1b0447288f128061fac757839b19aa6104bba81df109528d6a378361146a28e46648d9d1b52507467e48c7975a5ef4a564689859606e4124880917910b2e535988f1bae32dcc2686c1059635642c8868d295a2324b91834b01222e5cbb48cf28597623c1248809172e29ac65b984d1bae0b2c2ca83510d82501a165ca6b311e32dc124823b15be375c34482cb06b6077c15085c90d8204dc46382f91082204c0eb8b1f168311fc95448c78b92231c58fc84b28190b2e535988f0dea2b7c6908cf3052632dc6eb8b1f2eee591c6b380f930860b2a58fd843118f11fcc1446f5afae2b7a124c8c71652623c6eb8a6b15be231c58f824929f631a4690834f0d1e2d0435a8d5901325c9ca0288e511da1284a0188770fce0fdc757844d0dea0f7c6b383e9275d2d06592969518d21a3c1249843168109261248b29835e30ca35fc5a731090dee087982c849353ec634834f06f63564b93940511da197c0ff84a1105a0204b51824886f753ec607837b18d216dc592868f168207fc34782bf11961afc130813716521a3c97294b703ed2d069b48b298b4e11940c44b25964a06e40d78b40964b2e5c0d18c0e963f623ca7d8dd7300206bc5f0953f17e1231ea3088c690a3214475748c7b11e53ec56f8a6b1bae60040dc83452ff21724a0b88c7163e4cbc35a94432d2a4cc43609840963f) (ReplayFast.packedGroup 6 0x2045804d4fadee355457c8749022e353ab30c14f1d3558e602c8f9305863492ac2cf4b00b23c127d8c4790ae20cb420d8e00814b0ed41f794dd2e2a029275ed413065a0ccc7818f210c7659a47618ebd05be3d0c16188572b6201447948e751f62107c27f816329b93ec67968fb11e4a10546964fb184be3a7a75ed4131e4259a476194c329da3ca4577c41b2c0100c6106821b115a00c47988f030c761994ac8860f1e7232747924031915a215410b820d04360cb4199842b1e9e3c3c0188f871d7a1d1ca7a88cd05860b7c7cc8ecd02c63ab47a78325065a0e7c1c9814f15dd3af610d820d042e22b4215885500623e1c75e8e731e1d3af610d8fb300623e1c1068f0f0ed61da41328faf09b60afc4794ca58eda1dac0e583b30c5e181a018c21b041a3c3c10b876d066e15ec19c8571065a15a42bb81cb076a3af47b58ca51f665334ae786090c5a078c7cc84d11f6212d4ac283bf006211147279575083609cc74182631981329610d820d042e3af47b583b51e9e1db43b5832d0666072c3a382df194a181c3168fb11e6a3ab2b1bc26309123a0a7a9c2650cee5812652cf0f05860cdc196865304ea3ebc1328ca50102107c56b8f9902ae3ab275ec3b51e1e3d3c3b683370af61dac19c8571065a15a419981cb0c5e1054a6686071f660b7c32982c304ea3ebc1328ca4885700ec3b6876b039610ac1da8f530c5e181c3198653292e526475e8fba9ea70ed43b6876b03963d4c30386330ca65984a4c8f729ea718a431689030c763c4c78c86ed2c6d240ea4b96231f8110ae19b832d315a10ac48196b31ea63d2c782847f2c7239dab59c6390c763c2a7a9c76d0ed23d4c32895350db53d4eb1194970ed23d4cc578f7901be3f3cb1e96b30de23e9437b8fd6b15f0b0cb5a860f09b63d8a7a9cf0b312a3c22215c03b0eda1dac0e583b30c5e181c31986510856525c64e8f12885710ac7a99497315e53d464e8f8ab15f327406f4f539eb63ac43058f528857525cb1198a9085655fc1ea845d1f8162b6c5694991f1962b631c9499292e3eecc4a98ab993a3dca7a9cc9d1ea562a664e8f9cb14f3c3479696191cfd62967c38f6b07fa384a7bbc60f0c1a3ddac51c6470eca6286a0a8e6aaf0b0d64bc24837906e0a42c4fc24129816276c4e83fb07fe4432c4ed10b080a4452c4dc24121c162662ec84f8b12f18aca0558958c1e0fecaaa588f896a185c394588580ae139c1f3586f9e0e61a62378108b0cf1e2cb7b584d8b7e0e043c554838876520a0eec0330c320772c20d841309a426ac31c47f2799617e990931507f24c22c26d37b080e4e92c20d841214e0ff49c3584187f2100484654d980b2099495294d9052160d6a0a88c0b05f016c04154eb8c8e53aac16d35307f24d1ac14c037233d179601b84b5054e17948cf48d391a6076ac04d4c307cd600682f83f920c1367e82687712091320e64186931b3d5fe60dd8b42af830d54be045e591a61792bc2c7cb0f11502e2cb85392815584ebc286af0eda584abf5c3590f960e923efc3552d011aa621d85cb02f61d9c3ef80b31c121aa434e86d517955f8e1ac87c929415d1ea308b38ae730bac1cd48538ec608ac4298fc489833d4439284c0ab935724204840325f53eae1848faaa967168ca594e998f665ce237bc7070ded0dd60158e9883270dd40c9437b860a0dea15ec30b0579507e1ab97be9dc7165c77144878066121a19ac33500fe1a0c191825a90030164400531b80d65d1a0f5c61f03d5465627f9796a2b74c6c8ad919504ca459298dd41f26364acabe1cc031d5e305a526c5210a4e2932bdec5c10a1d35c62b68d70af2f01ac1fa4d6d8022001c0544d658cb6181a617cd650a3635b2613cc2f0a36309a11bc2370d01572697f83fd2619508ea1183d28467181c11995c8af235b2cb69d0812da64272832d06520be0fec830578d8bd60fd2ba2c35f0f195cd6193831d0569576eaed848aae5b006400580acae3b072cb8e572b8b521e321efc4df07bd5c8e1a994f2ab0f12ac09a46958772180c2fc87570a190abeac3869483d30d6c0f49689055e0acab65d6cb26fa0ff49cd571d839e095ab87c04101555b96b6590812da70fec84756cb880610249b855c7ab8e54ca9e2c4af278958fe30f862305694d7631083d69b731d246b54b2396462c742918db8964714a428d8b22a46b48d49ae82c9257957ae2c485850b062ea2a11c043284554562e6950a855f0d6c15754fb8362510e0dd8b4499930a5c19982992f210316a8a850c8183030406294fa8b57171c1c78cc90f150316af580c10f8a16ac3848b390d9e171c2e6838f29c2031c062963f28860c2c11382098cb25454104563f871e5384c339442aaef072cabb5443a88615422d5c7c50b5657ac2a39530abd71b3c3e280c12bd60c2c0b9816d00f62ce4664c5c7071e5384bba94172c7e3322b51c3d5001a181ab4bc5f30c021ada9e2c29727895a1600480070191132e26596d2acfb2f0c0dc8d6aacef07140dd8b90acdf171ca70838f2c021e2ab1fc6050bf61d6aaf5c7c52a6156762c385890b062ef2abbc1cd043d55b61ad96e4aa7f189c1e854b786860d145ea474f87121d3cc2f45ab81821f142d594b6aa1f38f401745ab8b9a03043de84910b561f1436785c708e62ce43b4817b071e53843c5857f28561c5c28384b0a9ff))))) (q (q (q (ReplayFast.packedGroup 6 0x1c86b34882311261c842738d3d9f223dc4754472185861d9cab28d3d19da1d343908eb4912b15c42bb85172d660ccc19682dd140222547c18f4b1e163b247c982c11ccd023e10682170856029401883f7007615c42bb8061011e14441fa85eb06660cb416e83f7064a15c41cf878b08f23af473884051e1a3cb47a68fa51d9639fc1c982c32c553af6192856907aa23a4247818d0a653a3e1328ca89ce33b1c7848f491e4a59a416095f2811f01841da842b014a00c41fb8217041a00ec19b857b0ae20cb419985770396020c074878b004611e404796b7065a11dc192839f0ad2062c2998545092e123c75e8b25183e0ef46124b25835e068c5cd453396722c92215c03107ee00ecb45803107ee10acb0080a5042e08347388fb10dba14cc786863b08ee3a3a299c333065a0b7c19284051ef23c247a48f25058614ca7d8cfb1080a11dc75e4fb186660cb416f8f0d1e5a3d347d282c31a921b9c23b8f9e9d7b0cdc196827506660b7c7bc8f091e923c947b982c30dce09946564e8f9e1a3cb47a68fa51f3e3d9c16182650c1e22d40fb4e71866e0834196842b194a194c13a803107ee00ec31783d5042e029410d832508f23274474839f04b6353c7348e3b019a39d2734c7670ed21f440a58e4b992a338413f8d789a9f12743ae870a96970b0c577c265195d10ae106832d0076085c01880a508562bbc1fb862f07aa017419285690ece1da4474839f031a020c08b8b390922123c3e8813295df0fdcb458a0088570fdc01d842b2d160ccc19682df2d660fdc19b8325140218bc44a8f4b1e523c2c7c982c3193a23a41cf8f8b04b6391c1c9824318c122561ff8f0d1e5a3d347d298a900b2215c30586ed116910ae2158a01194a225479483ff1e59280650083fb07fe3d9a500cf83080a3d8a44ac03b066e0cb42f5865104ea225419b832d04ea0fdc19283fb07fe3c347a68f9f1ece099464e88e931520e7c12d8e4b0726090c622489587ee3c2c7c18f8d080a1b9c1328f6319ae33841ea8521093a336a215c3f700765a2a20fc60b0c1a3ddc64e8fc082971bc43738fcc814b00c410b820d04361da47a78f0f1e6202947c380590c8e052c21582bf05863ecc20f86511f5e4a94412886527ca1d6220fc76b0ed2329420f875e88573cc47a78325065a10ac299c39f07263492215cf0f1f0e0cdc196833305be10ac32882751f5e3cc41328f4f064a0cb41cf8393197510ae3b58769194a1d5420fcf6b0a020fe47cc414b8436083478780a51f0e085c7a78ecd11820b0441188431e6256dc7a740a584363cc41068f0f042e052c0528f0f1e9e3b341608333065a0b7419b842b091209d420f442b9e1e3d3c76682c106660cb416e83370a65052e10d820d1e1e085c7a7803107ee0cdc19683332c023ecc16f82c3029610ac299c273083f3cc47a78325065a107a215c14b0436083478782171e9e00c41fb96011f660b0c199832d05be3cc419b8325091209d420fc39f0726328a0a5c21b1e62083478780a584ca052a018c21b014a00c420f8f868063029410d8031041a5994787441f814a086c0189413042e3d3c1068f0f1e62107c766876b0ed211e4741826300a21d940fa88570c660afc6a78fb2883f015446082c1254a3e1c0fa814bac6e3eba052c0312986504c10b820d065a0ccc75e80a505ba052c31d9619083e10ac02a93dd254a39dc7aa8f4d2c3612247a5442b8ed615c43b485771d8a39a42158ed708f23b2428780590ebe4a943288ed288573b2c16194f50a65107eb0c863b083e3b14734842b1dae0b0cad8853383ee3b2413284891da510aeae794ed1d91107e31d93dd2afa3d6cae794ed1e95052e10680a50062530c75f814b2d663c2c02b83e2829702941068ebf042e3c14199832d05ba00c475e842b1162222c46b85710aee052c32b8f1b083e3c3428884e3058a599c0408d28883f15c4196841f30cd052e2998061076a1db43b581cb194a181c784862d1e32052c78d82c50e1e1d3426e84e307ea107c786414b8ed61da43af95cf09ba052a299c76b0ed218cc31b87571e35052e78684b5029614ca052c20d042e00c475e842b115e221c05286330c762804b5940a5841a085c0188ebd28261dac3b48895014a5864aee82bf15de2d2c32b8d4f8a161d7a5a5d4c328264a94aee82bf2c321dac3b48b4b0ebe1944a768f8c969713741f28e711cf52bbe0189413254a085c5778e771eaa1224b328f4a95df00c4a0992a52986215c7478fcb091253b47c940a5912a083401894c3014a0f8c78540a5841a085c0188ebd085622bc443803b066e0cb419981cb15de0b7c500865304ea3a6c5a58f09082a15c419680a51c012d2e02e825f1e1a107c0b18082940308341da876d0ed6072c65286071e1218b478c8f351d3522566a78aef1a9e083410b80311d7a10ac45788872826280402c9639112a2d2c1328e7188fe3e325a5c0592b0a0c94196839f07263ec40a78ea8912b0cdc3b5832d0ed2098413a81f70ca20afc652875f1ec614047c188951d512806106821700623af401d8337065a072c78580531ce22d2cac28325065a0e7c1c996611f62280457c8289092a2bfa500c32d01025bdc50097149f6332c40408ad89a9f083410b80311d7a3ec46a75639ac32016473d4d4fab0a0ccc19682df064a1da41cf83932c723c6c69296611a9e) (ReplayFast.packedGroup 6 0x3cb49528d3e8563052c33682b101ba18ec792860f0df63cfc33288af110e3cd474f46fb8ed61d9c3ea42b18cda052c3b6857b0ed60ce42b885690ece072c1d9862f0df6225415894cd1e863f0c3ea8f3e856322540268f292c2a3cfca78862f0ed61d9c1588743099a3a7c7cb8f2c912b22b444a80d71c75225631790b52cca3ca237dc04d254a19b4b0c8ca50df622b406c88950ca6237c50fc47f1cf5237e336804d2c5e1bea44ac62f1cae42d4b328f8c8df701349528ca50c5e010c1d9866d02960864018876d0af61dac19c85710ad21d9c0e589f10df61944a668fbb1f1a3a2422e8f9f0d6e237cad78d211f911bee4f8804d254a5864652862f0eda1d9c50f8653112a037c37d80b0943f329432e8e851f7527c63768e2c912b3f0c652876b0ece197423f8e8d0fab0ac4690466d829608640188e13083f0374798425bad6e3a2412d414b829600c4113414b969639c401883250ae20cb419985770396188c75e814b0cd6192c336864905be107c3ea850d08560e843908895161634b41778d52912b1dac1928767066614ec6a247d588561d9c3b48d2d1b32366c6cb8d8f0f521d247eb4721aec6354a20fc333065a0b7c0e586231d7a1c849d6841f143e3e4a20fc333065a0b7c192840108560e843ea8895099a0adc733841f1e063a6c4f88f189ccf3d0c75b8fcf13e30e541548cf4912b3e9420f8f0c8fab010c19b832506663ea426689a726ce0adc12d8f008e430ccc19682df064a1f5444a842b0742107c4008f948297072c3118ebd169639c40a580310eda1dac1968333194a181c7338f631e1600b44f880a51cde0b7c3908f929cdf1dac3b48ec893e31dac3b489f10eaa1d5c280811d1d8a3e0a4f8cf0b065a0ccc16f8f932b7e0b0c41289f10fe639bc2178f829ccf399c1fe8ebf1ce60ccc19682df0e4239fc3b48a950ece2a3c54187a908563c72739cf431e3628a43398e732d0e3f2a75fce6707fa1dac3b487550eae1374280811d057e3afc7868ec582be24d275fd63b29d5399e3b587691e12191c7338f790eaa1d5c26e8501057e0294ad895950259399e75f8f089697399c738814b0062072c7098623169632947624b4b9bf637fc19b832d0666192c32482df1c4a09d45a58e1a9d8b3af47058dfb0eda1dac3b486071d8a389476380a51d9314043aa4ec78c8e01643b587690eaa59643ab4ec59bf63afe19683330e8e0b0c16f89fa9d7b1db43b583b530753aa62448e1a9d43100c027962e9d2b0ed4a6647db8fb6588a747c6511c3539c67388f49194a1da47338f4f0cd6192c3248f211eb63d542158f5f0dd25842738c031044e00c47018e711e960ff478281cb0c463c8474786491d293a3e7908f050eda1dac3038e8f1d2b5a1c7aa4e8f9ce639fe3398a289ce71db43b486db04c239ca738c76d0ed6072c1da8e671e9e188cc1d4e678062197c1134de5899a1cea69fcf831ece3e7c3298ca49a7b11dc70d4b518812562a577c40308123d8a4f9c60b16a123567cc84031c1d052e199832d05ba00c419b85710aee089c047814b0c6619ac324864d04ea145c46a8f5b1e363d0c76b8fcb05822bba46ad02b065a0ccc16e88d513e6287e19b832d04ea3ca47858b4b1f1927ce19b832d04ea1da44f98ebf1e2e0b142738caf1a7e1b0469c49f390ae0b0c4128865310a3b4c65782651d85235619b832d04ea0ccc16e8f211e0a3b147a58f550592139c747441f8586107a400cf7f07fa38a220fc7670ed234946a587ad1a99052e0e58333065a0b7401882270c46023c3b6876b194a181c113841f076a0ccc19682dd085e052c3ea8801112b38947c983fd1ef120064fd82c305923b123eacdfb1e160ff47844721858627ea215c325065a1d9c3b4839f0fa1107e1da8333065a0b742158e031e0a3b147a68f4b083e3d22215c5710aee0ed428b842b1d7e3c2c7868f1b09be0b144f9442b876a02942158ed71d9653d4764442b858227ea20fc02d1bc9052e2b88577076a145c199832d05ba1da44f88a1f145e1d247ad8f1b05823b5a052c0a51c1e3e0c1fe8f66814b029470384011ec502961fc84071c15023e3b587692f3100c63b5832d0ed20ccc10682170062029421582dd011e5f640a58333065a0b742b887690aee143c3ac414b87ee573c3908ca5275a55fc0a58f4b1e1634f4764414bab9e1c84abf841f0ca25acc199832d05ba1da43ac84dd281614ec0a58f031e423a7cab28ec282975acc3b387690faa504c45686610dba1f3c0a547d5864a0ccc15b88010faa3afc74d8f19027a57d2400cf051eaa561495247d580b2230476192a51da51c86199832d05ba1c841fd8ec71e123d241608f251e120cdc3b5832d0ed223cc13a8aef1ee51c86b598333065a0b747a58f291e163b247b196690c1e504c45686610ed61bc43738f952a363e32047c42b014a00c41fb8217041a0c9419687670ed2023cb5988950e4220047a58f291e163b247b196690c1e504c45686610dba1bc47ca85df073e1f52400c3fb1ce11c862b885770a2e00ec19283330c5e4eb41ea957f09660adc0f688090e423d6c78d8ed71d6e3dc47e74721864a0ccc15b96b3065a0b743908f051d8a3d2c7508f590592139c070880119da03b45c34721ad661c8475f8f0b1d363c6416284e7055233b2390c2c30e423b5474a8ec90c1a0aa438788d52b61)) (q (ReplayFast.packedGroup 6 0x1f561a7868f0b0e1dda3a1c465274d1ca60ab82f48df730b428e8c248def134cb8684d48d871854c4f46979ca238521e1c03707851a1e2cd97848cdb1bacb074043808618bca4246559f1a3f2c26f8f9e8ca73ca47a184df1e5918b6346868f18fd18a6a6186391c8917a60d88ac085a31dac3b4865905a21d5a2f1c571065a619a272cfc707d71d9c3b486c2877f15dc2b484d10ae20f6c2868fc11ede3e7406f84b509be36da179c76d0ece1c1435742b18bbe1d9c3b487090f9d096e5778e0b07f6381a105c7670ed21f3a0a5c7070749036633b86df0d2d015e45a96188063072438782c90bd2209c0fe4003866e0cb419980310296083c105805707ee000c32d8f07194a096c1588e13080e03647cc42b187ee3c1c32d8337065a0ccc204840501b2383a12dc3f71e0e196c19b832d0666381c7b5840b1ece0366a3a919509fa397a001c0570006052c10780311c163e1c20584091f0603647b1405784b6000c79480dd00ad096e12d80570296082c10781cb0cb602c4314862d05e6107c15880dd1e423b0c02581470bc654b45a842f3883e0bcc158c3bf05623ce21dfc0d30dda11e474342f3805a037479f881b0bc63cb4ae288ae85631b7c23b8f3c84b7096c02b80dd1e49096e02b80030296072c31780b101ba3ca20a9cb0d160e1a4c56440b18eda1dac1da8d6480af000c0a5820f00621db43b581cb1c2637fc70583b50cb6181c3148e170dda178c45688bd1a7a37fc7098e170dda18d433b84792cf637aa001c14b041e00c40588e131bfe18e40a980031c1e015c45694c304b6381c65286591c4a137ca63417f89a205fa12dc0310162052c1078e130c72000c707825f1bdd015eaaa98950bc618244f88e068007054c0a5820f006202c470986391bfe1da406c8e070c1e000c43288b3292e588c3318e171c421bc437b8e288007052c1058325065a0e7c0e5876b0eda096c018814b041602c41078e1302a6146406c80571be60ac471280030c0e37fc70183931429000e70398951162210c31c8dff1c060c9419687670ed2081432a8e1b0dce0e7c1c9961f298e000ca2484e50b160efc3c887491a4e0bdc179814f09810efe6aa84951af9015e0a9814b041e00c40588e1300ae587a12dc14b041e00c40588e1301b2381c0a986391bfe18a43168e21120622bc4438f351bdd03660a5820b064a0ccc21180d882a7052c10780310162384c105832506660fdc1fd83ff1c0e383c06cd3ad099a0adc12d40b18162052c107841e8163052c3b6876b0c72100c06c83b30c5e5394750876d0ece56442f186dd02a652640588fba82a71db43b380b11e71036620186390296082c1f581531e423d247ac865303ca077c06c963d0dba1bc41df40d9805a22bc4438ecf088a03640698e3f2a6639da0a9c04f2416054a158c5010561194e3b587671a41054e32981531d4d194e2018639009e0f8c43387f500ea00a4753442b8ed61da432c82db0ebd0fae2018639009e1f6a158c76b0ed20ac21dfc42b1ebd0ac632c875483cf1dac3b482b08297052c781803101ba37ea0a5c0310cda18ec0f3814b1bfe1f5445694132c3237ac50f82bf298622bc37d8e210c1a1ca470788d11c160efc1fb84050e86381a1dfce21057e249c712870f076a383c44381c90eda1dac2b487670aee072c1f58ca50c0e381c2688629075612d470b88a71b861a1c1df43eb857e249c7128dff066e0cb432982751c362d2c13283eb1985249e3b587692fb123463b4805907fe5684a7595d51c491ca6336803103ce052c31d8dff0faa22b4a0996191bd6287ca6188af11a2221c4938e252afa37cc62f8e0b00b24f9470581650df63884387860d064a15a43b48def031634fc7038d4529d61d245998bd701da03bc3944d4587ee51fc24785509a7f0fec79a4c5f89fe12245a5cdff066e0cb43b482751c360994674874919ad287e0fb95b104ca3aa47054927924e0afc16995671be5249e3b58769124e23cc705968f1c3527c63b687670dba1bb40588e168fab079c01887d51c0e18bc336863b0eda1d9c4f895910bc6385c36e80b093e3079c01887d51c0e052c6ff866d0c760fdc4f886610c1a1bec71049f18dda3a0470b47d58062079c6ff866d0c76183cc4a86611c161b9c69e42b18cae13f43aa41e78cda079c1588403009a533a158c1e7282622b440f88870cda052c15887d50df627c47928f2d1e763cfa4f8cf770c765ad4330840b08121b9c69f48958c1e1024adc47d58ed61d9c4f887d5112927c63b587670faa18ec50f874313e2103c7944a1faeda3a024f8c74307ee103c4f88f8a8e8715a42bb84d527590ac60f39413115a19b431d814b0432072c37d82b10766010c317889504b6108c744830728fe35143a188df8dda19823a1c337065a3e2c23b82751f76353c373826519c10ac60a586fb03ce504c456866d0c763ddcc1e8f771e4a3d8c23b96331ee5079e026866d0296086415883f70816102420187430df62d2c0f281e703be0c1c50f8f251ec64a9446f4a1f912a51fc1d98c5f04c2072c7448d452c3238b423b8a1e9c5b353c7344d458c7607243b6857b067215c42b48f291e7e3ce4a6684771e863cf46a7870f0dbe27cc33b8a8127f52d2e5a5825b1e492d2e952825b1ec6237e23b8f7284b73c040218337064a096a44ac60b0c1a3f047428f908e87) (q (ReplayFast.packedGroup 6 0x274c4f092c504ca4bf24f0c5f9002e505ca38483585220fec1d9883511b711fc9c0483584c20bdc1d9829107f64dfc31c8461041e1b7c33b8835258a01644a1483587664dfc108820d03fe4cec97e928713ea09044df93e106aa0d6c50782eb13c1118624886dd001e0fdc00b820f01060bdc14885f908c21c0423e883507f64c5c9dd93b90c7e19dc6a292d50422083494a8a7b1cd6204440a88bd11721b1446d8261223a3294a9b4d458c7e351241ac3b3001e0fdc00b820f01060a449be92fd27024dfc31c8677106a08346a292c4906b0ecc9be85f9003a20d4aba984b06c2095c9f08329296a30c4652d7d72fc920d61d9937f250e182c886979303b11186c2a82f78522083c1fb8017001e0074341807f08c2119404182f305ee02b4c2588350dba1c1c11d825306c232941fd9317277e330ca1485a331260e6450283bd1411330e2b1818a994b0ecc9be928723be18e430880332f29118665284610e0a37ca230c3b7198611841dc868300fe3294706857f08fa34fc88e80cd2321385627390d69c1b17fc2f88767064a0cdc00182550d613296661846105220ed41d983fb313a329423e80cd22fd330e341807f07ee0bcc6618df3a62e036c88e4cc385220ed41d983fb313a036c97e4a4f874e285241ac3b5076628047cc42f78bfe17c435787671be50bce2f8870505e637ca148c20f076a0a44967930b041a4a3410a939b07664dc4527881511720bdc30d8f831f020fdc41a8e0d273a09044df82591c2a12846b28cc29c2b0ed47c18f81076e0ee422284632bb238542bf4e0d87ee0ed498582f71f063e046f9846501b644526f9c4a11aca3832527c3b507664dc430d8037001e007452742f7876a0ecc9b8820f05224b3c10a939b041a4a3430d80372616003c00e82f7149f597c455989f222a08ec72842f7801e0fdc00b820f076a0a44967821126924c2c106928d042a4e6c1d993710dba020c09b861b102e204c42188af0726198417b8635057e4e7c1388e3e906f18d44f94291876a083c1fb8017001e0a449468df3106e4d2404183b526160ecc9b88161061a491c02a8a4f274a0e6450a4a4f8e021c1c9cf8a4f273920de6f983b505224c2c17483b5251a07bc1d9937104420e4c36e861b006e1bfc382939f273a09941208837313d37ce148820f07ee005c0078df30106397c0f785f90be22b7a72fc3b51f063e042ff85f90be2180c186930b141e0e640e293a51aca57f2728c0ad08ca4e7271fc0d5231137ce1da8df31a7e4e6a6f9c3b51be64c2a70ac47b273d37ce1fb883485230a441da820f04364e6c985821726923e0c7c083f7072620d406a8a0f01b646241d391151aca128423e985c906b0ed47c18f810dce1bc4376939f274a4e746b284a108f61184a144291841e086c10b83f7002e003c04181370dba0ed49cd863b07664dc4307930b269217c40078393052207b4150948a85230ed436e934926164e6c06a9189072618ec11d8df3274a1c04383939f273a099433b8291300e20d26f9c3b526161e9c06d911504a66152544c3fb25f929f61aa95f094f74a5412093b8855f08fc88f420f841e03741574a4f8482628495242af855e083c1da83b3135b4bf41fe930a855f0ecc1da820f143e0fdc2fc85f10cea0abc1d983b5041e287c3849841135a29f453a42af841e0ed41d98a1f0e12610438289ad014a0aba50fd6cb0802102c2039372841f293c10787091be629ea107ca4f135a0ecc1da80a530822a241078df30e0a0aba45bc5c30afd0abe1db83b914ea14842938a6514ae1684a29974d064628542bf87b30b862a52107ca890ede0ed41d98a4f0dba17c4007801d2102423c53d87050dfe5ca484f9063214219dc1579041041e523482a94a1143e22dc46d80ab1fc10abe309803704820abcc4f4df3876a0ecc71f8a9987f20ffc8414a89935a29d41da83b33082293c53eca8f0f721eac50a97d3152929ee1da83b32da529762ff85f90be2180c52e95fd14f61ea453e4a5d94ba1ebc3d58a8694bb2a243da8a9893bb12ec15589dc949f17c42fc83f7149e0ecc1da96e50cea4272527c5f10bf20fdc1da8a4f07f23852527c3b3076a0fdc2fc85f120fe42041ff8675210529365268a5d0a3a293a661c00f003a5bbc2ce80aa935b26b466183f908020ecc1ff8df3210538fe83f8e2d880a4242661c497135a0ecc1da83f70bf217c4661907f1c2b101433a90909c1b17fc2f88e2c998726b41d983b507ee17e42f8840b080e19d49b949ad87660ed405289ad1c1a330c70a4e2dadde166c3574e159aca123c1da800f003a5bbc2ce80ab01ae4452661c3b3001e00741fe8cc30b32167405580d7221938361da83b32dca37cc84e4e0388fe42826f9c3f70bf217c424b8674935b0ed41d989ad1c19290e3468a4290b319dc42c4deb8b7615fa6b2c3b70772175c2ee857e994b0ecc6524d55a82a467a6a7c7090ce9351602c82652bee4a9269fc3f71a7b17e42f886749a431654b638e2a998716eca144ca59ece3d94a144c5f8ed216f4a144b4b89760f12586d31f09ce4892583c5eb0bea1aca577c2c304ca07da469c619006e234cc474ac180962b02564c6110cc52b06015814700e9287ea09968e93e30a8439e4903894e5f2cb7e48d186ae5b52458c5bf0bc1206e40d80dd01aa3ff240dd16501a2418a3edd5c920c9) (ReplayFast.packedGroup 6 0x12ec52b49dd86660c9400182bb00063bfc1d98f7f07723aec26c89dc940b08747db49e1923e254c0db8a2093a70edc1dc8fd11fa615fa4e2d49f0ba526ee0dc89649207286c51185ff0be20edc1dc8a2b0d5e1a340248c5f0afe240c51744638b361d9c1db83b908c526de45896f6936726cc06b80dd21f126ce83380db1fc926ae06680d11fc9268e7ff80d7218925a64b481a3133126160bc859d18bd240e3d48fc68dff000c7798fad1f76394c9eb8f3888c705ec4f044618f522a521caca4315050bde17b8a3d0d2626fa17bc68d0d1e26ca107c493019d074e586930a819f28a402bc017001e0fdc107808308c2074c1fb85f90be2015c65282f680af11841d983b51612015c06783f907fe3dac0e9830d0729118602b8a750a42299402b846114ea14b449a446183a6015c7728a750a4e295c4ca8f27034e259217cca7505e706c44ca429187025a92067c3f70bf217c40678e5b05e6033c652820f00ae0ed400b83b70766118410d8291005e074c37f8f29261e43cc23182f88dff074c23080cf041e329410a8d3f0e121bfc71c89d905022712231d30f24de09148794291819e32941488057001e007405680a908c628540bc83571e4e0e9c1cf832d1aca2932230c0cf194a11840e9884186aa5b82230c0cf0436083a17cc447072a26cc4dd846d0a4e167c4db42f3819e32941da83b32672083c97d8f6105220fdc00b800f0106086c09b928523ba0a9417c884110263e24120823f26ea442c23282f2819f0a4450a80cf076a0ecc230800f07ee005c10780571612020c7b1830d072a088453d8a750a4e0ecc1da92fb001e007406d81b1221602a41ab8f2728722612230c3b3076a033c10780571612085c0e983b507663d8c1ca8a750a4e06ec52b8f2712c90e566b283a683a70a4450a40cf841e0fdc00b800f01060ed402b840503a64a3c02b84050522083c2f883b5001e08341ca81ed019e26ac23096953022253404a911688c326ac1da800f003a28140568099222d033e1da930d25a20d4ca1c9753076a005c007801d0192462c13189a3051a033c4e98461222d0e561da8057080a4c341ca83552872240c06a918a93eb0dfca6a4903802e0074064847f0e870dfca204395876a015c202839501b6445a1cac291076a015c20283b307720e548f69465096e28221cac291001e0ecc1dc801d140a02ac1de8c891411074e1da8057080a3e1c1d98b090522003c00e861b006e4c340e98903222e0e5411d8e6b1032216c3a18a0501560ef4a378a088e8711140538463078a2a6ca14852712f616fc5054395876a003c00e87431355074e1da8057080a0e549a581d325a2003c98683b3161200744fa8d4504761d0e12087430159351600780370c360ed42028f87003a39ac40c885b074e359453d89bb015a149c22283c494f717e400b943b0fbf1f7ca3849f5876a445c481c3b501b64c321cac291061a28520e9c1ef03a60ba411042f7ac0e19d2148c05714f60ffc4818395076a0ecc4fa8b091ed6359417b8d45052127d61fb89f5072935161c992fe94f70ecc48183b5072a3d847b18d6514f64ce417bc20f07ee005c007808302c20bda53dc3b312060ed41c992fa949b60145264903872239346a2800f07ee005c107808300ae10141fc8395076a29ec1488f8702c2359417bc90305ed35161ca805707f210141fb85f90be20ed41c98d4f2619329610e820e872b015c10783b5072a08746528d4507f210141cc930c9a8b0ed41d98d4507fe0e6497d4d4587324bfa652c3b31a890e5602b83b507660e54652839330bd35166a283f907fe4e326a2c3b507664dec20293aa994b0ed41d9982c949f16fc507c59d0bc1240e02b852114e90e5602b83b5072e0e541cc92ee872b0ecc1fc839925d90bde02b83b5076629d453285271206295a148c3b305220fe41ff933c85230ed41d9934b080a4ce202bc291041e0ecc17b80570436085410e8d45072a4cec95e935724fe237c41a8059102245cca0992a51be50e566a28ca5041e015c10e821b05ee0a445278e0d252e4a7c3778395141e1bfcafc9298941f0e9c5074e0d8522293c02c8d45194a0bdc1d98e0d270e4f1c46f88351022466ca0992a530c538366a28ca5041e015c10e821b05ee0e547068241142a5f044e24e0d9a8a0e545278ca5041e015c10e821505ee0fdc2fc85f10cea285437f8e39278209944ec4a4f9a8a32941078057042a4b7c1ca821d149d37ce23f93589a8b083c02b821d042a0a4497892b300b235144089413298656c442b82bf263e4acc32380590bf2180c9f2875a9a8b0ecc107805725fa086c938821d25e239948e34ca580ae29ee1fb89f58bf217c46a748df848239aa41ac2413145118624880ac80af118414885f1076a003c1d9801d106a0fec8bf80570476237c94381ed25fa033cc4e80ad2d26604246fc05705ee0ecc148883507f64dfc12092fc80af0a441d98461106a0fec8bf82f726fe015c94389f511560a4417b83b307f6237c9bf49f5876600cc8ef40578c160a441fd8639041e0ecc10692fd258a1bb402b48df8c1618e41d98813115e237c97e4835a62e118406a919088c320d4230847f2775118641a82f727721184371931688c3118454149e18b7e15fa41ac461001e0fdc00b820f01060ecc17b8291003a0fec9bf8835019211f423f93810dbe)))) (q (q (ReplayFast.packedGroup 6 0x118453a8965076a070c00780170e86118453a8809003a2a0c54a89d90ffe16c41bc82890d82232c9fb8394876b070c00780170e8617fc2fc85f1076a0edc30185ab178e171c245405786fa015a067c5b11f89005e00783552ea6003c2fc80170fbd00868b69889266100760078355004250e400e40218042118453a890b2efa12542a880ce8043118453a8793001e0d541da8021002e25940bc890b070261d42e4878b02621c1c24a86950ad6595c2a942f98f8252a20f6c7ab2e4d015e17d912c801f118453a800f1c7d007623082f8801f17fc2fc85f10c06216448f8357001e16ac5e381c3076a5e840c5400f923e4fdc1ab8859061a11840e185f90be20ed400b800f076e007402b818b015a158cbb481ed0b5a122c06487cf283d015e48f88590bf217c4007969503da015c2d6c30d07660e9c38497e480af247c02b8ca50b5a4fdc4b4835710b20c342308a750f9e5efc4c781b112e226644b9932d1339263e0d8898e92d30c344a9c7a7074d214e1bc88528b57070c00785aa923f1184565485986fe0c342308a751a8a25923ffca830f5e2a5237fc5870d2f5bb43ea461382ce058428944e5951e279c3928a5687670d5cb4042f78b62052e348932c80af1d9c3b48461076629740a5805714ea0bdc24689af145628bc51185b10d1e4cb4b7b946113990bde3b3876908c20ecc52e85ff0be21ac417b84e487671254248814b00ae1d9c51589af076617fc2f886b712a6286c34986fe87670ecc3b384610bfe17c44b486b10c26123417b46138ece1da452e84e58f9e3f1a1d9c14b00ae000c3b3876908c229d44d786971a7a1c243828eff05e73f1c1208f46829715c42b487670ed211842fc814b085e0ac44b48a5d24b20bca0a5c325065a1d9c2ff85f10766052c35843b389ca11140018325065a0ed400b800f0766271c30983f7123d184e222800303860ecc3098f731e4a3b9c7b586df048226fc24d89ae8c27000c0e183b50c261ffc7c68eeb0dbe18d42ed46138c26000c7d78eef1e621b8c7b6824110b11ffe3098003038618e44e98ee11e7a00dc36f87fe93a7184c37685db0ffe000c01a8e96938f000c0e183b507663ce47c58fbb1de63dbc7d686e70c7e00dc30d83fb0ffd25ee2b4818a927b0c940c544e5864a0cb41cf846109ca25a44a98569289e139424a8a75127a15c419683b5001e0ecc3c596e32d1638344f04969864a0cb438483a48dff0ecc7b783b51f16070c7d683fb0dfd254e007801d015913962ff87670be21adc3b48a5d05ee139248fce0d1d3a08441cf4461841e177c230456b866e25a2230c20f0bb2118478f86830ece083c2ea807f2851118624b897b10c6070c229820f0bf217c400b800f0c0611842ea82f30e76150c92c80830ad6254c0da891e8ad70ed41d98e0d285215ac7da497b8386114c10785f10c06151439d84610b760bca230ca8308c22a3a4a6c9fb152a1d2453242f393ba274a0e1c1c314ea125c1794907864a0e923cec3032875070e3ce8907142a070c49a49078f3a173448382f30e020e941c0890a920f0d5c483479d85e61c04c4981c514290ee61d983b914f51a5e51587ab145d176e30780370ffd11ee3e0945885e711ec1798c5f138e29342ed8df912f61da44c285bd0d2e1764007801d0152292234bc59b13ea0c8ca2945db938e11ec179879d0d2e176c53a8d65038a06ec4a646978ed250a40bc8b0d0bbe1a5a526c47b18be17fc2f88a4d161a1acc4e3848f0bfe17c435886b308ca511434b4a4d8bfe17c46f986b2938f38e462f847b05e617fc2f88a87138e3c7c24786b2938f0bcc23d8e39138e317c5438a750706180c49e8f410b9638243c58ef5149929262ff85f10d620edc1d98a48950f17fc2f886b130221da41db83b312ca29d42de85d9149350a423682f70091271e23d8e390f8e29d4c32893c933325c4347899885ef0bdc54389c70d2229224b2c1bb12c938e623d847f2b4e38e2726d6651022237a71fc1c11269317e23d847f2b4e11ec62f8e39930a0be26fcd86508f5317e23d82f31596282472685d918bd2b2e4b281bb14e928261aa96dc93eb166c62f49698006095a1cac395151d240e4fa8211287511ee2fc85ff0db60bcc2f8847b1412177c24985d9091e5184481876728520c8ca2995bd2dfe3932481c5d90bbe17e42f883b50766240c4b49429159619d47064acb864a005c00780832ea6062c56549698bfe17c4357804902f23934b7f82f712d1282653a847b0bf217fc36d94611bf20dfc49e8357074a29d449e8a090f9d383612d98a49bf317e42ff86db28c225ee4bd8a749acb1e7450487d885e717e42ff82f30db6083c53a94611aca242cba7897b838a25ea6f9c5a50d6135962ff85f905e61b6ca30820f127a29d2179c20f14ea6194179493d837606c449e4d4586ae0e7a485c1b10382242a4bdc1b112f534fe43b889e8f2707143c94b0d82f62c323c9c5c70d9e1e4c50a4ca582f2169ca144c898b3e1362586c7692f892c263e486a52e992a6e1b2873c94f7168c26c492d86a624b2526c021002e0b4cae54a43871e5dd251ed46d0d1a23b443b844c94531f5c0994a21868a5c4a505c34b285e3d42504c76702f216a4a14495d9bf23e6a496c29505f60ada483c92d12ba241a496c1bb036a24b24aec1c112b927764ee942907663df41dc8eb909b2) (q (ReplayFast.packedGroup 6 0x22bc409815f1c5200ac45582031e3a0734058862705e5080e0018eff1fae3edc3088eb1005622cc3f9804d12d9057e035806d028f00f40b08082825302dc7eb81031f6e18dc036840b1c5211dc64e84791f9a3f1c74889f3042222b478e941304d201440fc4103801e1db43b586212d461244add40b78ae20cb4b009867001e02dc7db81e71f52195c3b6876b020638a42038f7f0c421d1424896a2820701b450280b7ac023b6c03681e71f5202dc71482111e3a18ec02a8103080a3dfc23b8c9d08f23f347e38e910cee1b7c1348942820758042f140b7ac023b6c03681e71f52000c77f802b0096052420580750fda504c16889271e3a0afcc23406d80da10ac001822880db3d7c0018eff085638a41928333016e3ea40af806d1fae040c7e982b5054e1c3c67c89e311b2234c2008f1d1efe3e5431080b08207003c0368fd7085638a47af80b71f52057c0018eff00561db43b5861f0206181c75e864f1f2a20fc78e410380da3f5c2158e291ebe02dc7d4815f00063bfc0e68f1d0bfe2362036c06d011d02de03680b7011e3f5a05bc00f1ebe1e4c036842b00061db43b5832506661d0c15a8cf919e2278c16182c51e3a3b6c32791950c0e3e54310880080db10ac714806d1f6e02dc0e681031f2a02c40018eff1ebe00ac15f81290ff63f4c3158f7f08123c1c2b8832d292a619a094c0b702063e5432d842b1c523d7c0a3815f1db646547d4406d816e07340818f950162196c0368f5f00063bfc2158e2900560cb4199861f0c423f4c7bf919f1032216c79d8fa9099e46541704103801e02dc0e6842b1ebe000c77f876d066e1dac192833302063edc32786070c3e188430e963f1fa620047e38f4704ae0a9c1208c508207000c77f842b1c523d7c0ac8de8816f0afc7af80031dfe10ac714802b065a1da41998f1d05be0b74b008f952b62207c41288130fe6467c1ba8fd31f52180c28081db2bda18447db406d9ebe000c77f842b1c5200ac1968769066601b415f80b702063c7416e812900d63e54ad8881f1026467c7e995ed0c06606c7db4103840601b205bc32d06660b7c03482e080db3d7c2158e290eda1dac2b88577016e01b40348f951db6040c7eb8517058a139c69482071002100c71a86211f6d040e3b587692fa102de05b8fd70206249c7ca41039e3a3d7c2158e290c8e040c41293dd1db6018c74888cf1e8d040e78e8647016e3f5c7af80031dfe10ac714802b0ed61da43f9885b06ea3ea40818fd3233e2044a098f6927ba3b6c03185011d221d7c13486511f99040e3b387692fde566c04784b31efe22547db40b79e3a011c7af80031dfe10ac714802b0586215c40f8825102621948cf8fd3016e01ac7ca810309b502de7af80031dfe10ac714802b1e3a011c42b881f1026467c7e9882510ca1fcc1618edb1582040c7ca83f1016d040e71482d91002566c7d440b79db63c7402380031dfe00ac0e383370ae20cb40338e91033e11dc7e6827d04d2272c5f48ca9020602dc002442b9ebe0cdc2b8832d066615dc7a3842b00b6017c030805d1d2209cc78e8f951db60b7413182c10e523f5c28b84e7195110ae7af842b0bf21e4c34a82150ed60cb43b4833305be0b743258ec88e87000c3b583250ece0ccc3a1479380063bfc3b5876705420a9cc118fd28d2b17e400183250ed61d9c19986950e870accc114695811e3f5c7af8003064a0ccc15a82151e3a0b0c678460380063bfc2ffc2a51d7517e67db842b0bfe573c7ca86391e8e17e47af45ff800608847db8fd70c6e10ac7a38f5f0bfe3e542fcc0031dfe18442fc8813115e1984c4a86ed1efe32747e345f9800617e477f45ff866e0cb4199865b232a0b84a3a945c885717fc78e82150bfe3c74301842b1f520c9419683a11e8e000c19b8fb7080a3dfc23b9475193a3f343858fc704ae1b8c72546039ebe3d1c192832d07420e4c6a9442b8ed615c43b485770856544c286442b9f523e5430185e3085658a47eb4603801e07343b6876b07fe0fe47db8f7f0c9e188430345ff9f523d7c2ff8edb0c063e54460897d103e204c3a14603865a0ccc0f782dd124e07bc00185710aee1444ab882208bff07bc0018f5f1e8e0c9419683a1066617fc41188930c0658047eb82df0c8a0b0c110800f0eda1dacab8864d09ba1d343878fd30c3e181c1c989ec8c073d7c7a38fa90bfe208c421881f102607bc192832d07420cdc7ca86950c063f3413a82650e860e4c658474380063bfc1ff83f91f6e3dfc9b38c9d1cc607647e3472980061dac3b497992a511a567d48f5f00063bfc7eb82c31d760a9439446038ca23b1c32883ff07f23edcb538f7e8bff17fc7ca864700b21d949528e9108fe3f322ffd6011fae191457787651f9a122474845f9a97a3aea2f8c5eb0ea916b63288ec689cb50ac231c31d03150ee6253853909a10ede19783210565083e7499011027240a20d6c00b2ad1069e0d38b37036e2ac20d3c1a7035a2a72007c00f0bf2180c2d68179077217c4107853f130a16746c68af50eaa0edcb7485bf08c62534a1484e51f9d0ede1db81af132917c653a81c5076d16b64dd83b68b571504286446190fe21d21dcd4730be2180ca338a9b0771003e0078a15037e24d21dbc00f14290ed62de879e872b0e243d141c38b960be2007c00f08c238fc53a401d8512005e1bc96f2801f) (ReplayFast.packedGroup 6 0xcb42bb8f0728ea517416783010a22177c3ae412d81ba011e047806d008e3c0c09682111bfd04b61688f430c6e0b9c16e8337065a07bc1f585df0dba1d7409684031e5251d4180945c825b15c419698671592059445685512986137427f812d1e5107be7a183370ae20cb42bb8f2d08163ac445694c305b23ca4783851128ea0b3ca2e4047800607bc023822282ff1d9c3b497650eb9011e16e82e70c76011c0bf8665115a530c2b8832d1c0253b423c8f28808f0b9c31d82dd07d6059c36e87010e0e198479e8f39115e22b4409941303b238ecbcd804700b607e41348e7482ff18ec79683ff080a3ca47928477007a327479e8f3913e622bc40981d91c76117c0bf42e780063b8216ec0030c223b82158c76b0ece18ac6f241d5800618443068efa82ff15a42bb8666816f15c419680b682bf000c6fb82411c2d0296001815f014a3bca0afc241047e394a094c003066e0c9412a885f0ad5040e0078039066615dc04394ff010502c670d80031bee183c3b687670c6a585c2ed88af088a204c735823b0d6e18940588e20816f020c61895368163040c6cc408f8426023a052c2431c65023e03680030eda0cdc1928571065a1da4047864d014a1c2415884790e8a19d4a06827d043a187412b80b10252054c05b8407103502de0018f091dce3dcc05b8f6e82a70cb42b88e008253000c6fd8df71c36385c05bc2650dc6090462640b19e5a3c946ff84072ded029632684890dfa09cc36d408f80da0ac4036876d066e0cb43b4808f0dfa1924491408f80060cdc036808f016e0c943b487670ae21db40588257043a15dc286876b02521c243e787d1091e0c1c186982302be02941df815302fe3614b43865282ff3c340ad8dfa82bf15a42bb88a48253000c19b832504ae15dc2b8850d1e7a386c7cf865502521004639412980063bdc1208fba816f023c7858f930c8a000c775876d066e0c943b38769043a382c794802b009a02c47c5861504825304408941303f24a941308f8d0dfa5e0a058c61d0e061ac4357846504a9023e2b88577011e057c16982b10a1d01b60bf806d01623e5405b8fb7025207540018eff066e0c942b487691d763d1c9b38e6304aa063411f818316c1075610e880082ff02c47ca806d02fe0b741688f1d0c8e075216ec17f016e3edc0588f9500da3f5c32182131e3a07560588f9500b204a405b8fb700da000c77f821d1c5220047a3802b0c4223a475d8e63047e0754101d809102107560018eff0ed61d9c24381d513e23f4a0bfc129016e3edc0588f9500da000c77f84dd04263c740af8fd709be139c3a48fa91db656c410e8165103e200440995fb1fa6121c75d415f8ed61da43258754825302dc7db806d0252084c78e4129801e02c47ca80b71f6e1db43b581291f9a19247a3815f00063bfc310861d1efe39347e3412981623e54b438f46820700dc443881307861c940ed40b781623e540018eff0c2202dc7d483ff02060f7c7eb410380da0b4478e80b11f2a040c7e680b71f520ffc0018eff0c2204a2081c0b11f2a02dc7d4876b0ae21da42bb81031e3a544c0588f95016e3ea41ff85710aee3f5c286962882070ffc0018eff0c2201640818fd71d625634ad0410387fe16b205bc0b11f2a18e40018eff0c22197c036876b0ed202dc1688f1d020638a40bf83fb1efe32747a38fc70dda080c47982bf116a56c2101c0031dfe3d1c7e38241066e0c9412b8f1d065a3f3413a870b04ca31320bfc06d016e0b4478e80031dfe18440588f951d8e19447e6812992023d1a081c06d016e0b4478e80b11f2a18e40018eff0ae20cb43b4802b08063b1c2f586511f9a040c09684dd0eb20b4cc33410380063bfc3b6876710c2219440988b311562b2411d86dd0dbe1ac47e340b781623e5405b8e290806000c77f86111d42555205bcfd700da02dc10880b11f2a3c7402e806d02ce000c77f8f47020604a47bf979b1cc65a0cb5c412980063bfc308957f1fa63f0c457881302523aea081c0b11f2a0fec7bf80d9807a5a2a05bcfd701623e540018eff066e0c942b8832d066615dc76d851709ce02dc78e82e7119a0b241fd8f7f193a3d1c12b8fc70482318a05bc21100d902c600780b71fae01b43b6876b065a0ccc0588fa9020603647db864d083a188476d82131c6a181c75d821d1e3a0b9cab8800d1c520b241eb813b0a76244a06cc10300063bfc3088ebb0252204c4578815117202dc7eb84771f9a05fc22f80d91cc505fe31b80031dfe18443b687670cc227cc36e966b1f8d03660018eff0c22111422e8fc7048a0362094c0031dfe00cc3b5876703b6121c15095471fa5040e2b8832d020611e470041039efe02c47d4806d02063edc2048e2900c2059cbcd8e6301b63d1a081c1031c5211e474880d31e8d040e10e806c816302c47bf80b71fae01b40818fb70252101c10e8e288253003c05b8fd70162040c7db864d0eda1dac094815f944a181a094cf7f0a3215a42bb861f02fe3f4a081cf7f0c6e097c75d40b1816e02c432d864d1f6e040c0358129016e02c432d864d02063c74101815f1c5104a6036840b028e38a2081cfd71e3a14642b8832d066615dc76d851105ce39f2058c519016e3f5c0018eff0ae215dc0818fb70c2204a475888ad282602c476d85112afa3c1c78e40b1816e3f5c0818fb700063bfc30881291d62))) (q (ReplayFast.packedGroup 6 0xc740c6441f8b365d6a0bfc65128a619e40bf43f18066198cb2088af01e25a821f5c4a30b5e13aa1efc5b92c590f0e3ad947d0ea90efe315878c801f003c35443a9801e5a8a119c00f04650dd600797f28227003c0894333801e570217ec00f29890bce00797b885bb003c36542d1801e5e8a167c00f2cc50ac6007971484e3003cb9f425b801e551205ec00f017907ee007869a83f3003cbc041ef801e5dfa0f3c00f29ed075600794e4836f003c39941a7801e155a0bfc00f0751057e00786068047003c01141538f9e04ca0a3caa315f206d45c8412d8b1a1302081c03d07a502de3b585690ece15dc39e86b90c56134a052c6b92a92134a047c08f014a314c3468c58814b1a4c3478cfe811f340c62e86911a2901b600180a51dc238ec1228f38808f011c0368325065a0e7c0bf4047811e011c0818f87083e384c2b887690aee3cc405b812d026e05840b38ecd0a1e3ab407082111e1e0c14a1a87591f6504b602d80031dde5e6c04182111c9e00f4787823f1ed60164735881128264a9423f8fae8207011c0478479016f3a0c06a8f308163013c2008534808f023c00180b1008e01c411140478206023c05881ef008e11e40a9404780da11dc023876b0ae21d9c2bb8061025a057c0a3816102ce14441fa817f0bd602dc184873c816f01842bb806d008e11dc0af814702ce04b42b881610a220fd431980b7034d057e36e83eb02bd04b6096806c834f075423b81a702be19820a3c061064a15c419685692f36063423c940d028e2a843e694a6828f0cdc192800304aa1d9c3b487cf028e1c1c05241a783aa0fac36e8660828f069c5668b58816f018423b80b1008e01b405b83eb03ce059c383979b028d02de03680b1016e011a0a3c337064a000c12a88af102607541968275014a020c01288ab1dfa3b740db8ef2816f02dc096c927060205fa05bc8ad282622bc4098061066e0cb423b8275064a15c42b48577025a00e4bcd80b702c230c418698a70a22062c26a8b250df504b6001812d1f9e3bf49718e60825b11dc0af81d5066e0cb413a80030c6e19844578147102604b476e415f8dce1bb47cf8fbb080a62aa0a3c637066e0c94001825500c2075423b88af115a204ca0996192afa057c0528147036e597ca608e5700024a920dbc1c900063bdc77d82650cee1c3c4d088a682bf000c64e815f2ca211e4736415f8af615c42b485770aba1014721414780063b4477981612cbe5e6c729412988be54ca081c06d008e040c09480b100060cdc19681b703f60ffc1388275028e389478d8efd1f4a3f2c0b382d104ca177c3738c4b038a53620a3c06d036e040c02380b1025207ec1ff8271011e1da40fc875902be140446a8a0100ba051a0afc32d0ae215dc3c5850f07d6177c36e87070eba0e440af8167064a15a40c5950083f301b40db8103008e02c409481fb07fe09c404781f90bbe0c043ae415f9bf6386c0af94d883f30cdc196827507fe2354786825b1f3e09940fc42718ed615c43b485770e020fac7d288f32a2258820fdc76b0ae21da42bb8f9303f61c04479962107d654420fdc2711e160cdc19682ce83f315c419682d306020c143c58c45158a06ac5ed41b780da011c081812901620cdc19681f903f606dc13882b10e020b3e13a8f8d04ca313a158c27107d6280464e8c950dda3e2a138c0031dd61d9c120823f1f16391c38397fc836f1d1c023806d0ae215dc1ff81b704b60fac2ef8167059d096e0018eed04820ac20dbc3ff00da011c05881fb02525acc00181b71dda09c4308871f04b506de0368047016207ec094800307d6177c0b386dd0e021d740db839129b23bda094c3250ad604a438383eb14010b462b8857704820ac41f585df059f1c1c2a880a50a2e0174bcd42b1b15228020dbc611036d09c62bd85710ad215dc5008fa30c5623a406d855c836f003c1ff806d008e02c40fd87472d66023c3b6876b138206dc500825b315218ac3768607192a1b3432e425b8ed2326c1ff83ad0e8e15c42bb850d1f462804645870f31521d247a986ed1f3e1c0464a41b795a201b42b885690aee177c3ae8551191e145c0db805d16ba5e6ca2741fb80060c941998edd1e160ffc1fd8f0d1e1204a464e82b11e260aec78c8e9b04820aac62d4103808e02c4047806d0ae20cb408181ef04b607ecc33805d02c25e6c06d8e3684b715c4196986700ba0584bcd80db1c8d07ee3a3806d0ed61d9c3b480591b36096c3a481fb1a5a18240ea82fd0e79096e2b8857729d6363c432850d116654d41f541ef8006088a081c003020637ec6fb8e251c16184476389011d1d040e00181ef04b6040c308860f0c163b9c64e8ef284b7000c3b58571065a3b74c33805d02c20b4cbcd951b1c6e4f5c78b4103800615ec2b885690aee040c7748ec71202194477b41038ed615c4196810330ce01740b082d32f36546c72393d71f19040e2b8832d1d8e24042fd865130ce380402e81031cae5a0cb2841ef800615c41968f1b1dfa3e4c02c86111c0252ac23f8fca825b597c71b40b1808e01b4168821103de04b471281f9000637dc2b8832d30ce380416782711c361b9c9eb8de704b602c442f8e0684b7000c19b832504ae057c63b41f99c160eb431b80031bee18440e3825b07fe383c1f582b10e021c1c7108e1b1c2e1c3c4f9867727f507be16883370ae2) (q (ReplayFast.packedGroup 6 0xcae19585730f4520567f58245216d1a0634794068037161cb768f50801b1674006801b03161a04af7480da9c615fa400c5a50f191ffe113803b04411fee661878a8bf3058c2fc47df8952520a234c1790b86129c234894e8fab0d94b9547c38c3e18743c3479387aa0f5c3b6c45b08aa130c2bf475f805a101cac0475d8016001c09846678bbe10bc2a844db89b6199a1f5c51b07d518ce01a8b4a8adf100454c42478506091a067c7af019d14463de856e83a3074428843df8a720f7a1c6c38d0c650ee62cb83b88eab187caa541dd855607723a8c0031dfd1d163da87d483e307240f842cf81420b3a3a1d7af1a6d1cf63b3875083e71d8c0f9473382f65cf2394c34731211c3664097868e1754fca11423385ba08ca381c33119910bf61c482fc8dfb1874c3846d3869e5132123c34f048d07ae30e81ea8d9b0c2cc07427183a209c2365c5c305f30d641c1817f8f8205fc17c46b78f7a5282358c1af1421024e04991a304c64b9a354c76730d9195634187d72e5118162d8801c89b74fdc26d46018986538a26dc9610372068c508899102f61d9c35444c18372258222bd7651dc5104ebb288b087531f0c70242678e8e557a095d0a724a604ec90040fb81f213aa00ac5fb0be6073400680150396020c04dc675044500be6ea91b4803f007c183802e80db01b404d84c1243d026e16484db255901b697b84db245900be0e5802f063a007c0e882b2803f00bc1be89f7005e0dfc4ea826701361dbc036802f06fa0e0c1c085fb0be618143ab873d2666073495b8015003e0b24161922b25ea0c3409540a98f523f1204dc02f01360e044c8409b805e026c054801f005e0df400a838102560dfc00d80c9070617ec302875701f606a448940fb839a02e407d82678502270207dd15522d60b2489e40a9805e02a41bf801500360e04064806d01722a2c07d8289050261e44de40fb8be618148b481a30e823c9c4b040a9805e026e1bf89d481271aec010826704ca4572036c71f00da1a1c0178381132206c4538406d805e27040369697151601b41c1837d06fe0e044c8817713ee0d3c3b086b70c0a17ec3ab871f06d2073400a801f13c62a444ea8293045661dc049880d015229c404d813514c204143a481932436098c916409b8b3e0cb419584a7077216e422b406d87060df41bf838100da29fc545834f132227dc0bb89e31522275414987a90b6e214a036c38107060df40368a8b1322127453889f715220e0c054834f0d6e0dfc0bb89e313aa08ac049c76106d20cb41958293109223fc75789cf14c101b603684950d6e1c7c30085fb0be618141d4809314e20ee454586050bf61d5c51f869301be2a444fb874914c1024e35b8f27013501b635b85970b46104a017c02f0ece0c941d2876901261f3c383802f0ece270419283a50ed2024c3e787a7008e003400d806d093602b2054c7ab1521024e0178325074a27042f9802f0ece18043e686b10126123c36640939e720a3453f402f8126073c0e88359005d024e2f98605012603ec4e086d306a60d5c365873d001a072c00d80a9001a005435b8083084e10c426b40a981521952365c30d0d951b4e0e781d1005f00bc19d46cb93821b2c1cf46cd8d9a2a143488a448d9b1a4c3478a3a8d97024c1ab8a8b0d1e29fcb038961037629c232ac655048a090c93c4655a1ca090487e40fb81261b2c366835706a617cc30281cb01f61cf432a89c112621b4c8dc824123a11b4e3698241029a4132369c14d20dd195636986fd0caa072c385870320911c2e120906b0e07053449846fda39a037480f46d38ee22a2a366c3a50d97073c0e886cb06761b2c1cf817b002a007c07d8301025637c449846cb873a55da35bca8b0d6e278a11fd28125e608fc88446b78e4a294a329d1d924120a9c8db40fb839a072c386409380fe50cc1ab800d003602a40e6801503961adc36589b321f249d495a86cd2602186c36993230c76024c186808301f6472c32983f707e11b4e2fd85f3086608746a783a68d9b17ec0068015084e020c18683a701261c243a246cb8c0217cc36646b780fe50cc1ab86b7001a006c05486010be61b2c366c6b109225a5a365c0d501b6431423f81cd01b643ac0e78275225209944e881bb12891ade329849714fd194e2f9800d003602a430086dd0d621adc32990f88d6f0a344e0402f801a005400d8179015200ba354c38106b250ca34dc14f20111a6634c815102b6057480846998d3241d40a790168d3305640a691d68d2b1a5434c8141029a46ba34cc695202e04e4816469582a2056c0a29008863323b4478882d0fd6605c18c839a8d030d8405646678c0217cc40483610d5e5c72332ce8b2bb5198e4d589a28caf11dc2894655934a2434076893e8ca7258404a89c08adf1a6432987a30ac615bca2983210d01194e18e832928a6159c340464380f6078410f46338da21e9230aca9920fd02ae0088007015518461c097ea856f0a5417f82b68c0f172c1c795a704b610eca1546038c3e51522ffc37f280105fe0bf87a08bf35e2c005968a8bc716f43e383830f41176e36c94688b5b0ef4224456b8b861e7a2aecc292285155e2ce97428a6b1b54369815e809b00ac0268e552bb91446325871902bd143e8cf870f1022235c3a644db858a0b0495c44c1a45a0b0c90a407980fa01e4011442ba81a) (ReplayFast.packedGroup 6 0x2634346844908c221c4392888312ea13bcbac81011211162e02b879d12ca16dc1c0858b1172123cba48a4b13d6025c46788071469162e4b2851f89e23caa07dc05712ca264c79580fb13fa13c623f845281f7015c4b296e9119a22e202bc9650b6e0eac1d88763123e16cc07d81750b1e236443d805709e2147443588f3097e12f407c874901ea1c7cc268977125a25d2278c5b30ec60bbc44289650b6e124c4bf984d01f221ac278851f13de5ba448e40578926063cb7b80fb123e16cc3b185b70b1e05d40d088d910f621a40c0896507560ec41d6851d081a21ac47984bf00e203e4082874701ea015c0b4830913c903ee247858b10de218407d892f12a903ee2c5891f0b6625944408177115a21c444196d112ca16dc24983b1075a254449d851d01f66132456c79d12ca0eac1d7844908961a4c04896bb128259d449d48818b16247c3ce896507560ebc46c88710892112c341869301225aec4a083552d526112430c86112c921be48f879d0b6e124c2cd886f0a3214744db486f92ca1a1c38f8f1f0d0616cc2db83ab07620eb41d784bd10f6220444188d910ee13ac0bb844901f261344c0458b8b6e162c49e479d889a298c4978963115a16cc3b189650f9a1f2c3d385b702ea163c47e88d905de27e447288f7151a2a0443780a9069a275c3ce89c2915b22b44b2405792ca16dc482891501ea015c48849238ec21d1c479491f889a298a46cc3b1075e1d8c2d9888c8b6f236450985b72da229545498597089a16f40d385e30f8e1d1c2f085190a8a233448f81771252241449b85b50b2a1d84479491f8352233622988cd132523ce1d883ad1245233623f8f2a915b1f1c54948959e4e29522dbc5b7119a2592423c5bb12c116de4798965112a1e3c52a85b70b2e1514b7781750ec60ec41d787a70f961f34546859506a2211c477848f115923ce44a8965089a6134b7480f914aa298c4fc8ee30b6613c43d387e511f23aba44ac96510df05d43b1844d0926289c5318933126a16cc0d08993309a184407c8a8d0b2a234a435c7630b66234a226c48f148223cc4b288950a7e14e428c83ab075e21bc492891f10d621cc46789592d760244225844d0b221a0c78f8a58919f0eac1d780970b26112a437c965112a14fc28c858b10de2204b688963119e25a2437c8f312ca225429f851907560ebc4378877123e112c04880972d7624124b4c58f12ca225429f851907560ec425f84bd01de1c7c3438936929b1cf43fe8786929711cc2bf4895912a24beb6889648b6f16dc4c948cb87560ebc2c896c72e4d225646c8a13129616e4247896112c606d40d18497125e225449b8ee5132d22563d4889511963b94490494b91b2252c4b4896b129a068c772899a92d3114c23f95a712c6068c4c9494b929628640da81a3122e290c4bc496591b2284a4b0c59b0f9617824a6c8b912d524be0da81a3125e3b944c648d387620eb44694489ab4e1224b374945808e15fa4a1c6bf127f0e3c12d48d991b224f62478a40926b298c292893292630eac1d88f510e4a534a493c51d14c5248e1779698923f0eac1d680730819236624b88d91501244e9fb8a8c921b0f4c1e880072f19242e1e8953f0c561e1a480c03d00c2020a230c3ab07620ebc2c5851d0892118425e48d9837223644b148ff91fe569a46cc41f11b22a3247ec76307620ebc47e48ff8f7e2c4a47ec5b311fa3aba479c493144d22561d583af1302225449d48e986c2062a46cc3450b221edc1d583af0d1a5b1ca3648d7850a532a46ac5652f79234e177888509d51146b93869311da21dc22848cf8b2a0eac1d884bf01de24ca466d6d112c5232e1d583af112922e60da893889e30ec41d6874909e116de2db8a92915f027c0518061004522b6540946d148122963468e2a912b1a3469048658b6a06ac0bb82ef0ec2285c0d08861ada2259a2b0d6d90ac1216e38f8686809b0b24026482f8b8e20ba0f1c1e30cde08a23f0d7f10fc21ee43d98de28fc35fc46bf87ab1b010bbe1d783b10fc10bb642d82ed05de33d242dcaeb05d62c0242cc59b0f19214e6868dbd0e4a3762424c05907f25684ab08c42907f0ccc3c548198e0a50fa39ec45d2a7d13962e4843b0b4e07e449e84e488cf354c23397c8801b0e0c1ac85a500191cce96f82c924a51b2e1b0818c8d6319e4c0a426380723904a7e41f584c601440fa417f85565d9c0ed400d801a05fa17cc00d05f1181e00686ca80f3003403c4535801a14d22fdc00d0c0d003e006800e8be7003475e4233801a08ca26dc00d17951306006873c86eb003474a4333801a0dd2089c00d02250bf6006833285e7003417e42dd801a0bca168c00d05b90b3e00682d085630034167425b801a0ac20fdc00d0e6507e6006825a817b003405e41ef801a07ea0e7c00d03f1073600681ee836f00340db41a7801a069a0afc00d02bd008e006802283970154ad9409b830e062418e801f8ac61e2a006c01f038a003200fc1cf003e284200ac379282100365388497039e13042df859d0bf617cc0e681cb002a2b7c0c5800d063a30c424c809a802b124c00a44c1839e007c3588990803f007c26d84c1061a24c424b81c114e1130600f83552e3a07340e597b6839f1304508801f06aa072c0e7825710321194c1048258182381240cc1cf0396579c00f457386be1d02136c22b04d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0464541c3871e1d9c0bd835903861f0477a808b2bae38221e6d7ad2ed2021c17e43c7870611ea00fd7ad28365da42b2809d05fa007c19380e902250df61be83011a890ec62d48b08875f027c17e438987121d4c18140fb8c560f4202bc057037603ea0dbc5a1036e1e1a167c6c90a21019e1e683cf0a6a12fc167877329c1015e02b806714e50c0e2e38302875b01ec1bd83ab80ee008a18bc4e326f1067e2e281cf033d019e4b1806712250c5608d94450147027c051802285f3187c30e87d48183519c18e977480cf019c060858b1e4e13a449940c180ce0eb406081c5078d03062e885cf0b0e1d841d583b1075e0be4224868d0b1e030444688710896024429140c18182173c2e8858f0b0e112434182f9088a05dc18b84eb152605dc18b83d9089a010404e83150a2a260a18ac5870ba20c543ba871f1ea255b44f244eb936a27244b7851b148626e218bd46f1e4e07144d440c18b9e17442c7858708921a343b0851907560ec41d787790122112c4388877111a0c5c3ba871f28ae2a4c1d58f7b09d63a8c25c80c114a113ae2758a548ef3173c2e8858f0b0e112434682f90a475da429184eb2bca26d45288a7d10b5163e2c382f90ec20eac1d883af11ca23b4446887708960244226852389de2722226d5e502ee1134277896e889b0e3cbba844c89df0d840c343c7942659c452043ad80ce0eb41e3444d94c6146c52a43c794c60f1c28d87ab112a07145038a0328de0be44d443c7838a06c4b2783c712f23c9c22643c794c6148c290851b038a0f1c4928f27122d0f1e04f80a30a320bf452a8f2728ce27fc18e97a5078d11261d583b1075e112443b88ed062e1dda226c9870a36260a1d6c3ad0f5616c42c3876102f20ec41d784ef1e4e519ca3795e52aba0c7419e832501221c7cbba877511ca22340bb89cf089913be1d680670a32295429387791dca045cbba836909de163c1f481c513fd163e3d585b10a261d1c3ca88f711ce3d440e289da8ac3021c0b596eb0072008a277d777022e5da49e2816b010e01e451344eb9ea22792274c52914a91146115801485f31a4c465426784ce1e52033c06712c60be407d84eb14c60704274845103622422228c4e90f5616c42e281c5122e0e041488f270f162494090858f12225a5449088a908a113a63d585b10362264c7729775063a519c0e2858707560ebc503858f13b65da4b4a809109d2280a275c91312c50be603382f887d70244b9942ef8b520bba17cca63152603ec0d880fb05f20faa228c90f2f5a07e21f5ca1313263b941d6c1c112650c0e3d087a50d9e1f6217cc057038a06bc0df8a5b1312290c49542ef8b8e0be2033c9630606019c9fb8561075a03ec2d7845107560ebc0e28a0305de05dc1f585d31152226c4d4887306c25d5c22543eb92f21e9c3d587b51432381450642ef8b5e1d8417788f311361d1c2e981b10f390eb607d97331e4e1584228876109d6114452085af2e6602443b083ab07620eb41d7844b10e221d44398883111a21fc44d83eb02ee12f42e980f90e3e1c943d3840d1f5625d2275c5af01220eac1d883ad075e28c4225887111062234275817701f213ba42dc1c5140d1e763d387b90f5625e47048a188ef306c44c94561948e015c53c85612e6621822b0c05714f216142d783ab07620eb41d78091089621c444184eb01f207140d88a17081a265a228c0570b0e164451b419785fa065a226c3ab075e25e44b789810f721142033c30327ee03ec0d8844d1e4e03ec03381c512f1019e793805707560eb4a3386bf2bca0c7c18e809f2d360bf4011959f032e019c3e987e108be4dea226c0fb0f3a11344c186bf038a201c503444d81f61e7442d85a72d2a1afc0e288650b0e16bc26e83ab07620eb41a585610e4a12f443f88eb0ef21a0c35c8fa11f1e3dd422f84552ba2113472c80d71c3921964ed880712e9216e4cb885b10c3071450b485b8d7e201e1c0825a8f3b06c407d45b7871602f40cb458f8b1a24c22b0c76107560ec41d7858d0e4a15822c5c1c51425145617e959e86070c0c49944bf897e520a277c40d130513a62e98d3f089512fe25581f8801b172c0064461aba607e2226c0612f1a1452206c381003e218a181c1c101f50b863f2889d0ba503ee539805792ca113407d80572da2256a02bc0fb00ae259417096d112d50b864b296d112ca0b842f18747034e03ec2db849307560ec41d683af12a2259c2c6848f2fc225544af868d0892118443888750e4a220c436887f129213bc20684bf2eb204ec48242e181f6015c3ce85b709261464170851d145a155c4a842e181f6015c3ce844d14d2155c4ad40fb8b6e113424980fb143a249c07d844d12ca015c53481a714ce16dc2c7879d07560ec41d7848f2fc228cc52f868d089221d46a0887f13be03d425f40fb80ae03ec2da858b09d2201c17080ff12710b864b2805701f6162c27485b5100e04144fe837d01f216dc2c781750f3a0c0c90b9751063e2a5c49182e0900f16dc2c7817512ca0eac1d883ad09d6234c442876110fa2a5c42d84bc89d316d42db858f02ea25941d583b1075a069c2f1874709d223cc442876110fa219449b84bf2eb203d44f4458b8b6e124c28e8a2681f7124c07d858b12fd03ee2db858f00ae25941d583b1075a0ebc28e80fb0b16266c0d385e3132e1d1c24797e11302) (ReplayFast.packedGroup 6 0x5d043a997b492b7129c269895b0105134e01e84d292b7017403096fc8caf1704ba087530cad0ede0ef83b692b35174492864d044d24961138925043d029605284d492ab17043c5812103f125463b88dc09293019402d8226928717acb3c4941ad8a096249ec0ab2f3516162c38585162d24ee57387ab15c924e656e852715b51b6e36d8d70926f24dc3dd87b91bbd24de6bc87b51afd24d66c087af1af124ce68f8d1d077a346a498c5c32eb924be1ad94248a031404704470b87a218ac385492d8c9a144a495c36b06da32ba494c28516e1249e3a982e29197232c61e49258c4619d2491cd5d012e2e6a280c5012b3d24861e58436923f00f4b1a491d81660e3cc27491b88064efa48bc17d2fd924569fb87d8809b191430d804c92130a141478ae085db24241768d249197232c6124913851e0a145f94911851e0a14670490985da2422487c1df27f9242657b82f119e1241667a8d7f0e4a358a365c5110d9523d647a894e91fb1594a4048f5ae1a55721f9c22f04a9081e1f982070cb91c76256871c91e702741d8c11b0761144604e851091b336cc6cc83bd1b85234e030969e919f020cb45805b0331233619497af03cd21c608d970480f306c40dd887100f22d1245cc3bb147901e6438951506c201e4ba988b891971c9460043b18222008a03cc871117201e41d881b127ee1e5e61e87b5186d145e28b8c3b0f6a310228bc7ab0f5e30e21d8c3b114fa06c4227cc3f0f5630f21f6c3832e950fae088816c80f322e443885cd00f2542cbd6947306c2506c9fb8309278a5da42b28563013a008c08d816900c2145c6b38327286d01e643885cd2a164fdc03c43e98a821e5a03cc1b110e230f40d8880910e2307c45c8f27036221c461281b110e22fd40d8887118020fb445c8a7d10123c9c6d181b110e20d2c7a888ed10ee30dc14494ad280a1aec32f80790ab60fac227407990e222e40d888091e4e368c1f68a7d186e3d44477887911da21dc1a585c3003652bc28c96f707d25ccc048809d147a113c1dd8439086e122c607807887db06c44388c3d036220244388c1f036221c445383ed17e9229e0d88c3e87db22e479381b110e230940d88871180221c42d888a7003614641f64797804601e4baf43ed8b8206c440488710b9a16c4435837917fe3d4400d88e50a4e500cb7b87950f2e0fa43a386bb2bc614341f698190aca54dc36548b9836207144388c12915b06c40e28c12914f16c400d8527123522464488b2f0f6a2cd2448c7ab0f5e2cb2438c871112222762e283810f16048414887dd03f122563928b1a912354c4438886f02275dd41939777022e02fcb7d811291030d84b8c487baeea0c9c08b969b05b921c6a828ee52a31218638b80570f961a7c3698dc8876f0edcb8182b88ff7375c6e44717acfa1a7e9fb80568a23028401144bfaf3e123472443d98e2e039425843758d561a7c0af4181ab1e5fec1ba40578302015c1ec8511097e1de40c0851119160a346e5451f870a5cc2288c0570a3e0d54ba983d90302015c28f85110ef31f34c4945118e32144472081a317820a245b6451f87b2125c0c087791ad50f666e48057030221c428f83d92e9e1fea28fc51f1b911feea3087fa8a3f21c428f80568ff706c40dd8b3e8da706ec5e1451f8e322192288cbef051230aa25fcd6b0516322a05ec38b045e0d84437847b0b6e02f417e97bb281911ee08687fa830306046e7442b80ba04d20c0c1810a3e12fa0c0d4610856123c0c041f38d8208ac0f988e4830312fc288851f085611ec3e684bf0302015c1c096751dc65d2405788610da61ae487e4511897e144428fc1a3185914466e5842b08f63cac05a851f0a2237446d3831319ad1c661aa9438897f10ac23d96d1178511ee6b5847b28c21c6223dc4bf08f51c660d78c2c897f125c215447bacfa1c6423d84bf1ad21ea46b7447b885621ec247847a90f73904215471990f61c646b5487b80ae21ec6b581af185a250c23d487b90de35ac0d7893f185910ae6e481b1185a21c41c89461085521c64388dc890eb0c74b464871838a35aa437c3612f55216e26b80678ed2172ca4184ab0fbe0e3c033442b9ad610ac6e4434d869a112eaab88f4885706ec5e181b1185a06c442d8057089610ac1d7847a8897015c22587cf061a507a225c3810b96567cbd7810d089621b605194508897112c23dccd708f6369a42dc85b185921ae3d5868d0c0917ee2d387690bf521a604e856502260bf407446d39a121c946db444dae7615fa002c0050da510aebf0844c875f172435f85a709ca591c1d7842a90cb06c4616486190c2026404b8b5690c331ec04a8baa90b70e0402b825b0fbb0284b99405780ae2c823cec76b29211de61478dca8e331edc6e544bf8f5a1edc6e64057837e12fa018c05700611b5e02b960483e3015c0f846d380ae2242368c057114d001602b80048b9f015c3ee44bf964212fc2e7444f8d1a113a2e7c1b51785163e2c6872530e5092e115828104950c4e36083118d1a0a24a5686f306260c44a07458b850208ac3694523869e537a288cdcb0f523742275d6912bdd12fe25f96d11ad513a6117838b02f61da42e5838d0da21b5c19d94410e320b543ad4235817a08d225fc4bf1b910f0ead683c2897f0704590447baeaa322a226c7ab1ba1112e3da8dca889303f469d43d999ae)) (q (ReplayFast.packedGroup 6 0x70cb0e87c5100e079403d86cd057a08940b982992f3a5ffc92c85470e7520964c389bf038a20940dd85cd14862e6c2e5838f27ee0d74a0b8938904b20944c349c785020a2464a49c39ad614846a94987937e07140dd97cf130d270628d8bba930f17344c387e127ee2e6a4c3cb9b1b02007c2d8941b0ac6505c9fb969504f20d74a3389c10e2e35d44c385d293830d74bba8113064e1b324c3c8991136500c4738eaf130e34724dfc1c52ee654ba4dec3811a8926de3478604936b59c40a54287939e1234023427f84fe0a1a067c0cf1a923abc5e049ab8072553249cc3030fb25fec49c483f83762f52138c2711f3520e6b4a95c72ed10ab635d9552847b0a4c1a3884f047a20e4156423d8ec22134427884511ce08f21c3c387107d26a618f80e89327002c003813492eb41540a691bc8f7b04dc3de47fb8ca2057a3ded6450ff509361d8824c85370a6cb8441b78f7a0b3c70480b30ca206da47fc54111fd070e0e195a6833f11040cf493982f6569c1c78e09016655444c9485186e2214247fc30b27dd20a64299760887f10fc9f644f18a7658b200ecb27003a125c2788b148fd31fa451a44f1965623fcb68897509e220a44d496ff0d6a02bc4d58939225d26a641489a889e35b44a928f2b09e22cca4bacb2b0f4e25d4a92946113532cc42c88ae292331d2457b48ff8c224fdca9248298f522cc2407ceaf101e064a00ec01d092e2c9a151c6932e4e5224476401d964e00747208ab6803b2c9c4da8b2b003a1dbc2df82a3158e20a448c89a890532becad3838f10522326a308ad890532b1cbaa87a730d50a8e58a801d15a20a8ca308ae285471edcbaa401d96562c544648b0315a624e40dc8099155a0a8c59a8919003a0d06a308ae4854716740c5835d16060a3cad38aed28c22c0c56983410d6a2b947998f3721f20db411588292a66472c01f82a324e923264db8ac70d22026447f8b0528c22b64464801c936f518456889bd15c61a44147841f015e26ac4db90f90d822c1caa790fa937b1efc5368ab6936b2c040d78abe91931e3c4da8b2a839f17140e745918b221a3418980cd1191245648a81329377165c26a482b8642062a2aac0990d22155441549b98bc211cc27d401d803a15562aa88c88f1b0d8c355861f0f1926de58281b9155d1856bc88a1f0c2926d658087b1166526be144890915b126ae04c8097153925d63e38b32865f25041978974935351845cb491992322c1459787b71669246648c87a90f622c0a48ccaff0f5a2cb230cc591123105fe30c817e934b26945bb80f11751269607680ef19f5268e2e687e092ef25dc5eb455f8abe13b24d0c10101fe300a4cccbd50f562f5a1d0c32107410a1e1438b5a932f0a3463649938ca20f0a4c6cdb91a49262e7578c088297052c4b8d4612a2924ee2e69858926b06c455f48fb93162632448cbe30d2630e2419c38529cd181e68b972718b514a65a1868d168d09b63d3945f04cf173449a8e990f7637820a5c26702960704571414baa62052ca8c97e10c0e01e40e08971132d052e0a5826783822c520f6c1b103822ae20a5c14b03da070457341ed829624eca9885b100f209b4bbe81c115c22b5c56287af06ee06ec54f835727ee3c9c0c58ae50aca07b445488e50a3214a4a01826684db06c40e08ab2829724eca9889990382052c9fb8291112202d41368b3500f2264a136d3f700f2268406788fb106609b41898ad293432cb4baa8ace8297070459981c1127625f42d881c1127601e44d0814b0b9a54aa4ccc1c1133224ec0e0897d0b6201e44ce814b03762aa24ccc1bb155d25de3d78bce9277266449d93f712ed24ee4cc953100f225dc0e08ae512762b9c56285b111523c9c24a852892ef07044bb49a183622ac24ccc99927ee54624cec1bb1539266e9fb94a4933301e40e08093132f2cc4baa8ad0932b011c7454993aeaa2b524c8c1bb15590fc688a90cd21c243a488e910d0c8e0fec1f8498f8d225b6a4c6cde10f6a378a4c5c7af0f56377a1bcc3790ec6262a4c4c099012e2d72303c5a90c0d25aebf08c3e92731a343488ad28a5b1a343488be68a5324e42968529198124de05a97da897f15b425f417d82fa61ea189c7a90625098e131957488d31da42344055806a57a2018c055006124663db8988888725ac221490182f261fa033c17b00cd2206184816c90330d6cb8d431586162202136c28304d9044608883148fbf187440c476b8ed61f7a302c7af0c09199649b94ee882b10544804633845e384230bc6170c6517062e0866487e3183c1f843198b822462158c341063100c6322803084a7094c15840f7806603da007c5a1001d13061b284c086df0db41b78bf4839b0d7c0e6878893131a34c4149879a4e5c9c63049858d2226120e7c1cf0f15261614186f28887110c65c828d1889110e144828118d508de221823692d70a3c142828b18990cd603f896b06690316a2e80c52f79260e326850c930312542a940c5a8ba03124bfc3552e3d25f659987af1655024e59887ab16650086049802092f330dc3d78c3e92ef06ec54f49758c4a0aea4b9c38112a90f9e32383e692e32cac3da8b3092df0d54a8e825692db0c34113463d80fe18f44b5c6831c7925a63b385a1021122de3b488b68caf047432b49678c3a609a4b2c5c32e81258e2f7942092bf0784bc447538b82) (q (ReplayFast.packedGroup 6 0x2f5c70f829f11ee239c0de883e822706ec0899505002a09fc2c382e109362e8a170c5af0a42174c44c9403053f3abcbeb8b8a84ff5f8c5ea411383762f5a00ac00d05ee173413f8015019f519c18e97250942172412d8547079601f4a0694b309ae11e42549823124100560dd9461003e1724a0b827f015e13745eb8763002a2ebc5ad8b711a9251e41a38373019e08ac3a4829311ee0c6c3ac8e5c802b2f5c13f9461003e1724a0b801516ba0d1c2aa8b72802b007c2d78b5316d22e0c14686c10456044c00a8937172509fe1d781bb04fe16bc4ff83810b925184beb940d171e2d346a48b63016a0a344ef427f83760afc006859f02f60bdc2e4946108761dac4ff8381100e5034004800b079e0a7c13f876706b20cec11c85f50cfa1234400846d08f2496426580390ade2e8a13fcbd7179e2d745ea89b716e506f65d8972716b9044e19f8729037a09fa04dc33f0e510036006809b27ee290c1d781131b461a7c2d794611b86368417088ef10f2333c2e9975513e10b86b938c848227003404d83af2b3e03e4ad380b52ca60e3c52193f70ed205ec17b9461003e022c34f85af0a36044c17083572fc20cec16b94e10d76006c28d85af0b0636cc2e98899113e20c43f38c990502554c4c283731a910b8628d85af0b061734181874705c23862089c51b0b5e007c00d8ce68137026c2af85890226370c6d097551909044e04d94610abe16240068113071611ec772869e88f731246628cd12e4e2394beb940313a10e2e0e28cb48227371c6438da52eaa334a04dc00d0d2e16c4a30801f0b120e2c34f8ee52eee045c089800b0136158428c801b038a35fa1c5c01f2fae146c2d885830ba6006c44c94031d5e352a11ac6bf0716043411a82fc87170e2c2db878b08f615b44d44697801a157c0e286971dca5ab46b08c6f197e4fdcbaa8d828d2f003434f85af0a36518400f85890036378a2c4d3f70019157e1d7800d837651842af88810b1200345d48b6b13f65d540e18bbc8abf06ec2c48a4313e627fc0e1855e8b1300340578589110206ecaf58ba9177e27ec04c8ee514062ed45dc946116d65d545de97d70f9227e43ac91368b1306ec2c4869713fd162600695eb0fca5f5c1c085af0b921e2c07c85888fcb146c4fb85c9282e274a394c2eb10a11a5e7728bc28b13146c2e98899110638641bcc9f917ad003617b800d0ab216242c1959d16f22d544fd8ee503865f8c5da8bbf13ba51844ea87292fae2e12006c1bb06f2290c0068bb513f616bc0e18bbd13822d5434b97e1177100361bc8a4313e6290c006855f80ae16bc17b8b7d00362f52006c00d13fd0de64f38bbf13f63b945da89c116aa3b945da83810b620bdc5bc85c928c25f5c3c58b6b170a03e4757874911ee23e41bc87e50abd280e7728bb513823b945da89c528c22daa4f3c9ff1dca27cc50197d71dca5f8c02b838117ae518400f85c90f1603e44fc8e19110a1f9447388f91ea2279c5c64a0393fe3b945e197d70b5e27fc7728a0328c2007c5028a071ea22394a0180cf1d5e2d8a503cbd1138a2dd2502c01b17b1280e4ff8ee5070205ec17b87670b4a0d64a3085c9100e10eca15857f001212c438d85fd2c0528060e28b9c93ff07145cd49fd8a36006a4f3cbc51d5e2f62454c5d31132500c6bf88a913cd27ee0dd81c51729274e2d789d313f50bde15089eb05ed27ee0e28b8085ef0bdc45649f7837607145cf42f785420bdc3a2946113ed27e63a48b8a93ef545417bc2a113d60bda440c1bb16a91a062d786968bff0d3c34042f7a9f651cc18482a10b9a17fc17b84dd110127aea30801e91030ecc4f5888102d210c42a5499b9e820c244cd49e793ce355a4fad461182527ce4e08bc293e3322c28d8c8493df0104b8649ed809e566472249ebaed25a54b969813026927a60b1959e93cf35847578d1c8f6b161c2c18b1c8c2b2f3c3da8bd48adf5e4430a8a1f0ade38b248cd3db2756139c92b46ed92322cca373d76f0dda1b8c37393b88ddb4f0437693ba93cb4e14273923c93b72f441468b5e938b16bc4e2942690cb1da42e394b88f5f30dc3dd8c1285ef0bdc00f886485ef276c4ec801f13ca0bdc0d8801f00f22f944ec801f088a052cbef8517089e5d5461e4517a7ee510a17bc1b1088a052c18480790a2e0bdc7a087970376279a17bd7f905ee1ebc0dd8b4885ef06ec17b4517888a052c28b93f700f230f4baa8be48a2f1e9c18493f71956145a4f3cb372eaa2d1a17bcb3716920bdc5a149e58362007c60f96952885278e0dd8b468e8b007ca8a444b84560a0c22587448f73304c3dc8c3c8367278c61b81b31af1278e3dd89e18362304a4efc6c108a127762c485831771276e00f88ac93b3007c0d88bf493af2fd40d98cba93ab16242c18b6a93a7271475749d19d5e329a4e6c7b51a2d181e3038d0093971d2467849c9ab1e538238dc71b053d228e9fb87ce803f007c45181bb16f924e62f59470914724e4451830d137926fe0b0840c9143025c04a8c528bf70d5c45085fa930f34643d78d129273007c0e28cf48f5734643d58d169147007c412c1c115d51ffe11387ff2d1513962e4835711421394bed408bab4e172c1c7955101164fcca70401f930e0e3ca008825038a007c4df43b791460d6c18583b6803f007ca814825930e26fc2e5838f104a0d4c18496532e92) (ReplayFast.packedGroup 6 0x27f2133c28b051e2f8a113c1c1160507b6049843d001906ce0f693f70365070e147828b159d052e049814b00f200320d9c1c103860d2c0d982a1003607b40e2836128ce024c03c87170b5e161c6ba8905044d07b600d9504838706cc59881c50036043c0dd843d140106ce0e2801b01260034580401b8036518400d80932a2a5bd4006401b878e070400d401f83622d1200dc1c30036007c0d997e1012601e402b85af03da202479382871bae0c6c2e9889b11ce2cacc298b3083db545c0e1c01b0e3206ca00dc935036653ec7938383012601e402b85af022206c46fa8c25003650dc60041b3812600340e1801f03da26d4793869f0f6a375c2d781b306960d1a0f6c093001a545a0e1c093001a5f840e1953d012600342f481b115622af42259755012251440f641c381260034a5141b3812600345984093836606c40e180930f5e09b400f41b383664fdc13341b38366070c1bc426784ce06ce0e281c303662782133c9a30387070c1c5826727ee11ea0e1c38b03860b2c4cd438b84ce06c43cb82cb83860d4c04987a70595070e3d381c306aa06c40498c010597602c00f41c3859606c413380931802261c0e188248597099c049838a84cf099c0d8844f01260b2c00f8516889f06c4133809318021c9c00f4267afc2024c13381b10596007c22742cb86a61e9cb6a4267afc2024c3d541b381261e9cb57801e812717340d980930596099a230c64f05c50b2e1658093036607044be42cb88c21e9c1ac809303660b2c1c081b112f111ee0dd897688c3024c0d988fa887b21bc12d832706c2061c434818a8127024c21e81b30b9a4fdc3f04093887a06cc0e0846127ee024a230d879087a1e9c0d881b330ea113a21ec1b306f207043d3843d31261e9c2e695012cea267221ec1c103762aac248843d06b21e9c90b81bb036208ec05785d103662ec404c846128860e0477297bf0b922f0c3ac96e313f24482230c3590d122d2221ec1b3037626621f4cb4f18cd0de60dd8b9b0f662f5a1b5c37917850b3e6b6979a83670b3c3d385cd06d619940d98a6d03760fa20d9c2cf06d606ca1f4cbcf0f762e6a1b5c2cf0f4e0dacc3a83c7037618521b5c36b06b24fd4a7d436b859e06c43cb42cfafc21e9c702836b059e0a843d385c72ab62ce478a84c12e4a5dea1b5c7a703620daa1e5c3b12df6008a1c5c9cd1a250a7e14f8d8086e70bf40cc436b9c0a1ee21b3c3bd2ded0d1e44a82268637070458789fd162d09e613c801f15690bde185881885df18645ea42e18f521642157c6dd135d0a7e26e898c80fb0cfc03e429b9a661ef2133c2672f8d0a1e2c2801c84ff276464f427985421d12073c0e70e3505fe211894c822b108c3c94033806605fa006c1b1022a0034793827e84df0a1c25040c18a7605ca006c1b1001a2f9400680c103623092060c279092a0302088c1b1187903060d8800d186e003408a826f0182160c13c835702220a7c2a0830d2ea60fac5fa829b17b90a7e02b8df50d01030608880c085371afca28809f07d1044613c8495001a04440d88c36822306c417b800d022a09e4137829b068e0bbc1ac8583187e16c414f85d30a3237d418680812ea605c45fa81110aaa307a14fc3591132500c7e2975317e90a6e0d88c0084ff0034a214279801a5bdc0d882f704f2149c08a800d04fe30f4600801b0b6225aa13fc2f704f20454137800d0a4e160c61e8c3718023d4437f868f11da156c43b85ad2ce2307a13cd3f704df0034a7d424d8362278a124c249283a090cc4d4249a52e0abc98c4227adda1dd2104cc3f131630b20decd63077a354a08ac1c5001a2782089c1b11819043e0d88c14819f0e243e940c1801a30f203ec36b2e71019e2e180670ed205e429d955d129e521c1e79549087a0932033c3650d6d0056087829a801f04743a9400d8b9a003400a800f00ce3c9cbf088072b4e02bc03e8067002a5f840894067801e00541c785cb0ed200340bd82f700ce60e441780cf0182168ca0b94612b4e5ebcaf2825b04124fccac79575007e0104aa58a7b09ae15d4b7184db2f3a0892067c015071e019c417983905ee0d9cad380c7071e5dd41c7876902f6567cb29810d0379019e2e682f7001a003c06785cd001a0054007811300ce04543ec8b12822b02bc2e5876902f617342d0847308c201f62508479079601f44908045043205ca089c00f0b9a00342a384a080cf569c00a400f802a0e3c2e58769001a05ec17b859f001e070cb29964900ce21943b597e1100e022c1378ef506760e7408984d702e622ec01c96bc8227003c00a817b0b9600343b597e12c923bd41c7876905ee594c2cf886504de022c19d839d2c3a569c772959f0a8e11fca70958f287e1ffa007c00d02f60a1c00680150b9605ec2e6876b001e12441c783030fb202cc36a93f11239003e00a800d05ee044cacf986529c2003c0bd859f10ca12acb24838f0b961da408a8773037a1dfc42d4113802a592400681130b960e3c4f495a70a8e5b8c23f94e12b3e0e3c2e581152af2563ca1f8226837b5fec12497cc836f0454c1241138d4606da00ac00d002a044c7938ee50da5044e00680150e2e14ec08b816b00f621ea00ac00d02263c9c0de827f022600347939725002a5f5c26e85af038a09e44548495138509fe1d78112837b071463641138376044c00a89ff0702)))) (q (q (ReplayFast.packedGroup 6 0x1dbc62b88531a1608acbaa97f72fce33f2054c1c507da003203cc0031a1900fe0f6826b044e167405496d100f21dbc01f84130a8a333a01fd6e9087a1dbc150959f2b4e58741d4810d075e124c0fc95ef2aea010401f826d199d07b626e80a9044e5ba425980790e4a07b4150876f0d720a1c3ac826b2da209e424b844326660a7c3db8ce084f302a411384b300f21c940f682a10ede1ae4143826b2dd209e2143d6d12dd204dcacf95a72c3a0ea40868443075e124c0fc848909d60094af79575049909e67a888e519d25e9c657426b815201e4113826b050e0a8c13c81ed2da20ebc15642798f4e3b8c13c42ad892e1dbc3e884430d6a3b8c9978c830d1e1a3463c42a380f20a1c0f680a9044e09acb6882a30f6e1eb424b8de0854712cc150876f0d721c9424b87d108864cd2143c0a900f2089c13582872da21dbc22b8d62850f02a411396e92da2137403c826b053e1d640f682a10ede12cc35c87252da24ccc24b844284f31eb46e2426bada25ba43b782a1026e569c1c7961d075210f422183af0926096c24480252bde0244aba803f008209ac1368d631b4236fc64287b7054509b62a284d7287a088a135c76f054212cc39286b9049b41ac95b9311260a191c123c3fd13d9089e0018cdb00f21dbc05484dd048e0e4411387e10fa60a14beb875904124cda113c247044e01e4054826b0006567c07c83910542594cc21838f06961dbc46b884d10760c0c3a388971a85091e0018079048e1dbc05482a109ba003479386b910a65f5c3ac8209137a4ccc4df80dd217d091e0019833044f000c03c876f02a6000c03c834b0ede1d8405482a12ca604cc0dd87a70bf63c9c35c8853044e10f46d686b5297e3ef447298492d99089e00181330f4e34bcbaa843d18c901e603c93f719cd01e60968497025a089c03c93f7015239041d7833f1bc6377c64c8db30f621552113c0a9025a089c142959f2b4e390405a80f927ee5ba412387a71625091e6a5836d00fa2134418883b112e1d1ca7082ad1931089e9fb96d11afd07b621e80a88377000c48a407587ee01d2096c00327ee3762054c1ed037604b41268227187e2fd43d680a9184a51bc12340a9844e04b461f85b3037607b43d68bf5049a3d4447294030152125c61b412d849a125c113824d037604b42a2946f0aae1e9c5fa824797ca5d542478c1e825b089c0f68913049a06ec26e8c3706de2fd461287b70946282c0968493183104b66128f5111da20b4475887f0b1a1c9437d812d097a0a941de95ef048e307c0538be4849b000c6198227835e07b60f6849703da00340018f27054206ec3b786b910a60d5c26e83b3049a57c43ac8209044d093626e97e10eb20824999422781aa036c06e91a52266089c85f4209800660720f6c1ed2da232ec0f696d1182607b4b6880b903da16740dd876f054208243e88e41049a1514b77424d88861dbc48286b922d2123cb2d95ee841302e40f681bb0ede0824a3795e50886123c35a965b049a459c63586931ab50936221876f0d6a596c8b3868f0d1a319a104c0b903da06ec3b782a1120a1ae4720844322d2124cb7b848f041213ac23c931d260a0fe4988422780b654da104c9050d7245a42ce818b0bbe11fc43a41ed8376000c3b78d7307da054a0e2c003165107060d78c3c83774fdc61e81af00f104463df81108363000c66d414b800636f2089c8db22fd0446b928f152e5218942d481790b7a5deca47874109821c5423883b4821f000c099407980364fdc03c40938006376a03cd6d1003f000c6ec401ba7ee35fa006cd73000707140dd80032a32000c4b8800d021e000c0e0801b09ca24d200dc01b02961dbc02b835704da519c58d401b836209e2006c1c11602000e0018093001a006c38c801e803707b4001810f0362024c006946f184a06c404985870ede003403c80570b5e146c2e988992806006c1d982088007043c0018b9b03da024c3b7800d00f2015ca37880903620d842d785870036302c089851b094609b42e98bf91132226ca01887d2f860adc38f84bd092a0d9a001c10f00065d1c049810f00062e6400d8b9f0ede003403c80570b0e2d9443589c51726148424696768007024c3b7800d00f2015c2d78587003651bc0d88111017a044c28d826d0ba6000c44c94032f850446049800d10120f1c0f681b11822302c17089d6821f04445ea810f022217341138afd294a0e0470f4227821e61e45cd8111a7ee04440e08b3082234fdc0f68110821f0b2c225810f173a07044c8844f0499043e0e0810f044e17a45968341038217a41a3835709ca1a7c0e08093050e2714a338b22821f024c006946f101201e46d1869f021e0de40f681b1012630e45fb8c271389043e049800d00f21a7c404946f1b4635ec0878c2f0636271465e444b88964fdca8c94fb089f024c38c800c88970b2c5cd81c10896367446481c108962bfc00d85cd0caa1812225c1b103da304a18dc093017a0032165c2cb0362070400d831b03da006c45343c78362070400d8b0503da305a18dc31b15850e2e3a48c08800702f4117836102f20ecc5fc82ff2cfe000c41943798126003400d893a868f3b944da431b8b92006c049831b07025f6c9fb878b017e2cd417e886f00190c6e00d93f71b050b2e00d8bd68367240434f401b8366006c45641b3836627aa136c5af0126) (q (ReplayFast.packedGroup 6 0x5434f87d90fa6030404080cf0b46129c29d8066819f000c9fb80150d3e1f4c52180c101021f643d380bd0d72214c067807b0712610c00d936126b610149a1849107a5033e9fb80150d3e1f4c52185c30182020405e8163019e00f41e985a72c9e116403b817c819f000c0b188530d721f4c2e187d90f4e033c03d80770222610c00d936126860fec9a78e9d09fa0e34a2e41119f7e2594493829d0df21b2431881d4819f000c42986b90b860834493984300364d849a192f507f607049a784fd0719030600a869f0182000c11e80150d3e4fdc3e98a430f4e02f435c8853019e610c00d907b26c2094c205811084a7005434f80bd27ee1f4c521823d0f4e05a400188530d72047427f9843269e006c83d840326c108f600a869f0a8205ca00dc0031aa231d467b8d931a56570c00d4235a64a41ac205931c8467117cb484207800631d467b8d93003634aa0bec17d0145078e00181e280cf134c03388f483c71ae4429936c8383000cada41778006364205ece4102ee02f400a869f2e960c34c49887107060fac28894452d561c1c3e74177802a1a7c0bb8541017a1f74793974b06fa0c34c4983270706351c0f183cb003202740e087072d55078e0018177017a3c9cba5838306fa351cc49830d0fba202400a869f0a820f4c27e8ee5002601dc0e0987910a61c0438481e312925daa0f1c70908e65bdc3ed81c581ba035480141c18f9e51143ea86ab287e094a0bbc1c1002a05dc34f41c1838202f400a869f0fba5d2c19383cb013a5cca0e0c0150d3e02f49fb8f270d7215040e0974b061a01dc0f183270e3a08cc168866b040d070640484a082ef21bc1b0818b030e23cc47e4111a63a037485140bd9c82000c21e8cde807f000c4144015802a02f401f835d2ea502f601f9461000600546c68cde802b00fcba7803f002a33d4a3081c4802b09b4b68801504da044405e84970f4e00fca30811902ee07043d88286838306bc61f4177ae521a0ca2280912e4a00fca308d25053e304c6b181050b6a128c2498d530a3a13b444288732d9e5c2c6ae40bd822200543d3826d007e02f4096c4970233046409687b70f5a3782096cd790f52360208ccddf1bc61ec46bf4111802a1e9ca2f803e817b0e142ce817906ca5c9478a97290c4a1d04415879c802b00fcba7801480370a2c11e401584da125c01f8015003602f4a308110817b006c05e801504da35e46928d811d5e23dc4739853091e357205ec01b002a09b405e841f1a96377c0968de2822306bc61f8c09025a30da05ec26d083e35fa00dc01504da00fc26e81110b7a006c2a2946f2bca02f408c81c1035e302461b8be504ce0bac347826b02ee307c22f84d68383046400d826d02221514af2809128ce0cf4a3785bd002a00fc26e8d7918da0a34347817709ae0eec22f8a3d1ab905de38f94bf11da1f9c37986bb19b2527208cc26d0222070405ed461007d006e1368111002a00fc00d8119035e05dc69a8c2505d602f411a8c8504d636820bbcf5111e21faca30817683270a3c1458c9482ef302461b828f00f9046613680150222006c3b085bd0b3a00fc0bc8d63094616347a888e513ea202c69281770b6a064c44680b50872140a00dc03f1afe06bca308c3c802b09b42ce803f2dd20e1400a8119003609f40d78c37187e309414785b306e23d4450588e505d2500c3ca81ff0e8e0b7c18f818a84fb09b400a811900361dbc35c87d1120a35e47208c6d0d1e4f8c24786b48233167408c401b84da5ba400d841f1879006e0d7801a82335c942a287d12ddd0056136803f09ba005408c826d2dd209f4143c1af186d09f6136828702323904b74828f055a06bcb748c250b1a16f43b4803f070a167426e817903fe0a8c2bf9707064211cc13e86bb0bfd0ab60d78be4823309b401f84dd055a00562a2801528ce57942ab831f06420462156c26d2dd2304c2da8177050e1d842de87690b3a00fc26e81791ac6128c2c68f5111ca223421c857f05470dec0ff83050e9e12c2143c26d02225ba40e0c1c104da04446bf4119870a07fc18281190e9e0b7c0b980a32c42098c13e426d807e5d3c136423d86960e6c11e8a2084f3000c6a1423d8ab208f2136c003001a00fc0d7988684d70a2c349809905625c9a123c003191d07ee3ec810e825b0a3c04d408b800630ca01fc08b2da2022c6c6803f04d65ba40fd82470ede04b47178d190b66272cb908e4111ee239c1d78606848f022c01f8d8d27ee345a0fdd6e90b3a363409b876927ee567cad3838f0752587421e810d088607ec1d78493004a1ad404784892bde4ad498795750082191c8338247260109ae0458d8d007e071409642278f6e344a0e2c1af180104b6045803f1b1a33d2054d7a90ee9022e0018cdb007e02a40458381286e01e2045c003007e02a4beb808b025a1dbc3f081c52d2a10f464797551b550716001876f0fc233bc688984319e60a141a28850811704b43b7803f01525f5cacf95a72c3a022c1ab8f270bf60714bb48309079a55d4a998839044e607a0e2d7e11e4e10f4c3a87a70389022e054838f2b4e567c096876f09ba05e4135835d2d2a5da4a3983cd2a66022c18183c30d420af2135c003007e3432113d4092ffe55ca054c03f044e07b403c80a900060c241d387a71866000c05c8d43101e376a113c3b303db000c66f41c58006) (ReplayFast.packedGroup 6 0x5a1c9e440e387020d5c0bc83670f16038c19d856910c50d9e2b18862802f16cc00b4295871e5c04087416985d2003414a836706d206bc08d808d2ed2022c00a96950d3e5ddc08b957502d10a56a908287001a0a5400d835d837205f214ac2e90736047614a801506ba51cc9fb869f2cfe359c08e82e3041a05a21cdd7d70a650e36237857e87130d14b88437b885a00f41eb434b82ae0d2a0eec4b906f60772000c2c30e1e143c3a6800111ba209c42b437b902e222c1814379ada20752001c003176d0076001801c82a7000c0a943718006214a058c00301610dbe0018aba86db000c6d643698006610a1b3c0032c4d0d2e0018536868f000c625434180062fc219fc00319b90cf60018a6e8637000c6d54315800614ba181c0030a610bf60018b8885d7000c58c42df8006332a168c00318090b2e0018bfc856f000c6ac42b18006315a156c00319f90a8e0018ae8853b000c6824299800633ca14bc0031a1d0a2e0018aa6850f000c593427d800631f2136c00318d109ae0018c8c84cf000c5d6425380062dea121c00319a908fe0018dd2847b000c6d7423580063772118c0031925089e67a82271a2d081e3e881efada21f3a0f4c63308fe1e62043c087309507562ce941b001d074637886ef0dd24df49bf93810c3a23820cbc31d2d5105c63f4858e8267000c65b81b916dd046e0018bc9037235ca046c003038202f408d8533011a0754514817102665de43ac872d032e243c35287d30fc24cdc06a91a8832f0ca41188196826704cc0b8c35b061661440f486cd0cd60a640f7413382e20ca412d408d838202f4299811b06b60c2cad3959f0b96594c086808d09d2587432188cd02e1023600181c1017a14ccacf810d2ca6172cad3876902f6046c1ad81df061604cc3ec83b7040e1cd43be877b0e6255649f084b1011a1214b0e843f05fa538403d940903a21b32103c3b70b96569c1ad81df06161ab415e82b52c1a53f428a825d011a1e0438141e3800629aa0eac003179a06e46bb41c5a2be034482e41c18e3202f40d240b7838a02da0d2c003118d064e00186f482fb000c5e4411b80060d6c08d83270d9a0ca405e85332eee290c5148171921e1a9ca16411b817a518cbba8532817b02f400a830b062a1a7c14b976910de027428883b100ee05a2088c23f0482090c86f40cfa70e54fc9e340a391ca5e9c5b1409f986e06945e740678ef61342007c0150d3e006c2ce800f08c65dd2007c01b092e006c24780150d3e006c007806727ee14fc2dc859d0bc21f4404f80bd0cae1e9c05181af187a307c6048be518020bac13540a39af231b46bf8d5d069e02640de8a3c813f167429f84a72bca134c23488f4801f006c24b80150d3e019c04f93f7018202f400d8067014600fc24780150d3e006c29f93f70b7216742f087d1001e027c35c87a7017a13ac08880ce8147006c24780a282234c74982840720d5028e9fb801b002a1a7c29f85b90b3a178405e80a30e121f44033809f287a05cc109827b088602dc060c0c11209028e00d84970036019c00a869f013e13ac9fb86b90a7e16e42ce85e10f4e011c05e81790fa21ad432b80cf0ade3a2c051803f018205c2067c7211aa631dc6c3826b1b3103060d788ca816f41ac0689168814735e46368c131aba06f434892410322460a033c493003500fe0c989971af1006e05e80150d3e006c01f93f70182019c3f080cf02f2557429d894f016e1d5421684210c26028a067c21d00061ae442981e330864cd408e81c101b60eb476080872269019e00180670182006c01f93f7017a005434f94b1019e24c4c21821d0382028c08840678182043a01fc003017a005434f93f700ce030404f86b910a6046c521803e8237000c35c8853023600fe3f090c101ba00fa08dc00310a61ae40878931038241ac06b80d122d243f4b4284912a65044642986b925e903069fb801b0e121f62033c0cf27ee006c33987d88037005434f93f700ce030400d816102ce04442d1955d094e519caf2894f09a60c7c315954907aa5bec45785128223000c033801b02ce030417493f7017a1ae4429811102361f849ec93cf001a05f463a8cf71b2636246ca828b06e2282a0bec405272e08cc01e86688237000c00a869f1486337a00dc0c1002a1a7c00d809faaba579429d894f013e27ba00dc0030222030403382e927ee02f400a869f0d72214c08d87e121824f6400d977d2eea0da406b913504664e5c20482071aa1006e1748305003505c611a96f68237005434f81710222290c08785c32eba556c3679701063a005434f816b0316061c08d850b2a6e5e820b8c0bd0222005434f8a43021e12442e1975d2ab61b3cb8084fd063a062c0c3965b2f41006e86093d90036102406b9397046644d204fc6bf02d6593c04f83b0822302f49fb806705d2005434f87d314861f6424880030f4e00340d78be1186a09ac60d40c18182033e24a810e81834fdc24a87d880cf000c9fb80150d3e019c06080cf014604440f640a38b46129caf2853b09a623d41f5816d0236028a067c0810183000c03393f7002a1a7c060853b0a82033c088ca432efa1f84c2181e2819f000c42986b9019e1f849ec90c102ee100c06893b508f2469a067c00310a61ae4a58984326c241ecb7b840301a24d3c23c91788183000c00a869f02e2045c66f4067a7ee))) (q (ReplayFast.packedGroup 6 0x25413341958ece0f1a047c6412c4900ee1e6848f00760c7404797a103160e040f2843c811f00ec1c0831d079a123c04783cd03ca00742ec818b2a0d051e09c91da824b05340a091b28243408c09c9034811f0f3401d819507020c740f2848f2f7a15940c5843c807700ec4aa803b0b8a067c245404593120fa404a8b9280775df4a3083ad00760c8418f83cd091e07940bd8497008a18441af83650d52110c2104045a8c205ec1e6803b064a17143c595ff08e6113c24b8459092607942478045011e04843e88a4e82430f3424981e5028d023e00e809d02410116bbe800728c20494a38817b079a00ec19285c50f1657fc239844f09260eb40f2848f043202741a98355008a51fca4d803d0445011605784970d6a00741df86750c46011410e808e8433001c1e6849303ca123c10c979b2bde10f210cc17b079a00ec19285c50f1657fc239844f092e116424983ad03ca123c00e83370232086219bc3cd0b8a1e2caff849708b21f4210cd841293608648538337213504960bd83cd00760c942e2878b2bfe11cc2278459092651841d681e507e211a42478497003a049430883652a0d04962f583d128c200744a187d1013a0d4c1aa839d015e0494047c3d727f207bc04780f181da03c45dd43d7815e4fe41eb43f18926123c2f583d1092e00742b2859d0b361434325843d06aa04841dfc0af003a4fe420643ad80760c941e6817b021211ccaff43a39a2603b41d6425184a242c437290b684a31b7c37590bc8077094401d433782a20ffc80c4251ab9a0f3422c95fe843308649d2840b27550866200891a80770f340f2848f003a5c1c01d9506824f0f44a9f83be80770f34247970728c2125c24981e50c2200ec092c01d024306d45b381b5174a2f3c5d082e1174d00ee1e68497091e05ec09083372bfe11cc08495cd089e5c1c4aa94610926079401d8125293600741cf83690432112c02280af04a201cc0da90a1213e1b8c5e74125843a0e7a01dc3cd092e123c308817b02420cdcae695ff08e6113cb83895528c2124c092812703ca007423d979b007a00ec1f8839f128211344b1840d01b60e8c0a8852b2386473c8dd91c5109246d2206c3d702a2447488683fb22290fc601d803d2aa21ad42fe85f528e21d5c1ef93f9081a112c37383f088f751840928127066e079400e856f28fe1a6422682228213165c084444b8a5636fc1448cce87474c5c544930a85af5e6cb58412182420f3424980470f4e125c3b38769074a0462090c3cd0b8a1e2cb83843f02f60cec09085670bba113c1d1844b060e0b5a090c3cd2e0e10fc1cf83cd2bfe17143c5812102f60cec239857f095a3242234c3cd0b8a05ec4dc4463836a2ec2000c645000111661e6817b29c202cc28384730bba22da21fc43f0799115e8f9814d2131113e2ec84fa889b0f342e2817b111e51c4109821107be17ac1e8856f08e6176427b444bac62178221fc1e5091e10f6a83801c88732f3c0dc8d78885b09a46704421815e0074176830f238243bc4c489a4853b03bc14e4413836a00721e6c3cd03ca0fae0c7824f849e06d414341f38d1e1ea40f98776879b547c0f2cee507d614fc1e684132eea0c741939777278a0aec0f281f88827104c1f5853f083f3b949fb811a88270facbbb9775063a0c9c29d86b9278a1b340fc440da1ee43d420290f087d7045cbbb9775064e05acb7d807b03f10f5e86490cd07f211e486543cd8036046a1add47f057105be1e9803d02dd0cbe1a4817504560254422880314690b1e04c8693058e162a12ac35b04b20cbc12a43cb8f6e36ca1e3c7690232011a1e1d2cf25ba139c90c43b789be138492a43b38b361e3204fc09f1af10ec661b87b718790ebe31487ec875b344c0788bb8875316e429f8960800b0214002439b847e35e43e58dde86d30da4c00906286d326b4203840125f50d9ec4083672616102c98643678802100c98b4333931a0a7c6b742fd889a538217dc4730e850b465ad81a317c50b2e2ca80a90e3e0ae214dc2d103460bf2148cd13052e148c14e426b84a6068c165424f811602740be4235a8c206920f7d0cf2212055c88f41cf841e3a4c34d4187986e30f43468c1e82a74b4c90e84e725d5048e5a9868f1765047e2968bdf0d1e3082071c8911839030e5ad898f175d028607f8101180d0276050889d07020d5c1d29671013a4fdcb6887a70186038cbf0836d0d6a031c0508ee52ce200741c0829112aa047c06240e3847a08c4baa8234818f0a24140826a818b472c0a690668187028414896d1018e06c204ec0a10522027408f8972813b028404e80c3018a1e3c0718ee52da23c9c4c040c381420a44b3880c32e650316c3a878f01c61c241ab80a1031615942e2977d0446518406240e381c661d208fc0392e65038e9fb81ee81431a7c00a80a1311602741ab84e50e1a061a04ec357030e5b4404e40a187025a7434f8015023e048cad1869f002a047c091886d003a5b449fb8f272e661444aba854d05361a6417d83710d72428c0a691fc813b029c04e83810142073c34f8015003a218c20685630b460cccbed97af0262038c127987502a61f142a6829b04121d648ff814d214a1254a6e415390c6158cbed93f7023e08bc1ab9467021e218400a838102a655e400e829b0a9a128423c847f07ee1e94ac794551b760dc498e93a125b6) (q (ReplayFast.packedGroup 6 0x1e1c336927c80a300bc939802524de0fec93682e71dbe15442a785d5236a1db409c801c804b072423b927708f2452c1348051011e0184bcd90dd08f2452c042881f10421fdc05d818f11a600940d691b50b9e03849084055805e49cc02a926d07f649bc030979b21ba11e4066914a80ab0ba4017803d0442017c041402f84de00bc2ab8176805f09bc24b854d207209bc2a2837b24da46d40b1921101c2059c9358137086a00bc937821524c62304a1a881f24f61fe4325805524b249e2137c54d207210d413784a10a9a40e410e926b0e120e9c0b4426f8a9a40e4137816324220874935821500f6498c0b482c1100e59c4aef829a84df153481c8557086a3b7c2ac823d24fa199c13785528ab3124400e45578a9a40e410e926b029e46d22aad26b236a49e415c82a9012a0ac22a6c02f24de10bc1fe926d0a8f4d9c06b90dc8a6f221c1e0413b827646d2298c47724ed14be3c880928a5b2314413808e805f11e48a5841d242211dc93b852d043a0854b25926b24c61374017452d81a240e228bc3910a2e07540df801c8a570e440df81b9003a07545ae45298b3a0054b7c869e8a4f49849f5920f2556038409c80f68a4b1c4c3fd452389a6358a1ecd59f01663824ad383d929f114865be81a31801141e0d185068a3b06e417f451b85fe145e0d78b3a8a2b2e540d78b3c8a235b0c886450f89c64352281cb250a0514362cb86f68a174c9c98f83ff2625141e0dc8c0c8a072d140dc8c1289ef4bfc98683f9262d13b697e83ff25f511664f29370880f12c44a543f7a5620fe4957431587ee0c521e0c3f707810f961fb83e487c70fdc1f143e187ee0f820b8c40702e110262048170880b10140b844298a4a05c2205c51d02e1100e2018170880310040b843ff87fe05c21fec3fd02e10fee1fd817087f30fe40b843dd87ba05c214ac40b02e109be11e826e82670a5409941258c761162090c125024107f632381fc84cf10a413344e98722003a272c1371c61023e028808e883f106424441cd883e07321ecc50707b10dee310837a89b7107cba2436980a2023c41088bf04d2190433b86c683fb016463881fc834f1c5c0d3805686cf05c41b4949b06cd134e29581708983344c4ae8c6a876f514c2b98786867f218438b974d00ad0bfe60581a317250b7e0dc81af0a522cea0e9c1d309c2137c9164295876e493427393bc84cf00742a2949a845f488c0e984e32625078e117835506fe0cea099d2492736138c9d4411f92522e62039c07302e1038e08f80e2823b091c18d8267061204cc0f1808d002a015c08e941b0ace158c2b29769052a0b7cb91833e85bf0adc36e810f04c2596cc0c84772b2616ac25042958612254c3498309011a005402b9769012251ccbaa972711da5c8c43b82df2d9e23fc0b84267826607b40f1c08d002a0f3402b413389820bfc26085330266023426081e304ce5d543d3808d0a660a543f044c1af9e069225ed2ed01aa45ba25cc1c315fd0a2e450828a881b05cc20644a381ca073e0b581ce893705340a890a088cf084432e44518956136220fc59b01190fae030846f02120fd21dec7db02e10af60b883fb244108f63d3810e81df03b40778c5484631d748d641bb8ade05c2046c76f011a0adc36e823107d606ec57e4231aa16023620f97d7083e5f3c046841f27ee04cea308132811b4fdc08d83bd0ede0adc36e810f10c2107c0bd8767011a0e043e082090eb2114411885c90f16096c15e877d0e6e5624aac80df08761a4411e4451811a0a2436e810f0f4e1b042d982472faa114220fd3f703490ef69fb841f03490bae1de8170853b129cb094177891e00720b8c171053a354a0b8c1711b2e125c0bb417182ee05c46cc86112ded05c60b88d9b02ee1ea4b7b85bf013a2e8c0da8b0b282e3b946968d8f1d5e23dc47388a5091e361a0b8c177053a354cb688ba3034e36643e396f705d631dc04a84671b2e1a3c0da8b0b1dc65d646c5817119f1119e14e846685d705dc14e8a091aa50a760bb8391037e06e458581d517450a2e4c48b7684934bf48ad8249188e4c62107cfd90282431a0e7c695003903d61078143039d000e001828b054603d4175400380060a7412944858352007200dc30d0616006a019c4b9006511ee1ea989707a511a6a30947088b322d4b34444fa8c209fa138d68904e1016e2ce95ef03165e6c02d819c858f116416388cb089e1164b68837088b3241422c8aeb001e06e45be4459837e2412163c2c715d602740da8b7c889f068c5be42c7a8c20dc465082c7091e3402163c44f06e2345c683849319f20b1c38c8c5a889f113c0078b7c889f06e4482444d9a26377c3928dbe88971244a90801c80c7567c03195a6856f093c15b8286887b079438b42ff84da06e45ae42b7856e007c21e830d05fd10f615b801f047e5cbc17f428183620a0412342ffa7ee14ca15bc01f05fe079438b80150235099e15b81b904cd0bfe1ac9438849f093ca90427d80a2504c04740999312026413e424f835204dc127411d85fe0472210cafd148614ca206c69900390fc64a386ec87d33784b738d48845308a4b8b821e87af09240ae8110878f30fc3d48c3c877f1cfc5ea43ad8282406a1b2c5ef0be1086610c82b0866f091c347823e852f0074247828682230444bfa4219852e1a3c689419f8b3210ec6f540998132) (ReplayFast.packedGroup 6 0x4c1413b92af0c12458498193010c8209a40478677199e207c40986d10e46076a02ac47708f2014424b8491079a526c04591610172084c13b81b080a356ec8b0930326024c2410986e104ee10b4957404f80a2013c82f86212936124433a4051a0d23fd46ff8dfd0212084c13b802f209d013e027900e805b41a40168ff4809f41a47fa84b7042600b613b8051209d009e2358025804a10041fc905f26ce3f7401387050e7a269c22e899f0fbe623483684df09420f7c014cda7012e2f0a013c02508020fe482f9367000a419c12c840107f2417c9b38fdd048a188446190690c7e009ca1f867520da193c26f904f03b201641014027892e091a012d06102e24bec9b380d721e5001600d9039000a49c401281552369009600d9039004a49bc014800524e2009c9368171003a12641434025800a49c400d9039004e49b40b88025083249ca013c02524e6006c2a39038804b00b402a804f1166009c012404f805a013c00d9039000a49c414a80552eda182c22e9274809f006c81c800524e20a5431c805e804f006c81c802708be4372012c7f3005a006c81c800524e20a540128075081e013c93740258036009481c402d80aa111400d9039000a49c414a926d00e200b430794bb288e0f0202ac00524e20154936807104be46d2038c65f0036001481c9271052a10dc31a853080ab006c81c800524e20a5402a805f881e49ba02ac01b20720014938802902b6007200dc01b000a49c4219842724e649b402a926b069646d202ac01b086649cc213926d083649bc108953b24c5006e0029271003649bc1ff927307f249b47888491000a49c400d926f07fe49cc02a821d24d501560029271003649bc1ff927307f249b4310943f24f6085493182c32b620014938801b24de0ffc93983f924da1884a1f927b09be0dec259882311160574181401b800a49c41738edf0036123c24b804b24da1014939864d0cea00149388edf05ce006c247804b24da1014939861f24f212d4237964b021211e48a5847724ee0854931827700a309a4667404b807a012a00dc01b24e611e48a5847724ee08549318277005f09a40d8401b80c2006c1fa84dd08ee49dc0029271080a49b401e8c9d24ea1b7c11f84910206020c2598137060651dc41b401b88ee49dc030800524e2193432d927324c61014017926d242200f464e92750c161b7c092926b01060c3400d811a805f11dc93b800524e210149368c9d24ea1b7c01e865f00c20b9c028823f00aa196c017808280ab5e5c26e83cd092211bc08181b3034901460029271080a49b401e82e71dbe123c025c3d5020617ac1f5402f82c20882014c00524e21004017926d084a013c939863907c6013c09b88670fea46d40148074805f04dc0029271009600141ed8071077610dc325802f093e00b4027813724e20b9c76f86710ebe01d493c87ed0fe21c4ca61888b02be0144a6b83e5062a498c31f84b324ee180c3a086790cfe166c1af83b705aa54e2028c00524e21374270875b24220c1416d8ade805f00b40278137005e21743fa8074809702c493d402f800a49c479d927907b601c41dd8437005a013c09b80750fda530c16c927b0ce608f493e83e307c218fc26e965c800b00bc93980050862105c211903924de49b4027804b026e0ebc5a8404b800a10c481c841724de013c211926d005e49cc012802d0c1e2d4400e87ef088a14da012c14d23690016025926d000a0094017927308be117486e927500a2177c24e927d0dd6035c81c816724d60e9c1cb8d7880a3012c936800508ba117c12c90dd08b60094017927300a249bc201903902ce55fc93591b5031249e415c85550552094a028c005009649b422f90dd00a2035c81c40519dbe012c936800508aa116c17384f91e0e00bc01e80611d39012e0028025005e49cc1738edf08120fec81c926f02c6059cae78477242249ac8da927b058a0154247804b010a052c13c84bb12ca49e49c784910efa1f3a025c025005e49cc204903907f649bc0b38f07044100160128051000a40e40b3802f24e6012c93683fb24de573c935921124f60b1402a805f0bbe14fc93e83a71e0e0e5c171893280bf00bc93980052072012c93683fb24de573c012805102ce49ac908927b058a01540a582eb063501562a2853b04f23c1c171404b804a001481c91b502ce49acabf810324f20ae42a282a900f100160289211004a00bc93984030812012c937926d0ffa46d493c802901c2183402a890d04661cf429f84fd21ba49d493d847708f218dc387927722960cf433b800480ab0b9c76f84c9098611d41c64051804a00bc93982e71dbe058c81c8403081249bc93684ff2ade2434300847508de51ea012c025005e088c0179273004a40e4204926d080649bc1738edf08223c1c908938f08b604ec00e402580aa49ac012821124c500960179273004a014490884ff24de0fec06c926c80a300bc939805124da55fc64e927924ea02ec2a981030bb2177c24e805e8177009429c91b502720a1a028c025005e49cc02a926b05ce3b7c1fd926f2b9e018423b927b2f360b2486e80510a7202144e782790636259422392750e0e0c043eb4085a4ee49ec93e856b0a5d014693b927b005e49cc2a985df24fa0ed437287911bc2371424e82eb1b6900960179273004a49bc1fd926d007a0144b45921080bf))))) (q (q (q (ReplayFast.packedGroup 6 0x166c1d98123015e0922026c47708f219c42228213043a188c30e861f0cde01342ec859d0b2e0924057956d066a0d7e012881a866b013c05b404d88f2084c23b827708de19c433781950b760bac222821d0c46188430e861f06be048c1248e3d015e02acab6857f047655c472483b91d160134027833502e242cc82c90b904ca1b8c6664335a32e034c851404d800a009483192b3263e0134912424984ee188c310861d12ce110c012824921e9048e23c86710cde06541758445043a187420e964d066a02bc091801d0a8a0d2a091c28d088e048a19ac33512ce4e3c055957086bf11dc23c819502f2075400e835f271e55c40c4818b06c2604a1afc277010a0d36012807320c50d2e2838514868f1e9c2ee894486874f2c1fc93b0858b0b1484983f9213d0cf63df966c86674a441fe9048863735e463686911ab90c561c28f0726365502181c73d0ef6135217fc2eb183d0b9e17382ff07fe100c84f42ffa1260a549ce42f7a13210249bc42e7a1524ee420093a685b742dc9d783fd27210b6616a909f210a101485442d585aa4dfc14a938885ab10240b893b885970b2c849909f07f24212165c2c526fe10049ba42c582e20ff49ce42af85064e2214dd3a927160ff4856420f8bee17ac58383b68247083c0a681391fb5030e0618b5d0d22048a146c28d029a04e4817428d875a46c2077c14d210902260778b5c80070f4431581032d2254fc317949b026e000c039808921523f8c82190ab05560a348578771026e000c1468151030642745bf85d902fd0a362ef81512139022609b80030112177c2ec85d500e60f442f781032d2254fc24b83a3051a0944c018e27024211c4406408982065a44a9f81370006125c1d1808908ee11e433186df09350226081969102a202241b3428d8f4e1bac128847f0cc50a26046801e850b2bf4b298532850710141fc93a683e70a0c0f94281a6124c541fe906e84570254115426f89ea563a136d141227e0ff47f7425f855e242457f422b84560a0c1a64253a0c60ff497e424388020fe482f422989ee13b41fd84052615088e18e95e0838712e40e1828d158d080e101822309c6139c8c442239bda4502101d18d233213848a341e189a607820f3d0af080a42320f0c2eb210107660ec917f23120fec8c841d983b245f4202918a83b30fe41ff9180839b429c85783ff2135072623b8276838f0a9c29041b3a86e0d4c4254177823e5b440bb811f0ef2068c5e7828d05122d74b7a8b7282ef047c3bc805f186e0a341448be52dea2fd209dc13b223a445c1fc910e827704ec88683fb222904ee1ff8405221504960b6940b2b0e26ea08fc05f034a047c1ab9753038d015602f80550a92150400a81a480ab049409d81c102ee0d5c0d9975300a906ce092813b02ee036c06a80dd0dba0adc3b781b3038f070414041b386ae3c9c1bf88d129e650dc0b383710d723f9c8018709046642ac844847907f6425a0bbc05f0349057e1468246802b005434f413b824a0c342ef83a6824b017c08f81d50a05047e02f80d882170a34147826c81b314cc007c0bd001e0336b4a811c818f079c12b40bb8a3a145c17f407580ea0ffc1fc938a80eb4ef41fd938480bf017c24b805180be01d4a30844303ca1c5c028959f021a5ba4b0e95a703f201ec0f08223016316fc1c7979d092611fc4e486748113037406d8fe0810b244465d82891af10146028807528c21f443b7891119760a241cd405189ba518403a844300be16fc0bd8ee300a202142cd83630f121784a29977b0c4a1d044d8871508e611040cc837302ca6142028d46100be01d422184dd1dc65ba42df817b03be0c2c17b805128626144bf296f101020ae446680230bee0654350942d0962166c0444051a8c201d4185844303be017cb7484dd01ba1d640f580b10bee17f456f8675039a517410a854900a102c6a30807508860c2c0f582f703be017c26e8ee30b7e05ec25880b10ece166c1db85e10afe0dd42a4864f045228e422083aa8163518403a830b00be0de4b748119016202ec5cc828916c902ee22181df018e0a246918d7b017635f2063cca3197a32fc05dc351059502c622181df051e0a1408f8ce3195a33941a187ad0595021603a805f2dd20de408c87590fa23b8c02786b900624faa03ad4610e3201c64e38ce1051a313a02fd46100be07040d882850019017ea30828080ab08fc063828d068d01463e881192136430c26f90a6809f1134147890480630ccc0dc836a805f44841fc9112805b426485283f92115009e10e8025804a19340138479005e55c47839797000e11d4237847704ee00c47fa9069209e409c134802d036237fc6fe848f0b2e15fc19f84a90852138c00e906d1f721d6a016cff520d2413c134827726ba00b482f840b05d6090c2478cc6806305c402784770c9a5e5c78384790e12496433a95bb260a18248b0930326024abc910867704d20da4018878f06ca4c1a027c17108ee11e478382772ae2001c0288497092206c40859161260609a4957402f804a11e4013864d000a11bc23b804f02e2015423b8171042600bc23c8277096600ac23784dd00a2125c24883cd063606c431e8073011625a418180b9003e22248b3869330ad00be23c82770c9a1c2492c95bb07724584981802f255d0156015847708f219340e380550e12496410986752b76) (ReplayFast.packedGroup 6 0x67215dc0d522ae45cc8a683f911be45c44088477117a03648bb41c988f2098c88283f9220d037625e92ed04c6036c88140b781ba02dc83840dd816e41d41fc907308f23fdc06a905c816f01cc0b98b2a80a319bc01286230c3a187c15d86710cde187c3108623004a0b1411f87a7008e17ac2478db10bba18f40288925016e0a9c00282d105d6072406e904107f240fa0e4d86f1b7d02de0e48479016d0b4600280dd2079014633786210c460b1411f848f1b620ccc153800501ee4a1c1c980510e4a0e6a07bc66f047e123c6d884470ce20bac31180d500a24384131914e80a30e4c337815d165635e46df839b00ee014479380f70d260b42199c66f0ce2187c3108623058a0ccc002929b251203541fc915108f24a42199c66f0c3e188415291e5047e123c6d88447054a08fc247861f14ee434406a826322750b261f58dbe858b177c11f42bb9a26136cb9a94010fa109b618e96de84af4d4c9609283106a45ea129d301261e0fe498c424d849a3da2109c337003d06ae29181ab09a630920e2c25321810316b3680c501aa03441d381c52f62084a062c0c51fea45841fe916283f34c7498883f9260906be28181af037e075455f41c983f20722129d39707fa4ed2126c0371aa9084e1cb8d7e83f307e484483f9212d07e6200817126ed07269c193a107fa428a0ced2ed25de0fe497840f78ce2259c0bb979a806b3cacad3819d10b21f42012c02501aa03dc01a8479004a084c10e86230c3a03747f98ff11ffe237c40888bd08ee036480040c581ba3ffc7f88241021e401cb3686ef2f1e031207bc02501ba00d423c8025043a188406a8ff8806b03dc3108035004a087406e907e81ef19c4337861f0c3a18843118025006a072410e80f7207a42240fc864700b24a943b2908708fe3fe2124c61f09ad07e640f8813090e404a0e4c213258e4b2c932824103924b3411e86ef0ee259b406241c984264b0c10e905108024b142ef823f0dc64b2423f80d322b1048e94988df275d00d601a80f781ba0092062c399192e25bc6bd4035804a084c10e86230c3a187c33880f7006a0314199909720b242cc361883529d220448019413254a11fc85c40f7a02a4034805901b00b200dc361883510223fb4a0992a508fe4072062c0250426087431186210ce212ec09183f9018a04dc18281f90392415481b816501ee038481241f986160c34012821d0c4619bc338881110aa121c30b9041088a12842a285d90bbe1f0c02741c98c8e0164a0994c32b624a943b2802709ba563c0e4847f214242ec0b282c9206107267fe900502ca0b241364123897600d40128213043a188c30e85ef207e414c8498487055609044089413117a036484a847f1ff607d43b282bf0bce191439590990ee2546c84d40d98dc619dc13286410d89031625d8035004a084c10e86230c1203141e2885510ba504c3f18487206e01643238765254a3fc423f9046818b19c41fc8213043a19bc222801d0942048c24382ab018a2044a0994c301b2415481695b10202009a06cc213043a40ac01286210c3a19bc33885d90bbe0a343e1824101b2628cad892a5004e0404818847f04d9048e012821d0c46187430f866f208a41042ec85df0f8641346cf83990dde35ec4b796d1036a276a062c4450cde19c425083f909760094109821d0c46187424382ab1022504ca6180c5058a41541208059254a380c09140c5804a084c10e86210c3a187c33786710bda17ac2ec85df0f8603142a784d9095603647b495b104c20afc3ae958f025e38240fc86da81b3416c82b83990dde1dc46bd83071a25031626e940b004e416c82b86ef12a1009e02c83e6804b188c109821d0c4219bc338802708f211cc23f8025018a08f414081c9061a15442a9803b047a011c06c41c988fe11cc23e86210c3a187c3eb87d9011a0be406084a1050a0c74190836328960c3c13a96e32fb9031633886210c4608740138479004a11fc239847d0c3a187c337848f0bb2177c14080c50f860464059832b076a56940e440c58bbe176418683010d0e03141c0803b120e1d0a012c025009b094c98540278c46087430e861f0cde19c4026830d004e123c3438f2b003a0d34062c48f003a177c4b780c50352038a013c04d06020c1c1868623043a187430f866f0ce2043c1ce80c10f9e569c11e8047094202dc21d837101b20dbc2a8812f004e489206cc9012a01030640084a0809b19bc026810f0fae1f6404682f9050a0c3c037d5a701b1013610e86210c3a187c33786710492177c026966d0502046412495a70c3a187c2ef966d009a123c2dd8623000a084c10e862100de3a943d08327063a0ca412b82bb003a0c2c0ea8545015e5324060824c857704dc15d830e80df0924ad3861d0bbe01342ec848f0b76084c10e95a500de543c0e484710f460e5418e958f0a7e062c55041c98ce219bc0ca821d0bd617bc2bf84f50eb60c1400e8073204e04e4807404d8ce219bc0ca861d0c3e17ac2f785d90bbe1754b36847708de013408c832b076a0e5427c875a809b187430f932f266a092420e8213043a188430e861f0cde177cb3681c9066a013482f80d122c10cd6b26848f08ee36c419a87710796357a19ac02122da48bc0c88bec8493188c10e867106bd048e7fe90552082628c847404d888a084c10e866f0ce211e423b804d05f2)) (q (ReplayFast.packedGroup 6 0x4440008641011e02dc0fb9601058646a2000d33127ce4aa48d1800103ea4fa4160960124b9044640f8821102622fc08588df01b24aa2085c00530524cd206ed2cd2612461c9ca852d01b1009e2f585ef2b6256ac01340bba7660ff485e40b78c82023c9ee914880df19c4337819500a2009431186210c3a01bc9a3936925f23d7494188df102222f405b821520fa0ff40b8935326be11dc2378f0726d66264371823e816f4b0406c936b08ee11fc12b406f8ce219bc0ca8051004a188c310861d0c3e17ac11e966d091e0464a2f806f00924d9499f9281016e085497992bf088608ec4ae8967009e098c1f5917531464d3205bd33f009216ec06e907907fa02ec9a6406f8c4601bc05b8004817711dc2379899072a563c3cf40b78cde08f424780b7003a01bc028861d0c3e59b433880250c424bb497a877100e64174085895d0176345a085c27330fa43ba05bc06f0cde08f424780510c3a187cb3680250c42075408592ed25ea1dc468b81eb016d042e0378025017503de80891d507fa474a05dc61f25ea0aac8e040b784e660c2037c0510cde187430f823d2cda0464a2f808480a301bc2ef805100de1f1c30f861d067a19c4310866f0cbe123c08586710cde187c30e86210c460094028806f0176044410a848f0f8e0cf407b800526324c7497e92b3006e467c40894132986044c985841f016d044e2f585ef00b256c40138857057e13743ad931e81ef19c4337861f0c3a1884311802500a201bc05d8111042a123c2ee87c70f4e011c30481a1032603dc9c1928726fe4b1415382410726191c0eb84c110221b8ca098765022503de337861f0c3a188c012805100de1f1c05d86710c4204443d380470bba123c10a81a10326057c07b93c125ae4a5c9e182650499064e0c9939c8343171c23c847708de592c030827b2a1e110c284826d0f49064e94693a10726090415384c10dc6057c9cf40f78ce219bc30f861d0c42188c012805100de02ec08882150f8e057c0c981a125321b8c07b41a180b217ac2f788df1022504ca6192a52b62215c01382bf2b524f2a0c9d2db24ce4b6415382410dc605a61c984c082bf1b640424111842a04449ab927f26764bc495e88df102222f406c935908ee11fc9a4883522e5044624787c7067a197c085c10b003a0754058850282171e9c269842910c20ee46e18da11b7e148c1a2828f280903769ab933f02e241e2060ce8b2f2d02c60f296530162569a05dc025022201ba05bc0b703aa0074aa181a9037e30543468c0a816f0b7c05d809f0d1a35fa055c0c30342038a044cdb105d636fa037c0250c46187430f866f0ce2128403786ad108207ea037c66f0ce2128411f80510c3a187c03785a50b3e07ec1c1940106e2057c109932a80df19bc33884a1087601bc11f8051004a188c310861d0c3e11b404487d902d2042c17c8d6d08421884ab8819c8113135c3e0823f05720dc40af82b9000a4cac97a8a77043101be028806f0f82009431186210c3a187c3378671094202ac044857906620c8c02482b51082086464483711eae3acc1528ef8815712842d3859f02fa152c1e68192811301440378383004a351433786710942188430e977100a2219403780250c4617ac4208d6d01121b64b0484bf04de26ac0ff8924811319bc33884a10c421874bb88623004a014403788411ada219421d85c701121e6c26784f504de122c2a896532fb9022602885c700de0e0c3d2847f02fa5f6c0c9406f8cde01442e380250c46188430e861f0ce21f6417c80c109420a1418e83230f0a0d8c21d944b10ca35b413787a52c1211fca0c821f00de0b3a028c2c901565b4405580250c46187c02897352801014624780ab00a20094311861d0c3e02241c0826d015e02da044c0ab004a0e7c24785dd0bbe02ac30f861d00a2012433887a7008e009431186210cde0d54044840d02da037403b81c71d1601c412941c78c42187433786712ae20b2c12980dd00e102de9fc90e32256071c8844089815e00741eb80af09ae07bc0448653051502ae02880250c46188430e861f0cde1f5c3e8876f05f20ecc2ef848f015e4fe488890e3223e44ac2f2910880a3187430f866f0ce201442ef82c480a3014430e861f016e0b2405584db10b20ecc3e5848f040e316c3488d0081bb085406e4207891e19bc30f8623004a081a06ec321063a0372103c321063a103410a80c70886037606e8274818f29dc00d40ab8592123c02880250c46188430e861f0cde19c43e88249081a081c16882bb015e02acc2d8355018d0aee4b380c3036a0aec00e42d1800e01ec01c801d05ae0b4406185110c5a2362124c62104910b4621484d310c20ee46e1868d1b410b2630e861f0cde19c416240b78c3a187c3378671016e0b163e787d706b2030205bc051004a188c30e866f016e1f4442080b7091e009433781112da2030c20980c300f60aee40381c98346038a088c48f081902de24780250c46188430e861f0cde19c417c8859108e0ecc05780b702220724139910702e23f7a139c447048a31fa0e4d27f02e240ea088c0af27f2440a05bc321063a123c10a811118fe02dc97686e308864d0406ec47f044502de22381c921de09cc221405180a219bc11f85df0cde19c43d38047004a188c31080b7042a08fc247863d1b620374175844703920aec11f85eb0592) (q (ReplayFast.packedGroup 6 0x87eaf7800c8433565c006421388a60032105c5b9001908262ea800c840f14e400642038a8a00320fdc543001907de29f800c83eb14f400641ef8b7600320f6c597001907ae2a4800c83cf16f400641d78f7e00320e9c5bf001907263e6800c838f1f2c00641c58f8e00320e0c49d001906ee2f0800c836f177c00641b18bba00320d2c5d9001906862eb800c8337167400641938b3600320c6c599001905a66f187491a95052e247800c828305440a6909e823f00342bb85690ae20ce42bd811f01e30034078832d0bbe0e92078c97b0296050400687670a9210c42a184990d720074078814d1d6a06d41df82c681e31d9c35c8e211bde03c4163414b801a177c1968169082e12542178423107a0a843b387690232052c3a84169821e00342ef832d02d105f60da8bce82d320f40ca414b9f2a3edc5798f7e8283003424b81948257471c8e784df2389047e2f08493068d043e24b800c819b5c1c00640b9825602e4bd99034817305540a491b28133478491f813f26f9024e249800c81233904006408d886e06ea045d081028248f203cd6d1001901be0008674809b0134037824325f501be026824302e24182007d571000e5952006c08b001a003c03c817d036a0a1c0e0811f00de3b941c0809104121d64046825b092200e404c90fe81230034bf0800e811b05f40da8287001e3b9403781c1023e0034104875920da035c87f8491015d022e0d28079801a02e4007401f80725792007c00f001b0034046801f07da05a200fc00d011a007c1ac817d034650e4045401f801a02340e0801f015e026408f86b506da43e200fc01f012201e40be800d011a070412380cd0296024c13c876305260ddc19782350361007e0be800d011a0704087823d047e1f0400f81a4819b01bc0d24091821e023411e817d001a070403c82a1047e068c06687c10116007e00f8091048d033621d81c104161f3c045835902f60e04a3088070b9250343c5876b00120f3c0db833b047217d434e88012896123423c84cb24b226ac0dd4091a8c208ac0d8408d849e0a1a006c08d001901e603c876f03f6093c14b8091038203340be81a3031a08f403c823f0456091a0c6c3092f9e5c8c1a0409180f20234127823d047e0a6415181c1056202440be826b0456113a048c0790ede023414c824f0546070410c82b1047a0d5c793829111da20b4048975304fd02460e082b1069e5d541258091055901e61448078811b043c1c887d9049e0a1c04684e906b905a6451810e82bf0f1c61b40b9813a02e4045412380a20354101411d85d6046e28e851a82270a540b8938c8223079c853410b81ba118433a40dd800250fa06cc47f08f200ea069d24b09c64eda04ac05526290246048809528a205f205cc18f0dba125c24880d3023e03640e0811d034605f479382b70ede1ae41b8974f036202e48b4965b2e65036624b818f03d9034e2488484809f41cc83b83fb009d031e9b1934707f64d4a062d31507f64c22061d1c507f2470a05dc2ff184902de9789317043a418a037c06f2a425f5c1434089af360632037c09d02fa06d4beb8296801f046c007844a80cb00040cd40278bbe009a029c353060e50040ef973511c65b82028c1d3045d013e838933908064cf201fc1b5037e2e4a013c02705060abc1ff9374804f4dfc9dc83fb273900960e480c2800301440008025074d0006337800100a2187430f823d2cda046401286230c4219c42f58027124a517c11e803f12b251c403280c4807f08f42dd94b1072a3c1c23f80c4804f19bc00080510c3a187c11e966d0232517c03780250c460ae404280c7044d00860f28502800301bc33880510c46188430e861f00024e449f192a7006e467c40894130042468423c847f05b64ebc9ef8215265e5a3c9724021a65e008416d93af042a4b943238764804311dc9ef808f25ca085406990b6800301bc02880250c46188430e861f0cde19c40008021007e013c08593150502204402982152826530c95d8857004e4cda027c0d5007f0084337805100de043c24786710c3e18743108623004a0004044804f1b62111c05d8811282622f401f847f016e085413190ed01b244c205bc67100a219bc30f861d0c42188c012806f0002043c24780210112013c6d8844701762044a09803f016e09040e282a702d102de94990e707fa02da05dc12311be0ff48a990e7016f098c826404f8ce20144337861f0c3a1884311802500de0004087848f00420224371804f103e204c46f8b4122a502263118621000a45b4140826312ce09cc880404f804219bc028806f021e123c338861f0c3a1884311802500021b8c01f847f01764aa4131896704e644c201fc0510c4619c48c7915307fa237c8038811042a530c8ae805910ae009c8d440218cde0144037810f0ce2187c30e86210c4600940008609272e4c2494582a70482075c01088110dc6504c9ca803f08fe461a01fd37b26124e5cb36803f12ba013c1dc805707ba1d94966821501a64232010c06f00a2188430f93970c464a2c1539309004a19bc68981eb007d000623c8477000208547838021211a4c240699186804311bc23b81950042022437190bd01a6468a044cf4520de05c49909899021d008611f848f07720222000c21f04ee0084b2584dd01ba000493492bb25d24b9c15382410dc631344ae8d128003) (ReplayFast.packedGroup 6 0x45c25586ca804300640bc87a7008e066c0d0846f0afe11e40ea802109460aec0d081990032075400e80090356022c03384090571019e7fe902d032206bc6094021af36087a00cc01908f20064010801d0f4e011c0d081b108de2a84272964704f601ac029c0e505750066010801d0e0e002455084e50032019c05e81df2c1635c200cc7070012518405f81b103420074272808d0f4e011c029857f08e211cc01d96470032590a05ec00909ad008638380090d061e9c064877b004208fc05e88608043032438380090042023403b807b036206843d3804700a6140c073817b012215fc22082c681931c1c00480210fa20244ad38502812306c40d086830f4e011c03f847303be15fa010c1a108f2008400880070589008638380210fa212242814021801209bc048802107e902462378479036206843d3804707de140c0bd96470afe04345f54009a8fe189c42f82ad0e0e00240e3839d12821ad2004c91f0e0e073c31396352a7e068404886b512865afc3e886af11c209fcb1a80070012247c0e782ad2f2e1ac409182010191048e0e7946103d204b2048c91f2c6a001c0e782ad2a7e1dec136809128c206b4182812c81231e9c023947f2c6a217c48f953f03da57943838123044e1dec3c1826d060615e443082b10952073c04883752f2e110c98b906308064c2a048c7a7008e51fcb1a885f123e54fc0f695e50e0e048c113877b0f0609b4181857910c20ac40488f070cb2081401882bfa14a4ef420193a28563267c037864f07e60242091d53f10be5794158877b04da048a158d53f10be579448f81cf0c4e58d43e888e1024609fe13f826d12ca05ec19883232d821b34ab542ad923e1032100d49329c1048e34187a710c210a400e85032fae02f44a196bf0fa2569c3ad9860817b140c1139461010a10e405b8017197606e45b940b797ae06e46c04091800e002c0e7840d016e04dc15d875d2b460b4c23f865d0cbe024205bc40d003a0c143ac8031214a035c8904091881a0ba400e842912ea0ab4048849b029a099405b4091a3f60994095406580ca11cc037864d03421a0c091807f04f5019603789430f061dec0e381b70c9a193c032861d287e06c40d0848b040235c42be82bf09a202440c5848b2bc602f2151c1ad235902f600e82a322b60ab2048c06500de08040db80bd043a024205ec06f133e02f40d08065091611043278643058909be3bd81b709ad045e0db811684ab066428141df80a606dc0ef81178d6a089c0e3811683bf06dc091808d049a11fc0298255038e0d5426b86252d82077c4a0425580a606dc091808d1ae2093408b81d709ae5b040ef825483c7567c2814117822e1f42091c053036e01bc4a181178ef6135a048c0850099014e0db805300ca267c03785f7128635c40e38117096203640488502822f002c07284a3305e08740b64053836e014c35a81c701cf023405f94610a060754c3e9444817f110c1144053836e02340d881a100a617dc4a18227038e1e0c073847f049a13bc281803b017e12c400580e5305e0e1c0b6875908cd039e2fb808d0aea122c32880190962144c02e818b0a0655ec0f2832912be020a044c26f022d006600c800b00260b1a029c1b7011a15e43d38047011207140e3897f2d7e014c11480e703c6553c6b88123096203640bb8c288247002c6078807305d02260db808d01120934277850328c20ac2044c5750342122c164808928c2569caa74089836e218404681b10a0607541b0808900260174b9d8122859315d40d0848b036e02340d884ad095e0dd43e895a70f36140c289805d0d950b1e04180bd058b0dcc2814067836206dc0d080672c250afe0d881b703421cf41819612857711e474595a2857300740ad814d23ed0adea91801c856b491c91e83fb24990ac60428228855f116415784df09c2490a157c31724750ab60da81bf16c90a9e10581ed12b50a8e26984291b6d0a761bd817285330d0c9c9428583de07b40dd41af872206ba137c26f26aa0fe499e426f87b60fec14241dbb06a076a125c05f010201ec0a5826e822f0a649a5405f80be092c04081f7061a0e9c588816d0f4e06c44ca405f822e07dc040822900be0a72125c1e50541045e0878001010207dc1408675022e193412592fb053b05dc150424b8102000433a864d01ba09042fb81f70502045c10582a104961cec1508079053a30940d18bba85430754281429d853a12d425d91ea823b04741a5429da3e212dc9d04299a67210149a442918c9a043c037428ba46a0b041619250851347ac8ef83fb23ed0a1e14383f9080a47b2143d1e107fe4772142d33b07fe4ce213fc20b04fd0a0e105806f01ba260a140c06f01ba24b213fc1ed053904b64c9813507a6128c139400d825a003213dc347001900d601a800c816302c40064279acda0032013c027001906be0d7800c84ef14a400642758a560032025c04b001909ce286800c824b0494006426784ce00320d3c1a7001909be23d800c84db502c0064109821200320cfc19f0019016e02d800c84d7184400642638752003212bd6f9001907560ea800c84a713ac006424f941e0032126c2630019092e4b0800c84932164006424791620032121c5e3001909061ef800c847f0ee4006423d8d0e003211ccd8d001908d678f800c845f5b24006422badde0032113cf2f0019)))) (q (q (ReplayFast.packedGroup 6 0x1aca005c02b009201ac06582e700b208240d280d1029600740fb820304660f441e985ef001612c403f84730cc503460a69203080647ba065c10f0056032c16580d103ee06dc06080dd2ac6037cc49801881a301ac0398296819700ac03580d726ce4464200911f219e05340a5826680d700ac03582cb05ce4d9c4d9408f82961032035c10f011e42a4060808f2152052c035801d021e06dc85b90b1035206d40df80dd20ce037cab186e90f2235f45e9809d1875023e0a5806b003a043c0db8e170056012432f805928fe1ff4146901b208a42cc155808f088211c423982511a26198c11c970e811f0694104857f01ca18042f783d080d701ac04790a880d704dc08781b700d5023e10181a5036e095c0a582091c2e00ac024865f00b208cc1e983d10cc6002c2f7840680d742dc833806b0dd20304858406b80aa2caa019c1a9187d00ae015829107760b6401980491c2e014c81790a9036e052c087847708f20944b238fff1b6206441758c2304060a3400e4053834a01ac0648123026e014a019c40901a211e48ce402b829600ac0198fad1ede18842f94033806600ac024846f08f204b404781090466526c89180cb2339023e024808b28fe11e423b8f07001e023a096c10f005603c49c4408fa54246749e992e127aa480c0479415090d00ce0158049210a42a470b862102960f441ea81ed000e61a4ab8402b809200ac8428e17006642cc0a5808b81f607bc23784c68067022c01980df022b052cb0081ce80671c3c0a5947f208a022c84f80332035022e04584ff022a0a340774115811613cc70b8049033d022e0a58f0720ae385c024947f121a411480d81ed099a130c0f78483216615fc7ff84870902204413e90b08057012404581150056052c48681ed0986048e0f7846f00fd00ae01584ff05190456045802b052a05048fc402b852a04540918f0725ae11e40a5847723260074a3f93c1002a4a5c7c2881f102600ac45580cb047602bc88f4123852a04547ce80490416048c0f684a70719048e119911f08f2032c8c94115829603be00e820303ee2432045c65f00920b5404580c9052e197c16a81b704ee49049c8810f08f211dcb2391830a06064411a821302bd03260d282092ade11bc0a5807f003a080ca71408b81de478a02cc05927124214201937480b3032420483fb212500b60f68137051a01648d8802d028a47648fc82072396087419f92030202084410b91bf236e0354ab39139103e0934409965f219d016614681392452035406d9145049a4362016c01d028605740ac91af201210c400e8159028640240ae91af034a00b449e88e930f900b600e8143218e036c8d5400380b2000c016813701160fec98980d5231a60bc01c80db2235022e09b930701aa4614c17803901b6444a02cc003005204dc01e8059305e466406a850a80b3000cabf803d005a06940db8c9d2d16016409b803d305e591c64e80df0466040c0c481c101161baca53408ba41e04e49304059836e0824259808b00b2011c7ea85270c5e0452045d20d0272497a001c02d00520afc001807585ee0fec201908a800704dc0db8003040e133422b84031c46430c85f902101ca04e481980591d12002c00384732b45016606f8279021e19b2001c00300e64262001c73d01be4eb411981b70806389471190c31fd2412c3758245005e408410f8139030640cc5ae80590e16000a02cc209034a11540e0857f09f60e8c0458dbb125d00be0a583d2805b00b4856814d240900b609b802d24aa0174bcd912501b64c9a016c139240900a609b8519085200a4016802f02464ea402c8074824714641ff840526f2016601e8c9d01060174289805703260cfa017c02f21320ffc856402f88020a549d4402d82b600b40148137082a0544902840523cd00b60a89020805314640a58291005e10a402c8123080200b4a4d936704823fa434f8028824742640aa91f280b33c4410e805907f24d440ab91f280b34d140ab91e6805f04dc9d18123214a3c4410a821b263e4e1496e929d00b2191c017881128261d94952919908fe0a62017d6b91cd600bc11d987c824705348ff4117a7324edc1fe90c2822741b498383fd2625017e552805f170d04460a58f1081e3193403740e78c9e01ba072c1ed0412130c03f40c9a74e0ff485440c18c9201ba05fc20b03da129c03f40bd8222044c9df8409270d019603293ab26f6102484d408b8af215dc04540958762304a048c09500cb01941fd84032119022e262955880ff09ec2bf81bb00cf0c940784065a15e0ff49c6405f820203f459f40218956153a00cc01500625f5c2814009836e01940108067004200640e4846f0342071c35a894308f211dca93897f28ba06c4032988b07b601bc00487a7008e0fd448b86cb2a46007402f896c80cb008400c81c9038e250c34187a7008e06c403f80c0804300640e481c712860714b5f86b5001201bc4bf875704520084c45851310c204cc157840507f64e8c923817707e1008600c81c90012071c4a1806f038a5afc35a897f0eae1a0c03f81b1034202343d3804701221ac4b3989030d5e553c37e85c102c204ba00cc0090e0e0194383800900320084046808b0d6a1f44277824d0452176c042408ba7ee0062010c02100d6019e03081ce804300640bc87a7008e066c0d0870708de15fc00480210336) (q (ReplayFast.packedGroup 6 0x1c4c10c409fa3d20fec9034091836e2c7a009c10f02324fdc02a9508800f08a41de80550a9e06dc04883a7000e5e6caf29508800f08a40db80c501220e9c38b8055077a043c003805d0026029455093f7052e03fc04a40918452015414b83bd0122027c02e80a5a44648841fd9226813f024411483bd014a027c91340a5812208a41de809f057a488a04fc0550a9e5e6caf285f90602541a048c139012247141fd91c2812304e48e440758e2e08f402b406981b259ca00cc1ef049d0016088800500ee10cc26e8055004a043c06080dd29c2006498f400588661374b25810f000a4bec26f80dd260d001621983f909ba592c0618055043a06740878137042a0fdc000821b000a0a94732881710860bd4161943f262501560db814b0412024402a806927ee064c0f5810f004a065404f820303ee04dc0bf807702f65f5c06880c900621d6403a409180d2064c04f81eb0406043c037864f036e052c10783630f122074bbd4069836e07ac0878025032a080c0d2820900d20464068807680d301a4beb807680d307ac0a580a500aa059404f8203026e01a40488267275a0892048c02503aa027c0f581f7021e024406e808f0062045a034c055013e07ac10181f7021e01a4073809080d301a41e983d1132617ac23440a580aa07ac0fb81371e0e0f24064405583d602940878055036e023a02ac1eb0406029408780f10296526c06e809f015e015408940af804a07dc00c407b88ee08240db807a814b00940fb8209013e07ac03b97d72b3e591c73c878b00321d6423c831d065201d40db81a503d6080c012810f275a1cf4119825d28a6110c08c9336813f058c022407b872a079c0db81a508de11dc03d408181263c1a03dc79f0656060203bc0250541011601281d50a06052c0e9878b063a03340e98e792c8e1e2cacf97d7008a0094049843d021e0024043802509ba1d640cb8443036e11e40284045808a3c8c04f407181a64e92022c07b034a009413b804503de0292022c07b02ce080c03880770102009438b810f013e05ec0c781d32fae567c3c596470eb20064193831d015e04643c480df08fe011432e977b04360aca022c05528a61e240b38045072e4bda022c277004a052c23980870e2a0dd402290fe81bf0834a3882b32ef502be907936f24c24edc07080af12320fec083939902a624e4a6840afa6de483c10d8215266e0acc95592eb07260a941608cea813f009413b8502811f0374060956280f708ac0388081004a1c5c13b81ed031a040c03d82e5013e02bcbeb808e815f0d2c08e80de80f7158c012827700f6029623c825480f702040c681ed0206158c2b2807100f6009438b8277055e04743c582dd064e03a204fc18d010207b408181930ac601c4012871704ee043c04f82af07f60474099878b2c8e000410d831d010e01444a08442813f00940388717010206340f68103032609dc08780a52fae0d2c04f811d08164e1c0e892fc814b01c413b808f804a078c3ac407183ee092c12b83db11a9009601281b7312501b65b98bb117aa0c4c5eb402582960094052808f061a0e9c43081c5038e0054087985b015e021c1aa943b2ce65a043ac817708560144a2e806d1a9a352c6a48d3105c232ba012c0f5014a0c341d38861038e0054087809300125aac09581252fae5a0418f8321004a01c418a813b0182147a095c0a5002a4fe2012c6b5004a43e2092c1c7021e1ad40e280a50eb205dc87f90f907d218b40b440f5811e00f4052830d074e21840e28b11002a047c64e842728fe0f54025880706ca03d442080ae81eb3c4401e842707aa18ac081802328fe3274087825927f203d402e8125044207fc038812b21de43f41548520811f0c3404740a5821e07dc0528093029a0a0c1408505061a053c0d9821b029605dc1b3414f814a043c049830d03ee0a0c2bc856505020374060811f029617040a7824d02e5053e0fb80a5021e024c141814d061a0a74140850500de098c350814f02ee07e20a7c1f7014a043c049814d2e66098c772814e829b129c14140a58126053413180a502a2092c1ed81f702ee08a2052c24b07b607dc10581ed0046129c05284f082a3052c2138102829b0c340a6414f919614840d183be829b07dc0b9413586d6068c616838b187d008e049814b0616080c0b9807b040605cc0b6805d021e07b41158009301a04d43e881a10f4e011c13984a7095212ac011814d09ae1ce429a823705e624fc215414d8af215d4263835a826b080c184817302da017403d8273100e129c25593ff026900ce01981a90715051619483a0825301e408781b704ee2cac0df8d788083066c02080cd11d2062409498368027074cc1780830332004cb21411f864a047a0a0c4ad0952153a010c4af004103160629328825b040c084c207054d03de4a38449185903d607a80f71c2a445207bc4df0a1d03d686d912109c2446a072d249080a48ea06fc40b26e1035e5d881b91ab903460bd83d880eb01d414d40cb8c6e1984a6d81ca815b23a4056821e814359cc1c082fa80ff028469c80fd1855014e919923107f648da027c053029a053c0274059807a233a020c041043d014e07a805301ee056480c901307f64052029c0671d56014a024c1ed02f25794474857f00825fa2015c209098613340fd81ed1de209e43c4862706460d8c03f867b021e) (ReplayFast.packedGroup 6 0x10fc0879461010a54240f7810f005206ec38b800b0fa2003c239846f306e013c00380050099003e0f78029023e05ec2bf800f0962043402284a2801f07bc0878029037600240bd85ef0bee1c541e8806f006a11e4018400b83de047c0bd95a72b3e11cc23f810d05f90006049814b007a0004005801f01060044056400b83de00f400e8001004201cc013800b03760024020806a801700f400e869f09660104a86800b06fa003a013c03d003a008434f842900e65184013809d007a0074094809127ee06fc6bf8d5d19760b846c04027821e02740429062804300f400e807302f208bc05f8109001211bc238806b00760102000c1ef021e00f400080930296094c01081bb0012016401c88d30106016c02e851301ba0104013405983de024c0a580210376002401e801d00e601ac01e801d00e6094c0df8041013a358c0f08d5c8083043c01e801d03524fdc0c340218002024c01e814b003a01cc129802b036e0084020908d035202ea000c14b000200f400e81a9184a02740df8d628003043c01e80930052052c00e825300e606a402c8c1f03c200e4469800080b300f400e8073013a016c0f081bf1ab9015e0a58025056d014e1ab983e8057043c0154051821e02c201ac10f0069013e0c98126808f01140b5404380aa091a01ec02503a900de1a781f2805f518408d402daa4609aca83402980aa153a007c055025e003c01081fb184a03fc0828af08007000c07b8048800700940978759012648b4024802924a206dc1d38003043a01cc8194003800611e406a914680170024005402b83ea00da010c02d005e00ac010800f026e00f4030979b0272474406d90d2807b04e404f91f4805f0084007802d043a050c0a3402d8042011414b402b804200f4015814b050a0f4a015c021193a043c01e800f00aa55fc104841504f201640a5812d003a5954a3f83d300ea00bc01680ff12de038a010c02100aa048414b4021805602f405c8043214e4efc027814b27a24efc20193a51f4e0eec0878047011600740f7847708f24f3c9e6919b0c1a1c3c02880812b0623f4067890b02de0c2c01040518c6e003c96f873301963e1413488230dae224c35e874a809f429c20181152749010e0158043022a073414a84012755010e05c802b017a003c02884e30096082cac180430e7a08cc005804f029603ea027c05109c6013a028d0c3052a4f6a027c04f052a43048269023102a0772027d3d92546449c903824503b900ae05c802b021e0144029804b009e03749e84053821e0a02028c02b021e003c27082810097012438b402b821e003c01582912136052414080490e2e03740384049804a0a5a015c10f01e24e92007c14b0126003a010c6df0899003e0079257021e3b6c0f7804b24a6015400e802124960fec2019245206a51fc0818059123e04b40158049005e496c4b780aa8043069402a81ef1db23b6c23c812300a24e3c0cc802111a601845f5801f2a45012e00792571db23b6c20283ff052a4914925804b2069003e0078433021e0874078806f0182023c06e9239074e492c2f5864f24ba4984917839302164874132829f058607f2007c00f00aa048400e400f812640d476c8edb24a605c420092452496526c00781ed0631014681a8093052a1024929924502960484077404f89ce137c9294041ad1600e601c821e806f015402d809d036e4fdc2808119008202740ca819b02f24e3c01d80c100c9006e03d804e800300c410e821500360304000837f3055000600d8297006203740a5806f0bea030401b8001042a086c10e82a318525e8402884290786456c1458cae80a31a7c02b8861067e24f41ac814512ad006e018821b05461c5c00d8053003a2a8402881c304be0d8405383f280a7037401840378062000410a821d054650fc171401b854600c4000821d02161c5c2148031042a086c10e812f0036491c91e9225242648641ee80370c36014c40f88130d865944735924f21ae08ec232987c80a73da43b282610ab9006e38b8429134201fc00d819d26164bf4959861b05e200dc0ed402f809e00c40298297005e00f40d6869480a70a14027c0550a9e06540188aa10093082426181790eda0122018c10f000e017c02a854f034a06dc0338031009e014c0ff8aa127ee07a40e1806300ca007cc1782230315018e08781a90129014e0338007021e0212027c067000e043ca3080848063017c02a829700ce017c02a804f1542013c03380532b3e1d64018800280a7019c02f81b7034a01542a785f900ca004c0318e09016604c4bfd958f0a4a1142027c06700be01542a79473061e014c02d804e80a7019c02f805505da0c3c00381b7018e0e6404389a1025e014a033c07900be06dc1d3830100aa019c10481a50142017c0db83a7060201540d2854f01120864052814109b1022602f81b7074e0c0402a82970006090c09a408780be06dc02a854f0d3e1c5c02b81a700ea0a5c1d3826b0e5e0c0410c81350005017e04680150e2e218402b8025052e0d64c1f823100be0a1c09f80e507fe0fe404c405f811a005438b802510c2015c1ac983f046209ac14b869f05120ad409e805f011203b41838bfb01fa33b203fc0ff0202300c147807e802b02bc0038297002a023406a80db03b204ec0a58086815f0234003813708520a2409c82b500ba5e6c06d813a814b))) (q (ReplayFast.packedGroup 4 0x16040cd81930a0652dc5d880b717762f54a30838f03ca5f5ca56868d16e624ac12d8b8b0d765d541c48da929c209d41748b7d28d65a22004c00103da066c0c9818d0012248c5cd8d7f06a228f404981bc801306346ae40058002066c2818001031a00240df801d051e06e42c0819b28c20794beb8717001e0d140058005170600dc04d80a910a209d45bb871f05d209c2007c0010336064c5ea400b8372186417080a2801300040c9818d001e5184008801d1aba0794beb800b0e2e00246bf40118336063401f81b50017066c0c9800a801f00040cd850280172e741708b6480130b8445297a9194500160178b69037232ca000c14b000a009400e800108c6052c0028025003a06d408781ef02960014012801d00022f3c0168bd52a4a5184b39800796e602d4188806d0d760714a5440058002140c087814b0002518404280050126001c09b81e500865f5c011804b0872035c0048b9b17162df403e809b109e2f5c47381d705dd0026087800903ca04dc02597d700aa51840428097037232ec67a83490016075c24480511afe22e400a400b821e34941498349012e164c0ba80551b020a7c3e894270d82005c2d996d711ee0c6c342868b045a20141b18185049203cc075871f008e03e416681f1094a1c42003c0012a1100160a580010126) (q (ReplayFast.packedGroup 3 0x740349522800700043d3822f029600043d380090092000cb9b986500f2548a001c0090092000c00581b5000d000e02480010f4e027434f80530066000a005c0090016012402b967304d602d40da806c8017012400087a706fe5184a2d9522801300043d3809303da08ac009800b01220022005c10f011d0026087801a800f043c5e7400580ee5492000c00103360014012800728c25492003c001031a0014012801d0336118c0f78009000206340028025003a066c0c99525036a59cc0038bd48013043c002800103360634012817d0039001608780050002066c21c40058002063400481bf003a0a3c0dc800503da) (ReplayFast.packedGroup 2 0x2400180010f4e024c014822b0326066c0028007004a2c7c006400780021e9c0018009012600a4115819b000a51840c9814b052e54240da9673000e02d423f80b300d90026004805502960074005800900aa00140349508801700ac03c950c801300043d38019001210fc281800980021e9c0a580250032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38230 : (runProg 6 (evenMask 217) (s38230,get4 s38230 0) p38230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h74 h80 h84 h88 h103 h104 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38230 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3430,Z6744,(R u1 Z3 1)⟩,⟨(R u84 Z969 84),Z4516,(R Z7277 u74 74),(R u84 Z969 84)⟩,⟨Z1827,(R (R Z5244 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2517 113),Z5986,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3712,Z6841,(R u84 Z187 84)⟩,⟨(R u8 Z1204 8),(R (R Z4711 u60 60) u124 124),Z7517,(R u8 Z1204 8)⟩,⟨(R u103 Z2015 103),Z5489,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2731,Z6146,Z2731,Z2731⟩⟩,⟨⟨Z522,Z3935,(R Z6981 u88 88),Z522⟩,⟨(R u84 Z1444 84),(R (R Z5009 u60 60) u124 124),(R Z7647 u88 88),(R u84 Z1444 84)⟩,⟨Z2225,(R (R Z5622 u60 60) u124 124),Z2225,Z2225⟩,⟨(R u104 Z2874 104),(R Z6402 u88 88),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z671,Z4219,Z7131,Z671⟩,⟨(R u93 Z1582 93),Z5127,Z7750,(R u93 Z1582 93)⟩,⟨Z2329,(R (R Z5751 u60 60) u124 124),Z2329,Z2329⟩,⟨Z3198,Z6574,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R Z6762 u74 74),(R u65 Z32 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4572,(R Z7333 u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1854,Z5283,Z1854,Z1854⟩,⟨(R u113 Z2551 113),Z6020,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z290,Z3762,Z6865,Z290⟩,⟨Z1307,Z4910,Z7552,Z1307⟩,⟨(R u104 (R Z2082 u72 72) 104),(R (R Z5518 u60 60) u124 124),(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z2773,(R Z6192 u74 74),Z2773,Z2773⟩⟩,⟨⟨Z551,Z4087,Z7020,Z551⟩,⟨(R u93 Z1486 93),(R (R Z5044 u60 60) u124 124),(R Z7672 u88 88),(R u93 Z1486 93)⟩,⟨Z2247,Z5658,Z2247,Z2247⟩,⟨Z2953,(R Z6452 u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u16 Z778 16),Z4315,Z7166,(R u16 Z778 16)⟩,⟨(R Z1654 u88 88),Z5148,Z7779,(R Z1654 u88 88)⟩,⟨(R u109 Z2361 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3260,Z6641,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3582,Z6799,(R u65 Z68 65)⟩,⟨Z1108,(R (R Z4611 u60 60) u124 124),Z7357,Z1108⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5312,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2588 49),Z6062,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3823,Z6882,(R u103 Z342 103)⟩,⟨Z1368,Z4935,Z7587,Z1368⟩,⟨Z2159,Z5544,Z2159,Z2159⟩,⟨Z2796,(R Z6246 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u16 Z570 16),Z4131,Z7059,(R u16 Z570 16)⟩,⟨(R u29 Z1502 29),Z5068,Z7693,(R u29 Z1502 29)⟩,⟨Z2277,Z5698,Z2277,Z2277⟩,⟨(R Z2996 u124 124),(R Z6486 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z4358 u60 60) u124 124),(R (R Z7227 u74 74) u88 88),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1735,Z5179,Z7823,Z1735⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5848,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3294,Z6680,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R Z6820 u88 88),(R u65 Z118 65)⟩,⟨Z1148,(R (R Z4682 u60 60) u124 124),Z7397,Z1148⟩,⟨(R u104 Z1964 104),Z5443,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6096,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,Z6952,(R u1 Z408 1)⟩,⟨Z1409,Z4975,Z7618,Z1409⟩,⟨Z2198,(R (R Z5581 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2842,(R Z6356 u88 88),Z2842,Z2842⟩⟩,⟨⟨Z599,(R (R Z4178 u60 60) u124 124),(R Z7108 u88 88),Z599⟩,⟨(R u93 Z1534 93),Z5101,Z7720,(R u93 Z1534 93)⟩,⟨(R u45 Z2312 45),Z5724,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6534,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z921 84),Z4456,(R Z7251 u74 74),(R u84 Z921 84)⟩,⟨(R Z1787 u39 39),Z5217,Z7846,(R Z1787 u39 39)⟩,⟨(R Z2484 u80 80),(R (R Z5870 u60 60) u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3325,Z6724,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R Z6748 u74 74),(R u65 Z20 65)⟩,⟨Z988,Z4528,(R Z7284 u74 74),Z988⟩,⟨Z1834,(R (R Z5255 u60 60) u124 124),Z1834,Z1834⟩,⟨Z2522,Z5994,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z3726,Z6845,(R u65 Z227 65)⟩,⟨(R u8 Z1211 8),Z4720,Z7528,(R u8 Z1211 8)⟩,⟨(R u103 Z2022 103),Z5494,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2745,Z6154,Z2745,Z2745⟩⟩,⟨⟨Z534,Z4055,Z6987,Z534⟩,⟨Z1451,Z5015,(R Z7651 u88 88),Z1451⟩,⟨Z2232,(R (R Z5640 u60 60) u124 124),Z2232,Z2232⟩,⟨(R u104 Z2883 104),Z6412,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4235,Z7138,(R (R Z719 u74 74) u80 80)⟩,⟨(R u93 Z1592 93),Z5133,Z7754,(R u93 Z1592 93)⟩,⟨(R u45 Z2333 45),Z5769,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3207,Z6582,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,Z6768,(R u1 Z37 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z4580 u60 60) u124 124),(R Z7338 u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1858,Z5298,Z1858,Z1858⟩,⟨(R u113 Z2555 113),Z6028,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3773,Z6869,(R Z294 u72 72)⟩,⟨Z1323,Z4917,Z7563,Z1323⟩,⟨(R u109 Z2115 109),Z5526,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2777,(R Z6200 u74 74),Z2777,Z2777⟩⟩,⟨⟨Z558,Z4099,Z7027,Z558⟩,⟨(R u93 Z1490 93),Z5049,(R Z7677 u88 88),(R u93 Z1490 93)⟩,⟨Z2255,Z5666,Z2255,Z2255⟩,⟨(R Z2970 u60 60),(R Z6460 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4327,Z7172,(R u16 (R u8 Z782 8) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5158,Z7785,(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2365 109),Z5807,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3266,Z6652,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,Z6803,(R u1 Z89 1)⟩,⟨Z1118,Z4616,Z7364,Z1118⟩,⟨(R Z1945 u40 40),Z5424,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2602 113),Z6074,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3827,(R Z6907 u74 74),(R Z347 u72 72)⟩,⟨Z1380,Z4956,Z7593,Z1380⟩,⟨Z2173,Z5554,Z2173,Z2173⟩,⟨Z2815,Z6260,Z2815,Z2815⟩⟩,⟨⟨Z574,Z4139,Z7067,Z574⟩,⟨(R u29 Z1506 29),Z5072,Z7698,(R u29 Z1506 29)⟩,⟨Z2286,(R (R Z5702 u60 60) u124 124),Z2286,Z2286⟩,⟨Z3018,Z6496,Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4367,(R (R Z7232 u74 74) u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1751,(R (R Z5184 u60 60) u124 124),Z7827,Z1751⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5854 u60 60) u124 124),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3305,Z6692,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3652,(R Z6825 u88 88),(R u65 Z128 65)⟩,⟨Z1167,Z4691,Z7500,Z1167⟩,⟨Z1968,Z5459,Z1968,Z1968⟩,⟨(R (R Z2654 u20 20) u60 60),Z6108,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R Z455 u74 74),Z3875,Z6964,(R Z455 u74 74)⟩,⟨Z1413,Z4986,Z7631,Z1413⟩,⟨Z2210,(R (R Z5585 u60 60) u124 124),Z2210,Z2210⟩,⟨Z2849,Z6366,Z2849,Z2849⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4184,(R Z7115 u88 88),(R (R Z612 u74 74) u80 80)⟩,⟨Z1553,Z5106,Z7726,Z1553⟩,⟨(R u109 Z2316 109),Z5739,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6546,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z926,Z4463,(R Z7256 u74 74),Z926⟩,⟨(R u103 Z1796 103),Z5223,Z7851,(R u103 Z1796 103)⟩,⟨(R u49 Z2505 49),Z5958,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,Z6729,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R Z6753 u74 74),(R u65 Z24 65)⟩,⟨(R u84 Z1023 84),(R (R Z4542 u60 60) u124 124),(R Z7308 u88 88),(R u84 Z1023 84)⟩,⟨Z1846,Z5264,Z1846,Z1846⟩,⟨(R u49 Z2526 49),Z6006,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3737,Z6850,Z247⟩,⟨(R Z1223 u20 20),(R (R Z4726 u60 60) u124 124),Z7536,(R Z1223 u20 20)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5501,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2750,Z6168,Z2750,Z2750⟩⟩,⟨⟨Z542,Z4071,Z6996,Z542⟩,⟨(R u29 Z1468 29),Z5023,(R Z7657 u88 88),(R u29 Z1468 29)⟩,⟨Z2238,Z5646,Z2238,Z2238⟩,⟨Z2916,Z6430,Z2916,Z2916⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4242 u60 60) u124 124),Z7152,(R u16 Z729 16)⟩,⟨Z1606,Z5138,Z7762,Z1606⟩,⟨(R u45 Z2337 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3216,Z6592,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,Z6775,(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z4595,Z7343,(R u93 Z1076 93)⟩,⟨(R u104 Z1862 104),Z5303,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2574,Z6046,Z2574,Z2574⟩⟩,⟨⟨Z298,Z3797,Z6874,Z298⟩,⟨Z1348,Z4922,(R Z7569 u88 88),Z1348⟩,⟨Z2133,Z5532,Z2133,Z2133⟩,⟨Z2782,(R Z6218 u74 74),Z2782,Z2782⟩⟩,⟨⟨Z562,(R (R Z4110 u60 60) u124 124),Z7033,Z562⟩,⟨(R u93 Z1494 93),(R (R Z5054 u60 60) u124 124),(R Z7684 u88 88),(R u93 Z1494 93)⟩,⟨(R Z2265 u60 60),(R (R Z5677 u60 60) u124 124),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z2979,(R Z6472 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4334,(R Z7183 u74 74),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5162 u60 60) u124 124),Z7792,(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2385 45),(R (R Z5811 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3273,Z6664,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,Z6808,(R u1 Z100 1)⟩,⟨Z1131,Z4659,Z7381,Z1131⟩,⟨Z1949,Z5433,Z1949,Z1949⟩,⟨(R u113 Z2612 113),Z6082,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3843,(R Z6914 u74 74),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1395,(R (R Z4963 u60 60) u124 124),Z7599,Z1395⟩,⟨Z2183,Z5570,Z2183,Z2183⟩,⟨Z2822,Z6276,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z578 16),Z4151,Z7092,(R u16 Z578 16)⟩,⟨(R u29 Z1510 29),Z5092,Z7703,(R u29 Z1510 29)⟩,⟨(R Z2293 u124 124),Z5712,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3043,Z6514,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4402,(R (R Z7237 u74 74) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,Z5188,Z7832,Z1759⟩,⟨(R u16 Z2454 16),(R (R Z5861 u60 60) u124 124),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨(R Z3312 u124 124),Z6706,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨Z141,Z3671,Z6829,Z141⟩,⟨Z1193,(R (R Z4698 u60 60) u124 124),(R Z7505 u88 88),Z1193⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5464,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u84 Z2670 84),Z6120,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z475,Z3879,(R Z6972 u88 88),Z475⟩,⟨Z1425,Z4995,(R Z7636 u88 88),Z1425⟩,⟨Z2215,(R (R Z5595 u60 60) u124 124),Z2215,Z2215⟩,⟨Z2858,Z6382,Z2858,Z2858⟩⟩,⟨⟨(R Z616 u80 80),Z4196,Z7119,(R Z616 u80 80)⟩,⟨(R u29 Z1557 29),Z5111,Z7734,(R u29 Z1557 29)⟩,⟨(R u109 Z2320 109),Z5743,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3169,Z6554,Z3169,Z3169⟩⟩,⟨⟨Z953,Z4476,(R Z7262 u74 74),Z953⟩,⟨(R u103 Z1809 103),Z5230,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2509 113),Z5966,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3355,Z6734,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,(R Z6758 u74 74),(R u65 Z28 65)⟩,⟨(R u84 Z1030 84),Z4551,Z7325,(R u84 Z1030 84)⟩,⟨(R u104 Z1850 104),(R (R Z5274 u60 60) u124 124),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2531 49),Z6014,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3758,Z6854,(R u8 Z263 8)⟩,⟨(R u93 Z1287 93),Z4732,Z7548,(R u93 Z1287 93)⟩,⟨(R u104 Z2067 104),(R (R Z5506 u60 60) u124 124),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2762,(R Z6182 u74 74),Z2762,Z2762⟩⟩,⟨⟨Z546,Z4080,Z7004,Z546⟩,⟨(R u29 Z1474 29),Z5037,(R Z7668 u88 88),(R u29 Z1474 29)⟩,⟨Z2242,(R (R Z5651 u60 60) u124 124),Z2242,Z2242⟩,⟨(R u113 Z2934 113),Z6440,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z772 u80 80),Z4248,Z7156,(R Z772 u80 80)⟩,⟨(R u16 Z1626 16),Z5144,Z7768,(R u16 Z1626 16)⟩,⟨(R u109 Z2357 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3237,Z6632,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R Z6794 u88 88),(R u65 Z62 65)⟩,⟨Z1091,Z4604,Z7352,Z1091⟩,⟨Z1871,Z5308,Z1871,Z1871⟩,⟨(R u49 Z2578 49),(R Z6054 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3813,Z6878,(R u8 Z308 8)⟩,⟨(R Z1357 u74 74),Z4928,(R Z7576 u88 88),(R Z1357 u74 74)⟩,⟨Z2152,Z5538,Z2152,Z2152⟩,⟨Z2786,(R Z6230 u74 74),Z2786,Z2786⟩⟩,⟨⟨(R u16 Z566 16),Z4119,(R Z7048 u74 74),(R u16 Z566 16)⟩,⟨(R u93 Z1498 93),Z5062,Z7688,(R u93 Z1498 93)⟩,⟨Z2269,Z5694,Z2269,Z2269⟩,⟨Z2992,(R Z6476 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4347,(R Z7214 u74 74),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5174,Z7818,(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2409 109),Z5841,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3280,Z6674,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,Z6815,(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),Z4667,Z7390,(R Z1144 u88 88)⟩,⟨Z1957,Z5439,Z1957,Z1957⟩,⟨(R u113 Z2616 113),Z6089,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3854,Z6927,(R u8 Z365 8)⟩,⟨Z1404,Z4968,Z7614,Z1404⟩,⟨(R Z2187 u74 74),Z5577,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u103 Z2833 103),Z6290,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z582 16),Z4163,Z7097,(R u16 Z582 16)⟩,⟨(R u93 Z1530 93),Z5097,Z7714,(R u93 Z1530 93)⟩,⟨(R u45 Z2301 45),Z5720,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3048 u124 124),Z6524,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4412 u60 60) u124 124),(R Z7243 u74 74),(R Z906 u20 20)⟩,⟨Z1763,Z5192,Z7841,Z1763⟩,⟨(R u104 Z2472 104),(R (R Z5866 u60 60) u124 124),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨(R Z3316 u124 124),(R Z6714 u74 74),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨Z176,Z3677,Z6834,Z176⟩,⟨(R Z1198 u88 88),Z4703,(R Z7509 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5474,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u113 Z2708 113),Z6130,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z512,Z3883,(R Z6977 u88 88),Z512⟩,⟨(R (R Z1439 u20 20) u60 60),Z5002,(R Z7642 u88 88),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2220,(R (R Z5614 u60 60) u124 124),Z2220,Z2220⟩,⟨Z2868,Z6390,Z2868,Z2868⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4211,Z7125,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),Z5120,Z7739,(R u29 Z1568 29)⟩,⟨(R u109 Z2324 109),(R (R Z5747 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3183,Z6564,Z3183,Z3183⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4503 u60 60) u124 124),(R Z7273 u74 74),(R Z959 u20 20)⟩,⟨Z1820,Z5236,Z1820,Z1820⟩,⟨(R u113 Z2513 113),Z5978,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3413,Z6738,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3451,Z6745,(R u1 Z11 1)⟩,⟨(R u84 Z970 84),Z4519,(R Z7278 u74 74),(R u84 Z970 84)⟩,⟨Z1828,Z5247,Z1828,Z1828⟩,⟨(R u113 Z2518 113),Z5988,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3716,Z6842,(R Z189 u72 72)⟩,⟨Z1205,(R (R Z4712 u60 60) u124 124),Z7521,Z1205⟩,⟨(R u103 Z2016 103),Z5490,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2734,Z6148,Z2734,Z2734⟩⟩,⟨⟨Z525,Z4050,Z6982,Z525⟩,⟨Z1445,Z5010,(R Z7648 u88 88),Z1445⟩,⟨Z2229,Z5623,Z2229,Z2229⟩,⟨Z2877,(R Z6404 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u16 Z682 16),Z4227,Z7132,(R u16 Z682 16)⟩,⟨(R u93 Z1583 93),Z5129,Z7751,(R u93 Z1583 93)⟩,⟨(R u45 Z2330 45),Z5752,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3199,Z6576,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R Z6763 u74 74),(R u65 Z34 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4576,(R Z7334 u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u104 Z1855 104),Z5294,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2552 113),Z6022,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z291,Z3763,Z6866,Z291⟩,⟨Z1315,Z4911,Z7556,Z1315⟩,⟨(R u45 Z2084 45),Z5521,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2774,(R Z6193 u74 74),Z2774,Z2774⟩⟩,⟨⟨Z555,Z4094,Z7022,Z555⟩,⟨(R u93 Z1487 93),Z5045,(R Z7673 u88 88),(R u93 Z1487 93)⟩,⟨Z2249,Z5659,Z2249,Z2249⟩,⟨Z2956,(R Z6454 u88 88),Z2956,Z2956⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4316,Z7169,(R u16 (R u8 Z779 8) 16)⟩,⟨(R Z1655 u80 80),(R (R Z5154 u60 60) u124 124),Z7780,(R Z1655 u80 80)⟩,⟨(R u109 Z2362 109),Z5800,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3261,Z6644,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3585,Z6800,(R u65 Z71 65)⟩,⟨Z1111,(R (R Z4612 u60 60) u124 124),Z7360,Z1111⟩,⟨(R u109 Z1917 109),Z5418,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2589 49),Z6064,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z343,Z3824,Z6883,Z343⟩,⟨Z1369,Z4936,Z7588,Z1369⟩,⟨Z2164,(R (R Z5548 u60 60) u124 124),Z2164,Z2164⟩,⟨Z2805,(R Z6248 u88 88),Z2805,Z2805⟩⟩,⟨⟨(R u16 Z571 16),Z4132,Z7061,(R u16 Z571 16)⟩,⟨(R u29 Z1503 29),Z5069,Z7694,(R u29 Z1503 29)⟩,⟨Z2279,(R (R Z5699 u60 60) u124 124),Z2279,Z2279⟩,⟨Z2997,(R Z6488 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4359 u60 60) u124 124),(R (R Z7228 u74 74) u88 88),(R u16 Z796 16)⟩,⟨Z1736,(R (R Z5180 u60 60) u124 124),Z7824,Z1736⟩,⟨(R u109 Z2420 109),(R (R Z5850 u60 60) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3298,Z6682,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3647,(R Z6822 u88 88),(R u65 Z125 65)⟩,⟨Z1154,(R (R Z4683 u60 60) u124 124),(R Z7489 u88 88),Z1154⟩,⟨(R u104 Z1965 104),Z5448,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2651 u20 20),Z6100,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z446 65),Z3868,Z6954,(R u65 Z446 65)⟩,⟨Z1410,(R (R Z4976 u60 60) u124 124),Z7625,Z1410⟩,⟨Z2199,Z5582,Z2199,Z2199⟩,⟨Z2844,Z6358,Z2844,Z2844⟩⟩,⟨⟨Z600,(R (R Z4179 u60 60) u124 124),(R Z7109 u88 88),Z600⟩,⟨(R u93 Z1535 93),Z5103,Z7722,(R u93 Z1535 93)⟩,⟨(R u109 Z2313 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6536,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4458 u60 60) u124 124),(R Z7252 u74 74),(R u84 Z922 84)⟩,⟨(R Z1788 u39 39),Z5218,Z7847,(R Z1788 u39 39)⟩,⟨(R u49 Z2490 49),(R (R Z5872 u60 60) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,Z6725,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R Z6750 u74 74),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),Z4536,(R Z7285 u74 74),(R u84 Z1017 84)⟩,⟨Z1838,Z5259,Z1838,Z1838⟩,⟨(R u49 Z2523 49),Z5996,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3729,Z6846,(R u65 Z232 65)⟩,⟨(R u8 Z1215 8),(R (R Z4722 u60 60) u124 124),Z7530,(R u8 Z1215 8)⟩,⟨(R u103 Z2029 103),(R (R Z5496 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2746,Z6156,Z2746,Z2746⟩⟩,⟨⟨Z536,Z4056,Z6992,Z536⟩,⟨(R u84 Z1453 84),(R (R Z5018 u60 60) u124 124),(R Z7653 u88 88),(R u84 Z1453 84)⟩,⟨Z2235,Z5643,Z2235,Z2235⟩,⟨(R Z2888 u88 88),Z6416,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4236,Z7139,(R (R Z720 u74 74) u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5135 u60 60) u124 124),Z7757,(R u93 Z1593 93)⟩,⟨(R u45 Z2334 45),(R (R Z5771 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3208,Z6584,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,Z6770,(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),Z4584,(R Z7340 u88 88),(R u29 Z1044 29)⟩,⟨Z1859,Z5299,Z1859,Z1859⟩,⟨(R u113 Z2556 113),Z6030,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3774,Z6871,(R Z295 u72 72)⟩,⟨Z1327,(R (R Z4918 u60 60) u124 124),Z7566,Z1327⟩,⟨(R u109 Z2116 109),Z5527,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2778,(R Z6210 u74 74),Z2778,Z2778⟩⟩,⟨⟨Z559,Z4103,Z7028,Z559⟩,⟨(R u93 Z1491 93),(R (R Z5051 u60 60) u124 124),(R Z7679 u88 88),(R u93 Z1491 93)⟩,⟨Z2257,Z5667,Z2257,Z2257⟩,⟨Z2971,(R Z6466 u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u16 Z783 16),Z4328,(R (R Z7176 u74 74) u88 88),(R u16 Z783 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5159,Z7786,(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2381,(R (R Z5808 u60 60) u124 124),Z2381,Z2381⟩,⟨Z3267,Z6654,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,Z6804,(R u1 Z90 1)⟩,⟨Z1119,Z4619,Z7369,Z1119⟩,⟨(R Z1946 u40 40),Z5426,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2603 113),Z6076,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3829,(R Z6908 u74 74),(R u8 Z354 8)⟩,⟨Z1383,Z4957,Z7594,Z1383⟩,⟨Z2174,Z5567,Z2174,Z2174⟩,⟨(R u103 Z2816 103),Z6268,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z575,Z4147,(R Z7083 u88 88),Z575⟩,⟨(R u29 Z1507 29),Z5088,Z7699,(R u29 Z1507 29)⟩,⟨(R Z2289 u124 124),(R (R Z5705 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3021 u60 60),Z6500,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4375,(R (R Z7233 u74 74) u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1753,Z5185,Z7828,Z1753⟩,⟨(R u109 Z2424 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3306,Z6696,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3653,(R Z6826 u88 88),(R u65 Z129 65)⟩,⟨Z1170,Z4694,(R Z7501 u88 88),Z1170⟩,⟨Z1969,Z5460,Z1969,Z1969⟩,⟨(R u84 Z2661 84),Z6114,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z465,Z3876,Z6966,Z465⟩,⟨Z1414,(R (R Z4988 u60 60) u124 124),Z7632,Z1414⟩,⟨Z2211,Z5587,Z2211,Z2211⟩,⟨Z2851,Z6368,Z2851,Z2851⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4187,(R Z7116 u88 88),(R (R Z613 u74 74) u80 80)⟩,⟨(R u29 Z1554 29),Z5108,Z7729,(R u29 Z1554 29)⟩,⟨(R u109 Z2317 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6548,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z927,Z4467,(R Z7258 u74 74),Z927⟩,⟨Z1799,Z5224,Z7852,Z1799⟩,⟨(R u113 Z2506 113),Z5960,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,Z6730,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R Z6754 u74 74),(R u65 Z25 65)⟩,⟨(R u84 Z1024 84),(R (R Z4543 u60 60) u124 124),Z7313,(R u84 Z1024 84)⟩,⟨Z1847,(R (R Z5265 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2528 49),Z6008,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z255,Z3738,Z6851,Z255⟩,⟨(R u29 Z1255 29),(R (R Z4727 u60 60) u124 124),Z7538,(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5502,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2754,(R Z6170 u74 74),Z2754,Z2754⟩⟩,⟨⟨Z543,Z4074,Z6999,Z543⟩,⟨(R u29 Z1470 29),Z5024,(R Z7658 u88 88),(R u29 Z1470 29)⟩,⟨Z2239,(R (R Z5647 u60 60) u124 124),Z2239,Z2239⟩,⟨(R u113 Z2921 113),Z6432,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z750,(R (R Z4243 u60 60) u124 124),Z7153,Z750⟩,⟨(R u16 Z1623 16),Z5139,Z7764,(R u16 Z1623 16)⟩,⟨(R u45 Z2338 45),Z5781,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3233,Z6596,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,Z6777,(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),Z4599,Z7344,(R u93 Z1077 93)⟩,⟨(R u104 Z1863 104),(R (R Z5304 u60 60) u124 124),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2575,Z6048,Z2575,Z2575⟩⟩,⟨⟨(R Z299 u72 72),Z3799,Z6875,(R Z299 u72 72)⟩,⟨(R Z1354 u74 74),Z4923,(R Z7571 u88 88),(R Z1354 u74 74)⟩,⟨Z2136,Z5533,Z2136,Z2136⟩,⟨Z2783,(R Z6222 u74 74),Z2783,Z2783⟩⟩,⟨⟨Z563,(R (R Z4111 u60 60) u124 124),Z7034,Z563⟩,⟨(R u93 Z1495 93),(R (R Z5055 u60 60) u124 124),(R Z7685 u88 88),(R u93 Z1495 93)⟩,⟨(R Z2266 u60 60),Z5688,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z2989,(R Z6473 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z787 16),Z4336,(R Z7187 u74 74),(R u16 Z787 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5163,Z7793,(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2394 45),(R (R Z5814 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3274,Z6668,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,Z6809,(R u1 Z101 1)⟩,⟨Z1140,(R (R Z4662 u60 60) u124 124),Z7382,Z1140⟩,⟨(R Z1950 u40 40),Z5434,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2613 113),Z6084,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3847,(R Z6916 u74 74),(R u8 Z359 8)⟩,⟨Z1396,Z4964,Z7604,Z1396⟩,⟨(R Z2184 u74 74),Z5571,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u103 Z2827 103),Z6280,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z579,Z4152,Z7094,Z579⟩,⟨(R u93 Z1527 93),Z5093,Z7704,(R u93 Z1527 93)⟩,⟨(R Z2294 u124 124),(R (R Z5714 u60 60) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3044,Z6516,Z3044,Z3044⟩⟩,⟨⟨Z883,Z4408,(R Z7238 u74 74),Z883⟩,⟨Z1760,Z5189,Z7833,Z1760⟩,⟨(R Z2456 u40 40),(R (R Z5863 u60 60) u124 124),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨(R Z3313 u124 124),Z6708,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3672,Z6830,(R u8 Z159 8)⟩,⟨(R Z1195 u88 88),(R (R Z4699 u60 60) u124 124),(R Z7506 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5467,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u84 Z2673 84),(R Z6122 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z476,Z3880,(R Z6973 u88 88),Z476⟩,⟨(R (R Z1435 u20 20) u60 60),Z4996,(R Z7638 u88 88),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2217,Z5603,Z2217,Z2217⟩,⟨(R Z2864 u40 40),Z6384,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z4200,Z7121,(R (R Z617 u74 74) u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5112 u60 60) u124 124),Z7735,(R u29 Z1564 29)⟩,⟨(R u109 Z2321 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3180,Z6556,Z3180,Z3180⟩⟩,⟨⟨Z954,Z4492,(R Z7263 u74 74),Z954⟩,⟨Z1811,Z5231,Z1811,Z1811⟩,⟨(R u113 Z2510 113),Z5968,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3357,Z6735,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3496,(R Z6759 u74 74),(R u65 Z29 65)⟩,⟨(R u84 Z1031 84),Z4556,Z7330,(R u84 Z1031 84)⟩,⟨(R u104 Z1851 104),Z5280,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2532 49),Z6016,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z267,Z3759,Z6855,Z267⟩,⟨(R u93 Z1292 93),Z4904,Z7549,(R u93 Z1292 93)⟩,⟨(R u104 Z2068 104),(R (R Z5507 u60 60) u124 124),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2764,(R Z6184 u74 74),Z2764,Z2764⟩⟩,⟨⟨Z547,Z4082,Z7007,Z547⟩,⟨(R u29 Z1483 29),(R (R Z5039 u60 60) u124 124),(R Z7669 u88 88),(R u29 Z1483 29)⟩,⟨Z2243,Z5653,Z2243,Z2243⟩,⟨(R u113 Z2939 113),Z6444,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z773 u80 80),Z4251,Z7157,(R Z773 u80 80)⟩,⟨Z1628,(R (R Z5145 u60 60) u124 124),Z7776,Z1628⟩,⟨(R u109 Z2358 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3242,Z6634,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,Z6795,(R u65 Z64 65)⟩,⟨Z1095,Z4606,Z7353,Z1095⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5309,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2579 49),(R Z6056 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3816,Z6879,(R Z326 u39 39)⟩,⟨(R Z1358 u74 74),Z4932,(R Z7577 u88 88),(R Z1358 u74 74)⟩,⟨Z2156,(R (R Z5539 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2787,(R Z6232 u74 74),Z2787,Z2787⟩⟩,⟨⟨Z567,Z4123,(R Z7050 u74 74),Z567⟩,⟨(R u93 Z1499 93),Z5064,Z7690,(R u93 Z1499 93)⟩,⟨Z2272,(R (R Z5695 u60 60) u124 124),Z2272,Z2272⟩,⟨(R Z2993 u124 124),(R Z6478 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4352,(R (R Z7215 u74 74) u88 88),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1712,(R (R Z5175 u60 60) u124 124),Z7819,Z1712⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5843,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3284,Z6676,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,Z6817,(R u65 Z115 65)⟩,⟨(R Z1145 u88 88),Z4675,Z7391,(R Z1145 u88 88)⟩,⟨(R u104 Z1961 104),(R (R Z5440 u60 60) u124 124),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u113 Z2617 113),Z6090,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3855,Z6930,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1406,Z4969,Z7615,Z1406⟩,⟨(R Z2188 u74 74),(R (R Z5578 u60 60) u124 124),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z2835,Z6292,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z583 16),Z4167,Z7100,(R u16 Z583 16)⟩,⟨(R u93 Z1531 93),Z5098,Z7715,(R u93 Z1531 93)⟩,⟨(R u45 Z2303 45),Z5721,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3049 u124 124),Z6528,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4427,(R Z7247 u74 74),(R Z907 u20 20)⟩,⟨Z1765,Z5208,Z7842,Z1765⟩,⟨Z2473,(R (R Z5867 u60 60) u124 124),Z2473,Z2473⟩,⟨Z3318,Z6715,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3707,Z6836,(R u84 Z181 84)⟩,⟨(R Z1199 u88 88),Z4704,(R Z7510 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5475,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u113 Z2713 113),Z6136,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z513,Z3884,(R Z6978 u88 88),Z513⟩,⟨Z1440,Z5003,(R Z7643 u88 88),Z1440⟩,⟨Z2222,Z5618,Z2222,Z2222⟩,⟨(R u104 Z2869 104),Z6392,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4212,Z7127,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),Z5122,Z7740,(R u29 Z1569 29)⟩,⟨(R u109 Z2325 109),Z5748,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3195,Z6565,Z3195,Z3195⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4504 u60 60) u124 124),(R Z7274 u74 74),(R Z960 u20 20)⟩,⟨Z1821,Z5241,Z1821,Z1821⟩,⟨(R u113 Z2514 113),Z5980,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3417,Z6739,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3452,Z6746,(R u1 Z18 1)⟩,⟨(R u84 Z971 84),Z4520,(R Z7281 u74 74),(R u84 Z971 84)⟩,⟨Z1832,Z5253,Z1832,Z1832⟩,⟨(R u113 Z2519 113),Z5990,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3718,Z6843,(R u1 Z195 1)⟩,⟨(R u8 Z1209 8),Z4714,Z7522,(R u8 Z1209 8)⟩,⟨(R u103 Z2019 103),(R (R Z5491 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2737,Z6150,Z2737,Z2737⟩⟩,⟨⟨Z531,Z4051,Z6983,Z531⟩,⟨(R u84 Z1447 84),Z5011,(R Z7649 u88 88),(R u84 Z1447 84)⟩,⟨Z2230,Z5633,Z2230,Z2230⟩,⟨(R u104 Z2878 104),Z6408,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z696,Z4228,Z7135,Z696⟩,⟨(R u93 Z1590 93),Z5131,Z7752,(R u93 Z1590 93)⟩,⟨(R u45 Z2331 45),Z5755,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3200,Z6578,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z6766,Z35⟩,⟨(R u84 Z1039 84),(R (R Z4578 u60 60) u124 124),(R Z7336 u88 88),(R u84 Z1039 84)⟩,⟨(R u104 Z1856 104),(R (R Z5295 u60 60) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2553 113),Z6024,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z292,Z3765,Z6867,Z292⟩,⟨Z1321,Z4915,Z7559,Z1321⟩,⟨(R u45 Z2095 45),Z5522,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2775,(R Z6194 u74 74),Z2775,Z2775⟩⟩,⟨⟨Z556,Z4095,Z7025,Z556⟩,⟨(R u93 Z1488 93),Z5047,(R Z7675 u88 88),(R u93 Z1488 93)⟩,⟨Z2251,(R (R Z5660 u60 60) u124 124),Z2251,Z2251⟩,⟨Z2965,(R Z6456 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z780 16),Z4318,Z7170,(R u16 Z780 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5155,Z7781,(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2363 109),Z5801,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3263,Z6648,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3589,Z6801,(R Z87 u74 74)⟩,⟨Z1114,Z4614,Z7361,Z1114⟩,⟨Z1924,Z5420,Z1924,Z1924⟩,⟨(R u49 Z2590 49),Z6066,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3825,Z6896,(R u103 Z344 103)⟩,⟨Z1370,Z4952,Z7590,Z1370⟩,⟨Z2165,Z5552,Z2165,Z2165⟩,⟨(R Z2810 u39 39),Z6252,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z572 16),Z4134,Z7063,(R u16 Z572 16)⟩,⟨(R u29 Z1504 29),(R (R Z5070 u60 60) u124 124),Z7695,(R u29 Z1504 29)⟩,⟨Z2281,Z5700,Z2281,Z2281⟩,⟨(R Z2998 u124 124),(R Z6490 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4360 u60 60) u124 124),(R (R Z7229 u74 74) u88 88),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1737,Z5181,Z7825,Z1737⟩,⟨(R u109 Z2421 109),(R (R Z5851 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3299,Z6684,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R Z6823 u88 88),(R u65 Z126 65)⟩,⟨Z1155,(R (R Z4684 u60 60) u124 124),Z7491,Z1155⟩,⟨(R u104 Z1966 104),Z5449,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6102 u74 74),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z3873,Z6956,(R u65 Z447 65)⟩,⟨Z1411,Z4977,Z7626,Z1411⟩,⟨Z2203,Z5583,Z2203,Z2203⟩,⟨Z2845,Z6362,Z2845,Z2845⟩⟩,⟨⟨Z601,(R (R Z4180 u60 60) u124 124),(R Z7111 u88 88),Z601⟩,⟨(R u93 Z1536 93),Z5104,Z7724,(R u93 Z1536 93)⟩,⟨(R u109 Z2314 109),Z5736,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6542,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4459 u60 60) u124 124),(R Z7254 u74 74),(R u84 Z923 84)⟩,⟨Z1789,(R (R Z5219 u60 60) u124 124),Z7848,Z1789⟩,⟨(R u49 Z2492 49),Z5954,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3333,Z6726,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R Z6751 u74 74),(R u65 Z22 65)⟩,⟨(R u84 Z1018 84),Z4539,(R Z7290 u74 74),(R u84 Z1018 84)⟩,⟨(R Z1840 u40 40),Z5261,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2524 49),Z6002,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,Z6847,(R u65 Z233 65)⟩,⟨(R u8 Z1217 8),(R (R Z4723 u60 60) u124 124),Z7532,(R u8 Z1217 8)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5499,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2748,Z6160,Z2748,Z2748⟩⟩,⟨⟨Z539,Z4062,Z6994,Z539⟩,⟨(R u84 Z1456 84),Z5019,(R Z7654 u88 88),(R u84 Z1456 84)⟩,⟨Z2236,(R (R Z5644 u60 60) u124 124),Z2236,Z2236⟩,⟨Z2893,Z6424,Z2893,Z2893⟩⟩,⟨⟨(R Z721 u80 80),Z4239,Z7143,(R Z721 u80 80)⟩,⟨(R u93 Z1594 93),Z5136,Z7758,(R u93 Z1594 93)⟩,⟨(R u45 Z2335 45),Z5775,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,Z6588,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,Z6772,(R u1 Z39 1)⟩,⟨(R u29 Z1056 29),Z4587,(R Z7341 u88 88),(R u29 Z1056 29)⟩,⟨Z1860,(R (R Z5300 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u113 Z2557 113),(R Z6034 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3793,Z6872,(R Z296 u72 72)⟩,⟨Z1329,Z4919,(R Z7567 u88 88),Z1329⟩,⟨(R u109 Z2121 109),Z5528,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2780,(R Z6212 u74 74),Z2780,Z2780⟩⟩,⟨⟨Z560,Z4104,Z7029,Z560⟩,⟨(R u93 Z1492 93),Z5052,(R Z7680 u88 88),(R u93 Z1492 93)⟩,⟨Z2260,(R (R Z5669 u60 60) u124 124),Z2260,Z2260⟩,⟨(R Z2972 u60 60),(R Z6468 u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 Z784 16),Z4330,(R Z7177 u74 74),(R u16 Z784 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5160,Z7789,(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2382,Z5809,Z2382,Z2382⟩,⟨Z3268,Z6656,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,Z6805,(R u1 Z91 1)⟩,⟨Z1121,Z4652,Z7377,Z1121⟩,⟨(R Z1947 u40 40),Z5427,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2604 113),Z6078,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3830,(R Z6910 u74 74),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1386,Z4961,Z7596,Z1386⟩,⟨Z2176,Z5568,Z2176,Z2176⟩,⟨(R u103 Z2819 103),Z6272,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 Z576 16),Z4148,Z7084,(R u16 Z576 16)⟩,⟨(R u29 Z1508 29),Z5090,Z7700,(R u29 Z1508 29)⟩,⟨(R Z2291 u124 124),(R (R Z5706 u60 60) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3023 u60 60),Z6508,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4384,(R (R Z7235 u74 74) u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,Z5186,Z7829,Z1755⟩,⟨Z2435,Z5859,Z2435,Z2435⟩,⟨Z3310,Z6700,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,(R Z6827 u88 88),(R u65 Z130 65)⟩,⟨Z1172,Z4696,(R Z7502 u88 88),Z1172⟩,⟨Z1975,(R (R Z5461 u60 60) u124 124),Z1975,Z1975⟩,⟨(R u84 Z2664 84),Z6116,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z471,Z3877,Z6970,Z471⟩,⟨Z1416,Z4989,(R Z7633 u88 88),Z1416⟩,⟨Z2212,Z5592,Z2212,Z2212⟩,⟨Z2853,Z6376,Z2853,Z2853⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z4194,(R Z7117 u88 88),(R (R Z614 u74 74) u80 80)⟩,⟨(R u29 Z1555 29),Z5109,Z7731,(R u29 Z1555 29)⟩,⟨(R u109 Z2318 109),Z5741,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6550,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z934,Z4470,(R Z7259 u74 74),Z934⟩,⟨Z1800,Z5226,Z1800,Z1800⟩,⟨(R u113 Z2507 113),(R Z5962 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3351,(R Z6731 u74 74),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R Z6755 u74 74),(R u65 Z26 65)⟩,⟨(R u84 Z1025 84),(R (R Z4544 u60 60) u124 124),(R Z7320 u88 88),(R u84 Z1025 84)⟩,⟨Z1848,Z5266,Z1848,Z1848⟩,⟨(R u49 Z2529 49),Z6010,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3739,Z6852,(R u8 Z261 8)⟩,⟨(R u93 Z1281 93),(R (R Z4728 u60 60) u124 124),Z7546,(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z5503 u60 60) u124 124),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2756,(R Z6172 u74 74),Z2756,Z2756⟩⟩,⟨⟨Z544,Z4075,Z7002,Z544⟩,⟨(R u29 Z1471 29),(R (R Z5026 u60 60) u124 124),(R Z7659 u88 88),(R u29 Z1471 29)⟩,⟨Z2240,Z5648,Z2240,Z2240⟩,⟨(R u113 Z2927 113),Z6434,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z767,(R (R Z4244 u60 60) u124 124),Z7154,Z767⟩,⟨Z1624,Z5141,Z7765,Z1624⟩,⟨(R u45 Z2339 45),Z5782,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3234,Z6600,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3545,Z6778,(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),Z4602,Z7346,(R u93 Z1082 93)⟩,⟨Z1864,Z5305,Z1864,Z1864⟩,⟨(R u49 Z2576 49),Z6050,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3800,Z6876,Z300⟩,⟨Z1355,Z4924,(R Z7573 u88 88),Z1355⟩,⟨Z2150,Z5535,Z2150,Z2150⟩,⟨Z2784,(R Z6224 u74 74),Z2784,Z2784⟩⟩,⟨⟨Z564,(R (R Z4112 u60 60) u124 124),Z7035,Z564⟩,⟨(R u93 Z1496 93),Z5056,(R Z7686 u88 88),(R u93 Z1496 93)⟩,⟨(R Z2267 u60 60),(R (R Z5690 u60 60) u124 124),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z2990,(R Z6474 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4343,(R (R Z7203 u74 74) u88 88),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5172,Z7795,(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2395 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3278,Z6670,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,Z6811,(R u1 Z102 1)⟩,⟨(R Z1142 u88 88),(R (R Z4663 u60 60) u124 124),Z7386,(R Z1142 u88 88)⟩,⟨(R u104 Z1951 104),Z5436,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2614 113),Z6086,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3849,Z6923,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1401,Z4965,Z7612,Z1401⟩,⟨(R Z2185 u74 74),Z5572,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u103 Z2830 103),Z6284,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z580,Z4155,(R Z7095 u88 88),Z580⟩,⟨(R u93 Z1528 93),Z5095,Z7712,(R u93 Z1528 93)⟩,⟨(R u45 Z2297 45),Z5716,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3046 u124 124),Z6520,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4410 u60 60) u124 124),(R Z7239 u74 74),(R Z904 u20 20)⟩,⟨Z1761,(R (R Z5190 u60 60) u124 124),Z7834,Z1761⟩,⟨(R u104 Z2466 104),Z5864,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3314,Z6710,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3674,Z6832,(R Z165 u20 20)⟩,⟨(R Z1196 u88 88),(R (R Z4700 u60 60) u124 124),(R Z7507 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5468,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R Z2675 u124 124),(R Z6124 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z478,Z3881,(R Z6975 u88 88),Z478⟩,⟨(R (R Z1437 u20 20) u60 60),Z4997,(R Z7640 u88 88),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2218,(R (R Z5605 u60 60) u124 124),Z2218,Z2218⟩,⟨(R Z2866 u40 40),Z6386,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4203,Z7123,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),Z5113,Z7736,(R u29 Z1565 29)⟩,⟨(R u109 Z2322 109),Z5745,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3181,Z6557,Z3181,Z3181⟩⟩,⟨⟨(R Z957 u20 20),Z4500,(R Z7264 u74 74),(R Z957 u20 20)⟩,⟨Z1815,(R (R Z5232 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2511 113),Z5974,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3359,(R Z6736 u88 88),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3498,(R Z6760 u74 74),(R u65 Z30 65)⟩,⟨(R u84 Z1035 84),Z4567,Z7331,(R u84 Z1035 84)⟩,⟨Z1852,Z5281,Z1852,Z1852⟩,⟨(R u113 Z2549 113),Z6017,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z281,Z3760,Z6863,Z281⟩,⟨(R u93 Z1293 93),Z4906,Z7550,(R u93 Z1293 93)⟩,⟨(R u104 Z2070 104),Z5514,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2768,(R (R Z6186 u74 74) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z548,Z4083,Z7016,Z548⟩,⟨(R u93 Z1484 93),Z5040,(R Z7670 u88 88),(R u93 Z1484 93)⟩,⟨Z2244,Z5654,Z2244,Z2244⟩,⟨Z2942,Z6448,Z2942,Z2942⟩⟩,⟨⟨(R Z774 u80 80),Z4252,Z7158,(R Z774 u80 80)⟩,⟨Z1645,Z5146,Z7777,Z1645⟩,⟨(R u109 Z2359 109),Z5797,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3245,Z6636,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z6796,(R u65 Z65 65)⟩,⟨Z1102,Z4608,Z7355,Z1102⟩,⟨(R u109 Z1906 109),(R (R Z5310 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2586 49),Z6058,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z340,Z3818,Z6880,Z340⟩,⟨(R Z1359 u74 74),Z4933,Z7581,(R Z1359 u74 74)⟩,⟨Z2157,Z5540,Z2157,Z2157⟩,⟨Z2789,Z6238,Z2789,Z2789⟩⟩,⟨⟨Z568,Z4124,(R Z7056 u88 88),Z568⟩,⟨Z1500,Z5066,Z7691,Z1500⟩,⟨Z2273,Z5696,Z2273,Z2273⟩,⟨(R Z2994 u124 124),(R Z6480 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4354,(R Z7220 u74 74),(R u16 Z793 16)⟩,⟨Z1723,Z5176,Z7821,Z1723⟩,⟨(R u109 Z2411 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3292,Z6677,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R Z6818 u88 88),(R u65 Z116 65)⟩,⟨Z1146,Z4676,Z7394,Z1146⟩,⟨(R u104 Z1962 104),Z5441,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2626,Z6093,Z2626,Z2626⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3857,(R Z6947 u88 88),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1407,Z4972,Z7616,Z1407⟩,⟨Z2189,Z5579,Z2189,Z2189⟩,⟨Z2840,Z6352,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z584 16),Z4172,Z7106,(R u16 Z584 16)⟩,⟨(R u93 Z1532 93),(R (R Z5099 u60 60) u124 124),Z7716,(R u93 Z1532 93)⟩,⟨(R u45 Z2305 45),(R (R Z5722 u60 60) u124 124),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3050 u124 124),Z6530,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z908,Z4444,(R Z7248 u74 74),Z908⟩,⟨Z1773,Z5211,Z7844,Z1773⟩,⟨(R u104 Z2475 104),Z5868,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3319,(R Z6719 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z182,Z3708,Z6838,Z182⟩,⟨Z1200,Z4708,(R Z7511 u88 88),Z1200⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5476,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u113 Z2714 113),Z6142,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z518,Z3885,(R Z6979 u88 88),Z518⟩,⟨(R u84 Z1441 84),Z5007,(R Z7645 u88 88),(R u84 Z1441 84)⟩,⟨Z2223,Z5620,Z2223,Z2223⟩,⟨Z2871,Z6396,Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4214,Z7128,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z5124 u60 60) u124 124),Z7748,(R u93 Z1580 93)⟩,⟨(R u109 Z2326 109),Z5749,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3196,Z6566,Z3196,Z3196⟩⟩,⟨⟨Z962,Z4511,(R Z7275 u74 74),Z962⟩,⟨Z1822,Z5242,Z1822,Z1822⟩,⟨(R u113 Z2515 113),(R Z5982 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3422,Z6741,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3455,Z6747,(R u65 Z19 65)⟩,⟨(R u84 Z972 84),Z4527,(R Z7282 u74 74),(R u84 Z972 84)⟩,⟨Z1833,Z5254,Z1833,Z1833⟩,⟨(R u113 Z2521 113),Z5992,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,Z6844,(R u65 Z221 65)⟩,⟨Z1210,Z4716,Z7524,Z1210⟩,⟨(R u103 Z2021 103),Z5493,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2742,Z6152,Z2742,Z2742⟩⟩,⟨⟨Z533,Z4052,Z6985,Z533⟩,⟨(R u84 Z1450 84),Z5012,(R Z7650 u88 88),(R u84 Z1450 84)⟩,⟨Z2231,(R (R Z5635 u60 60) u124 124),Z2231,Z2231⟩,⟨(R u104 Z2880 104),Z6410,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4231,Z7136,(R (R Z718 u74 74) u80 80)⟩,⟨(R u93 Z1591 93),Z5132,Z7753,(R u93 Z1591 93)⟩,⟨(R u45 Z2332 45),(R (R Z5758 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3205,Z6580,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R Z6767 u88 88),(R u1 Z36 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z4579 u60 60) u124 124),(R Z7337 u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u104 Z1857 104),Z5296,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2554 113),Z6026,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z293,Z3767,Z6868,Z293⟩,⟨Z1322,Z4916,Z7560,Z1322⟩,⟨(R u109 Z2110 109),Z5525,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2776,(R Z6196 u74 74),Z2776,Z2776⟩⟩,⟨⟨Z557,Z4096,Z7026,Z557⟩,⟨(R u93 Z1489 93),(R (R Z5048 u60 60) u124 124),(R Z7676 u88 88),(R u93 Z1489 93)⟩,⟨Z2253,Z5661,Z2253,Z2253⟩,⟨(R Z2969 u60 60),(R Z6458 u88 88),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 Z781 16),Z4319,Z7171,(R u16 Z781 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5156,Z7782,(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2364 109),(R (R Z5804 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3264,Z6650,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z6802,Z88⟩,⟨Z1117,Z4615,Z7363,Z1117⟩,⟨Z1943,Z5422,Z1943,Z1943⟩,⟨(R u49 Z2591 49),Z6068,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3826,(R Z6901 u74 74),(R u103 Z346 103)⟩,⟨Z1375,Z4955,Z7592,Z1375⟩,⟨Z2170,Z5553,Z2170,Z2170⟩,⟨(R Z2813 u39 39),Z6256,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z573,Z4136,Z7066,Z573⟩,⟨(R u29 Z1505 29),Z5071,Z7696,(R u29 Z1505 29)⟩,⟨Z2283,Z5701,Z2283,Z2283⟩,⟨Z2999,(R Z6492 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4364,(R (R Z7231 u74 74) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,Z5183,Z7826,Z1749⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5852,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3300,Z6688,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R Z6824 u88 88),(R u65 Z127 65)⟩,⟨Z1158,Z4687,Z7494,Z1158⟩,⟨Z1967,Z5455,Z1967,Z1967⟩,⟨(R (R Z2653 u20 20) u60 60),Z6106,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z452 65),Z3874,Z6958,(R u65 Z452 65)⟩,⟨Z1412,Z4978,Z7629,Z1412⟩,⟨Z2209,(R (R Z5584 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2847,Z6364,Z2847,Z2847⟩⟩,⟨⟨Z611,Z4183,(R Z7113 u88 88),Z611⟩,⟨Z1552,Z5105,Z7725,Z1552⟩,⟨(R u109 Z2315 109),Z5738,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6544,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4460 u60 60) u124 124),(R Z7255 u74 74),(R u84 Z924 84)⟩,⟨(R Z1791 u39 39),Z5220,Z7850,(R Z1791 u39 39)⟩,⟨(R u49 Z2496 49),Z5956,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3335,Z6728,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R (R Z6752 u74 74) u88 88),(R u65 Z23 65)⟩,⟨(R u84 Z1019 84),Z4540,(R Z7292 u74 74),(R u84 Z1019 84)⟩,⟨(R u104 Z1845 104),Z5263,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2525 49),Z6004,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3735,Z6849,Z244⟩,⟨(R u8 Z1221 8),(R (R Z4724 u60 60) u124 124),Z7533,(R u8 Z1221 8)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5500 u60 60) u124 124),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2749,Z6164,Z2749,Z2749⟩⟩,⟨⟨Z541,Z4063,Z6995,Z541⟩,⟨(R Z1462 u124 124),Z5022,(R Z7655 u88 88),(R Z1462 u124 124)⟩,⟨Z2237,Z5645,Z2237,Z2237⟩,⟨(R u49 Z2895 49),Z6428,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z724,Z4240,Z7144,Z724⟩,⟨(R u93 Z1595 93),Z5137,Z7761,(R u93 Z1595 93)⟩,⟨(R u45 Z2336 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3211,Z6589,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3533,Z6774,(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),Z4588,(R Z7342 u88 88),(R u93 Z1070 93)⟩,⟨(R u104 Z1861 104),Z5301,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2558 113),Z6038,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3794,Z6873,(R Z297 u72 72)⟩,⟨Z1342,Z4920,(R Z7568 u88 88),Z1342⟩,⟨(R u109 Z2122 109),(R (R Z5529 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2781,(R Z6214 u74 74),Z2781,Z2781⟩⟩,⟨⟨Z561,Z4107,Z7030,Z561⟩,⟨(R u93 Z1493 93),Z5053,(R Z7681 u88 88),(R u93 Z1493 93)⟩,⟨Z2264,Z5675,Z2264,Z2264⟩,⟨Z2978,(R Z6470 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4332,(R Z7181 u74 74),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5161,Z7790,(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2383 45),Z5810,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3272,Z6660,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R Z6806 u88 88),(R u1 Z92 1)⟩,⟨Z1127,Z4656,Z7378,Z1127⟩,⟨(R Z1948 u40 40),(R (R Z5428 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2605 113),Z6080,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3835,(R Z6912 u74 74),(R u8 Z356 8)⟩,⟨Z1394,Z4962,Z7598,Z1394⟩,⟨Z2179,(R (R Z5569 u60 60) u124 124),Z2179,Z2179⟩,⟨(R u103 Z2821 103),Z6274,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z577 16),Z4150,Z7088,(R u16 Z577 16)⟩,⟨(R u29 Z1509 29),Z5091,Z7702,(R u29 Z1509 29)⟩,⟨(R Z2292 u124 124),Z5711,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3038,Z6512,Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4388,(R (R Z7236 u74 74) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,(R (R Z5187 u60 60) u124 124),Z7831,Z1756⟩,⟨(R u16 Z2442 16),(R (R Z5860 u60 60) u124 124),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨(R Z3311 u124 124),Z6704,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z3656,(R Z6828 u88 88),Z139⟩,⟨Z1190,(R (R Z4697 u60 60) u124 124),(R Z7503 u88 88),Z1190⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5463,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u84 Z2667 84),Z6118,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z472,Z3878,(R Z6971 u88 88),Z472⟩,⟨Z1419,Z4991,(R Z7634 u88 88),Z1419⟩,⟨Z2213,Z5593,Z2213,Z2213⟩,⟨Z2855,Z6380,Z2855,Z2855⟩⟩,⟨⟨(R Z615 u74 74),Z4195,Z7118,(R Z615 u74 74)⟩,⟨(R u29 Z1556 29),Z5110,Z7732,(R u29 Z1556 29)⟩,⟨(R u109 Z2319 109),Z5742,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,Z6552,Z3158,Z3158⟩⟩,⟨⟨Z936,Z4475,(R Z7260 u74 74),Z936⟩,⟨(R u103 Z1808 103),Z5229,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2508 113),(R Z5964 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3352,Z6732,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,(R Z6757 u74 74),(R u65 Z27 65)⟩,⟨(R u84 Z1029 84),Z4547,Z7323,(R u84 Z1029 84)⟩,⟨(R u104 Z1849 104),Z5267,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2530 49),Z6012,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3756,Z6853,(R u8 Z262 8)⟩,⟨(R u93 Z1286 93),Z4731,Z7547,(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5504,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2757,(R Z6180 u74 74),Z2757,Z2757⟩⟩,⟨⟨Z545,Z4079,Z7003,Z545⟩,⟨(R u29 Z1472 29),Z5027,(R Z7667 u88 88),(R u29 Z1472 29)⟩,⟨Z2241,(R (R Z5650 u60 60) u124 124),Z2241,Z2241⟩,⟨(R u113 Z2933 113),Z6436,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z771 u80 80),Z4247,Z7155,(R Z771 u80 80)⟩,⟨(R u16 Z1625 16),Z5143,Z7767,(R u16 Z1625 16)⟩,⟨(R u109 Z2356 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3235,Z6630,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3546,Z6793,(R u1 Z45 1)⟩,⟨(R u93 Z1088 93),Z4603,Z7347,(R u93 Z1088 93)⟩,⟨Z1868,(R (R Z5307 u60 60) u124 124),Z1868,Z1868⟩,⟨(R u49 Z2577 49),Z6052,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3810,Z6877,(R u8 Z302 8)⟩,⟨(R Z1356 u74 74),Z4926,(R Z7575 u88 88),(R Z1356 u74 74)⟩,⟨Z2151,Z5537,Z2151,Z2151⟩,⟨Z2785,(R Z6228 u74 74),Z2785,Z2785⟩⟩,⟨⟨Z565,Z4115,Z7036,Z565⟩,⟨(R u93 Z1497 93),Z5058,(R Z7687 u88 88),(R u93 Z1497 93)⟩,⟨(R Z2268 u60 60),Z5693,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z2991,(R Z6475 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z790 16),Z4344,(R Z7210 u74 74),(R u16 Z790 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5173,Z7796,(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2398 45),(R (R Z5840 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3279,Z6672,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,Z6813,(R u1 Z103 1)⟩,⟨(R Z1143 u88 88),(R (R Z4664 u60 60) u124 124),Z7387,(R Z1143 u88 88)⟩,⟨Z1956,Z5438,Z1956,Z1956⟩,⟨(R u113 Z2615 113),Z6088,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3850,Z6925,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1402,Z4967,Z7613,Z1402⟩,⟨(R Z2186 u74 74),(R (R Z5574 u60 60) u124 124),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2831,Z6288,Z2831,Z2831⟩⟩,⟨⟨Z581,Z4156,Z7096,Z581⟩,⟨(R u93 Z1529 93),Z5096,Z7713,(R u93 Z1529 93)⟩,⟨(R u45 Z2299 45),Z5719,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3047 u124 124),Z6522,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4411 u60 60) u124 124),(R Z7241 u74 74),(R Z905 u20 20)⟩,⟨Z1762,(R (R Z5191 u60 60) u124 124),Z7835,Z1762⟩,⟨(R u104 Z2469 104),Z5865,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R Z3315 u124 124),Z6712,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3675,Z6833,(R u84 Z175 84)⟩,⟨(R Z1197 u88 88),Z4702,(R Z7508 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5470 u60 60) u124 124),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u49 Z2682 49),Z6128,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z483,Z3882,(R Z6976 u88 88),Z483⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z4999 u60 60) u124 124),(R Z7641 u88 88),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2219,Z5612,Z2219,Z2219⟩,⟨Z2867,Z6388,Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4207,Z7124,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1566 29),Z5118,Z7738,(R u29 Z1566 29)⟩,⟨(R u109 Z2323 109),Z5746,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3182,Z6560,Z3182,Z3182⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4502 u60 60) u124 124),(R Z7272 u74 74),(R Z958 u20 20)⟩,⟨Z1818,Z5233,Z1818,Z1818⟩,⟨(R u113 Z2512 113),Z5976,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3385,Z6737,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R Z6761 u74 74),(R u65 Z31 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4568,(R Z7332 u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1853,(R (R Z5282 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6018,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z282,Z3761,Z6864,Z282⟩,⟨Z1304,Z4907,Z7551,Z1304⟩,⟨(R u104 Z2073 104),Z5516,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2769,(R (R Z6188 u74 74) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z550,Z4084,Z7017,Z550⟩,⟨(R u93 Z1485 93),Z5042,(R Z7671 u88 88),(R u93 Z1485 93)⟩,⟨Z2246,Z5656,Z2246,Z2246⟩,⟨Z2946,(R Z6450 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z776,Z4314,Z7165,Z776⟩,⟨(R (R Z1653 u80 80) u88 88),Z5147,Z7778,(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2360 109),Z5798,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3258,Z6640,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3581,Z6797,(R u65 Z67 65)⟩,⟨Z1107,(R (R Z4610 u60 60) u124 124),Z7356,Z1107⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5311 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2587 49),Z6060,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3821,Z6881,(R u103 Z341 103)⟩,⟨Z1360,(R (R Z4934 u60 60) u124 124),Z7583,Z1360⟩,⟨Z2158,Z5541,Z2158,Z2158⟩,⟨Z2792,Z6244,Z2792,Z2792⟩⟩,⟨⟨Z569,Z4130,Z7058,Z569⟩,⟨(R u29 Z1501 29),Z5067,Z7692,(R u29 Z1501 29)⟩,⟨Z2275,Z5697,Z2275,Z2275⟩,⟨(R Z2995 u124 124),(R Z6484 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4356,(R Z7222 u74 74),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1733,Z5177,Z7822,Z1733⟩,⟨(R u109 Z2412 109),(R (R Z5847 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3293,Z6678,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R Z6819 u88 88),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),Z4679,Z7395,(R Z1147 u88 88)⟩,⟨(R u104 Z1963 104),Z5442,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2628,Z6094,Z2628,Z2628⟩⟩,⟨⟨Z406,Z3861,Z6948,Z406⟩,⟨Z1408,Z4974,Z7617,Z1408⟩,⟨Z2197,Z5580,Z2197,Z2197⟩,⟨Z2841,(R Z6354 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z585,Z4175,(R Z7107 u88 88),Z585⟩,⟨(R u93 Z1533 93),Z5100,Z7717,(R u93 Z1533 93)⟩,⟨(R u45 Z2308 45),Z5723,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3051,Z6532,Z3051,Z3051⟩⟩,⟨⟨(R u84 Z920 84),Z4447,(R Z7250 u74 74),(R u84 Z920 84)⟩,⟨(R Z1786 u39 39),Z5213,Z7845,(R Z1786 u39 39)⟩,⟨(R u104 Z2478 104),(R (R Z5869 u60 60) u124 124),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3320,Z6720,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3710,Z6839,(R u84 Z183 84)⟩,⟨Z1203,(R (R Z4710 u60 60) u124 124),Z7515,Z1203⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z5478 u60 60) u124 124),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u113 Z2720 113),Z6144,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z519,Z3886,(R Z6980 u88 88),Z519⟩,⟨Z1442,Z5008,(R Z7646 u88 88),Z1442⟩,⟨Z2224,Z5621,Z2224,Z2224⟩,⟨(R u104 Z2872 104),Z6400,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4215,Z7130,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z5125,Z7749,(R u93 Z1581 93)⟩,⟨(R u109 Z2328 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3197,Z6568,Z3197,Z3197⟩⟩,⟨⟨(R u84 Z967 84),Z4515,(R Z7276 u74 74),(R u84 Z967 84)⟩,⟨Z1826,Z5243,Z1826,Z1826⟩,⟨(R u113 Z2516 113),(R Z5984 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3427,Z6743,Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38230 ok38230)
