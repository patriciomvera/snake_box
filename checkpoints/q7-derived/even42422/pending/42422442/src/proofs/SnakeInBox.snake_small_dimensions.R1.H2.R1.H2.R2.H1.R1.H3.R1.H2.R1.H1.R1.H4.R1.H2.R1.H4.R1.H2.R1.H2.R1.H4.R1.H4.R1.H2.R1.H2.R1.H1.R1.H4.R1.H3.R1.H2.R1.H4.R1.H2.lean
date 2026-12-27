import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
private def s35763 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 57349) (lf 57349)) (node (lf 119307280490633) (lf 918841539252813888) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288703129) (lf 10402988040) (lf 106115288703129) (lf 106115288703129)) (node (lf 1777879) (lf 1130537660848177232) (lf 1777879) (lf 1777879))) (node (node (lf 13745036271623) (lf 3178821) (lf 13745036271623) (lf 13745036271623)) (node (lf 8412526040113757855906) (lf 8264925050528321617936) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325167) (lf 1130494775464869902) (lf 17114325167) (lf 17114325167)) (node (lf 843843) (lf 135249326424076) (lf 843843) (lf 843843))) (node (node (lf 7527046286980976582794) (lf 3309941) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90673421238059478307651620) (lf 7822284264148849655836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921925) (lf 1130537656955863062) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234301610) (lf 13288128560) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190675) (lf 963856087936163868) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864371) (lf 7527082324569524437036) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158341) (lf 138001057775664) (lf 64327135158341) (lf 64327135158341)) (lf 17114783959))) (node (node (node (lf 1597575) (lf 3473695) (lf 1597575) (lf 1597575)) (node (lf 1269907) (lf 963886874261880899) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 137997836943368) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 1130534364192292972) (lf 1810587) (lf 1810587))) (node (node (lf 9731907717) (lf 3359055) (lf 9731907717) (lf 9731907717)) (node (lf 8486285992611741450374) (lf 9371909838938003128336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 614467) (lf 1062934733740933134) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 135249460641806) (lf 1990819) (lf 1990819))) (node (node (lf 711647915559436422) (lf 3359103) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1062952877763625100) (lf 6641611579735509680158) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323533) (lf 13959913552) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438291503) (lf 135253084520516) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822122132367603810436) (lf 1008893184392585246) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447589) (lf 8264952088618760306734) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771093) (lf 138005219033136) (lf 134704738771093) (lf 134704738771093)) (lf 135256306548920))) (node (node (node (lf 4630814725) (lf 3457325) (lf 4630814725) (lf 4630814725)) (node (lf 10551960965571011592206) (lf 8264825971336519286800) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575925) (lf 10403020812) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 108860778528776) (lf 14832738461) (lf 14832738461))) (node (node (lf 7453250302387237781643) (lf 3277145) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 57728185999397) (lf 8264916047727113371672) (lf 57728185999397) (lf 57728185999397)) (node (lf 15369674949) (lf 1130511268542185492) (lf 15369674949) (lf 15369674949)) (node (lf 16443547813) (lf 129752305074196) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035244958226898321416) (lf 864770297789153296) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 131404458746023) (lf 6420241649148895789096) (lf 131404458746023) (lf 131404458746023)) (node (lf 5033746447) (lf 90170355744804) (lf 5033746447) (lf 5033746447)) (node (lf 7986913395) (lf 828752495148138532) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268893319) (lf 963877533915988008) (lf 10268893319) (lf 10268893319)) (node (lf 12819308711) (lf 8265006135112823734324) (lf 12819308711) (lf 12819308711)) (node (lf 65426915254295) (lf 936856485035114564) (lf 65426915254295) (lf 65426915254295)) (lf 9408965512754617893054))) (node (node (node (lf 4764803079) (lf 3506485) (lf 4764803079) (lf 4764803079)) (node (lf 1351717) (lf 6420223621556246741008) (lf 1351717) (lf 1351717)) (node (lf 864795044384964764) (lf 85221547245580) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114587351) (lf 7969822176946659196936) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049483) (lf 3342691) (lf 95118293049483) (lf 95118293049483)) (node (lf 1400875) (lf 8265105198911463276568) (lf 1400875) (lf 1400875)) (node (lf 14564253833) (lf 1130494776001740822) (lf 14564253833) (lf 14564253833)) (node (lf 16577781959) (lf 8707836062781040951318) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 918841536568459288) (lf 1543675923) (lf 1543675923)) (node (lf 35737416572945) (lf 7896071247040891846696) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027432081) (lf 891803996086911014) (lf 14027432081) (lf 14027432081)) (node (lf 16443662517) (lf 972878680487821360) (lf 16443662517) (lf 16443662517))) (node (node (lf 48932092846103) (lf 864786790463569966) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953542185) (lf 8265096220299510841420) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061571270) (lf 972886381565771846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3514795)))) (node (node (node (node (lf 286727) (lf 3408153) (lf 286727) (lf 286727)) (node (lf 972861642219094152) (lf 963877535526600768) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526441) (lf 1130494775062216712) (lf 12953526441) (lf 12953526441)) (node (lf 1777877) (lf 1130533263338471512) (lf 1777877) (lf 1777877))) (node (node (lf 9740061023700435124228) (lf 3342661) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1368103) (lf 9371756716550672252944) (lf 1368103) (lf 1368103)) (node (lf 4362592305) (lf 1130504671069667342) (lf 4362592305) (lf 4362592305)) (node (lf 1925349) (lf 7969876222341210996748) (lf 1925349) (lf 1925349))) (node (node (lf 25840603766799) (lf 3309943) (lf 25840603766799) (lf 25840603766799)) (node (lf 90673421238059478307602444) (lf 8265060165114212745244) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 16845684774) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 15838576688) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136283283) (lf 1144021518205829148) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638464533) (lf 7896071249239915102252) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 138001997414448) (lf 48933972254741) (lf 48933972254741)) (lf 2023639))) (node (node (node (lf 1597587) (lf 3195173) (lf 1597587) (lf 1597587)) (node (lf 1279055281468424212) (lf 1144030866671910996) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 2056381) (lf 1130534357481406472) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 1130538762373087342) (lf 1826971) (lf 1826971))) (node (node (lf 92919001391241) (lf 3244369) (lf 92919001391241) (lf 92919001391241)) (node (lf 22542605918217) (lf 9371648634557661675544) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 1107970730014720014) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 891790796242944014) (lf 7852597349) (lf 7852597349))) (node (node (lf 783713206178758790) (lf 3473791) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060967) (lf 8264952079822667284510) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629901) (lf 16846094424) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943791) (lf 134154915053656) (lf 16040943791) (lf 16040943791))) (node (node (lf 7822230220957885309060) (lf 774711505823563816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702591025301) (lf 7896071250339426730030) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 1130512370469748792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2089211))) (node (node (node (lf 13221568645) (lf 3408175) (lf 13221568645) (lf 13221568645)) (node (lf 105014031999119) (lf 7084252365015470014480) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094074925) (lf 85221546786828) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 130851011411976) (lf 794719) (lf 794719))) (node (node (lf 24740152582149) (lf 3473755) (lf 24740152582149) (lf 24740152582149)) (node (lf 57727649128457) (lf 7527055291976643887128) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172895966150788) (lf 1130517865612050452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 6789140490831622602772) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035389090457605734408) (lf 954870333050617872) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1071952929991475342) (lf 9371720700947792756776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322848423588385046542) (lf 1130512369127571492) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443662515) (lf 1071946878650023972) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532435) (lf 1144006675268616232) (lf 118208171532435) (lf 118208171532435)) (node (lf 12013854871) (lf 8265105214304626065460) (lf 12013854871) (lf 12013854871)) (node (lf 65426780905495) (lf 107762542248004) (lf 65426780905495) (lf 65426780905495)) (lf 794689))) (node (node (node (lf 4765048839) (lf 3359035) (lf 4765048839) (lf 4765048839)) (node (lf 88255274414894044026257412) (lf 8264898028930557345808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 1071941932861472780) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 639588116121894924) (lf 1843297) (lf 1843297))) (node (node (lf 95117487743109) (lf 3260777) (lf 95117487743109) (lf 95117487743109)) (node (lf 15772000427) (lf 7084306414808068325404) (lf 15772000427) (lf 15772000427)) (node (lf 14564335753) (lf 882790749182656534) (lf 14564335753) (lf 14564335753)) (node (lf 197919140266084) (lf 108862657576996) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 14161191059) (lf 1008913529116033048) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681310224) (lf 8265060171711282511912) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728595) (lf 972868789379727398) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 108858631045168) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48932092846089) (lf 1008913530592428078) (lf 48932092846089) (lf 48932092846089)) (node (lf 1405154423310975000) (lf 8265105231896812109908) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9076798002144061472918) (lf 1062958374113345606) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227913)))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 1106053) (lf 1106053)) (node (lf 972878684850651272) (lf 1144019866924613667) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 499755) (lf 1130504670667014152) (lf 499755) (lf 499755)) (node (lf 15101272217) (lf 129752774836328) (lf 15101272217) (lf 15101272217))) (node (node (lf 84122371432583) (lf 3293511) (lf 84122371432583) (lf 84122371432583)) (node (lf 10847144904496058220550) (lf 8265006115321614434320) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115624304824) (lf 1130512367651176462) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 90169483231246) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365067) (lf 3219847) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304812884133) (lf 6420223629252828135454) (lf 130304812884133) (lf 130304812884133)) (node (lf 12248998395249496195084) (lf 12349300792) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130307900154029) (lf 107764488110136) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190661) (lf 878296495940796446) (lf 99516071190661) (lf 99516071190661)) (node (lf 93089501971846011145191444) (lf 8265060173910305767468) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544182333624451366932) (lf 138003205521456) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 17114783975))) (node (node (node (lf 1409359877) (lf 3162407) (lf 1409359877) (lf 1409359877)) (node (lf 846763051944411276) (lf 1144031966183538774) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056383) (lf 1130538755527983112) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 6789041405042750504968) (lf 2056395) (lf 2056395))) (node (node (lf 6198790635083801870468) (lf 3473749) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 6420223625954293252120) (lf 57727649128487) (lf 57727649128487)) (node (lf 11953940565911115702338) (lf 10403086356) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7315693637) (lf 82473304375316) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898509) (lf 878285499884830736) (lf 44531361898509) (lf 44531361898509)) (node (lf 91277957943850287122169894) (lf 7896071241543333707806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132620) (lf 16846258284) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 135255903092846) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10256777027746147745798) (lf 810740302842593320) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 6936804533563976614036) (lf 7896125293534955274286) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 138001058168888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 208914994790460))) (node (node (node (lf 11074183301) (lf 3178801) (lf 11074183301) (lf 11074183301)) (node (lf 999903581552459918) (lf 6198817656675055681552) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 499757) (lf 882790748511567884) (lf 499757) (lf 499757)) (node (lf 8523604055) (lf 7969732104954111623176) (lf 8523604055) (lf 8523604055))) (node (node (lf 42334217707533) (lf 3375457) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716168335525) (lf 7527136356769936703512) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503909063) (lf 137998642249748) (lf 15503909063) (lf 15503909063)) (node (lf 7449927751) (lf 118757322850326) (lf 7449927751) (lf 7449927751))) (node (node (lf 114908697043081) (lf 1143993478645571600) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737416622125) (lf 8264925063722461151272) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223437) (lf 1071946881670430756) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 1071946878650482724) (lf 2007157) (lf 2007157))) (node (node (lf 14429708439) (lf 864785690951942188) (lf 14429708439) (lf 14429708439)) (node (lf 16577257623) (lf 8265060184905422045248) (lf 16577257623) (lf 16577257623)) (node (lf 103367511432038389123694614) (lf 1071964473856475204) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3195139))) (node (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 99517145063557) (lf 7084324422609508073488) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581247) (lf 1107970729880502284) (lf 1581247) (lf 1581247)) (node (lf 1013431976714764496) (lf 9395634188) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112711552868493) (lf 3195245) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 6641602571436743295004) (lf 1417261) (lf 1417261)) (node (lf 118761216065672) (lf 936833944711200790) (lf 118761216065672) (lf 118761216065672)) (node (lf 197919140266024) (lf 134151425392676) (lf 197919140266024) (lf 197919140266024))) (node (node (lf 1220629) (lf 756694358065217564) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 9371900844932887904296) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 1062940781927301158) (lf 14430150867) (lf 14430150867)) (node (lf 1684415537856004182) (lf 130849266532400) (lf 1684415537856004182) (lf 1684415537856004182))) (node (node (lf 10330573028832560988168) (lf 918841538447507508) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1515701) (lf 137998641618964) (lf 1515701) (lf 1515701)) (node (lf 48934106603545) (lf 1098987171132375110) (lf 48934106603545) (lf 48934106603545)) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1597573) (lf 1597573)) (node (lf 221203) (lf 1008918473160097859) (lf 221203) (lf 221203)) (node (lf 417835) (lf 1130512367248523272) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 138005084799080) (lf 1827037) (lf 1827037))) (node (node (lf 10268778631) (lf 3440973) (lf 10268778631) (lf 10268778631)) (node (lf 11342766215) (lf 7896161305839299887120) (lf 11342766215) (lf 11342766215)) (node (lf 12953551032) (lf 972862741193359374) (lf 12953551032) (lf 12953551032)) (node (lf 1990891) (lf 114358739402766) (lf 1990891) (lf 1990891))) (node (node (lf 96217938927759) (lf 3441021) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062952877763674276) (lf 7084324430306089467934) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 112713566560397) (lf 16845930564) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 135252279214136) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108525670533) (lf 878307491057238046) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025198314593222676) (lf 8265105209906579554348) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319301) (lf 138004547862576) (lf 134704470319301) (lf 134704470319301)) (lf 16577667257))) (node (node (node (lf 2483134469) (lf 3457321) (lf 2483134469) (lf 2483134469)) (node (lf 8117414155484147122316) (lf 1144037463741677664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 1130484879725854732) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 90169080578056) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476770955) (lf 3408215) (lf 11476770955) (lf 11476770955)) (node (lf 31339370061861) (lf 8264898033328603856920) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115943859833552900) (lf 137998641790996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 107762072190996) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175837705) (lf 878294295977984016) (lf 26939175837705) (lf 26939175837705)) (node (lf 96218744414351) (lf 8265096195010743402526) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449747527) (lf 16509747227) (lf 7449747527) (lf 7449747527)) (node (lf 15973843152) (lf 7305658340891777351716) (lf 15973843152) (lf 15973843152))) (node (node (lf 118207768879251) (lf 918841537642201128) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 9371954891426951331886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254355) (lf 1130537659237564472) (lf 65426915254355) (lf 65426915254355)) (lf 1148555360443678942))) (node (node (node (lf 1105927) (lf 3326257) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 7895918111459421437968) (lf 1351843) (lf 1351843)) (node (lf 12953559197) (lf 936833944040112140) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 972852292208689160) (lf 8523603999) (lf 8523603999))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166412513444) (lf 9371810764144247308312) (lf 101166412513444) (lf 101166412513444)) (node (lf 14564253893) (lf 1130537656821645332) (lf 14564253893) (lf 14564253893)) (node (lf 6912794663) (lf 828744798566744086) (lf 6912794663) (lf 6912794663))) (node (node (lf 114358941237388) (lf 756694357796782104) (lf 114358941237388) (lf 114358941237388)) (node (lf 35737416622097) (lf 8264952085320225423400) (lf 35737416622097) (lf 35737416622097)) (node (lf 1513262256791060496) (lf 137999849750566) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 7852564533) (lf 828753597881057318) (lf 7852564533) (lf 7852564533))) (node (node (lf 13745439023113) (lf 1008900880973979692) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107986675349635222) (lf 9371900858127027437632) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 118211661586583) (lf 1107993270875504708) (lf 118211661586583) (lf 118211661586583)) (lf 3326211))) (node (node (node (lf 11208417415) (lf 3473729) (lf 11208417415) (lf 11208417415)) (node (lf 125906229502117) (lf 6641611572038928285712) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564847) (lf 10403037198) (lf 1564847) (lf 1564847)) (node (lf 123709958062288) (lf 114358605185036) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 112711552966797) (lf 3285391) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926672416805) (lf 8264925057125391384604) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 1130533258909286422) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 11140923430) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801155093) (lf 878297595318222876) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308920467) (lf 7084333445201925619756) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 1098969578946330662) (lf 14430134419) (lf 14430134419)) (node (lf 17114783987) (lf 972878681561825336) (lf 17114783987) (lf 17114783987))) (node (node (lf 119307280507029) (lf 1008913530995081268) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416524441) (lf 1130480481410842632) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 114359612014672) (lf 14564384981) (lf 14564384981)) (lf 3457297))))) (node (node (node (node (node (lf 286725) (lf 3162391) (lf 286725) (lf 286725)) (node (lf 119309428007061) (lf 954868679756505152) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526453) (lf 16845438984) (lf 12953526453) (lf 12953526453)) (node (lf 14564384921) (lf 1130538760359821392) (lf 14564384921) (lf 14564384921))) (node (node (lf 22541129293831) (lf 3195205) (lf 22541129293831) (lf 22541129293831)) (node (lf 8412490009117514285188) (lf 7084360451406527102992) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 78068547018766) (lf 17114325151) (lf 17114325151)) (node (lf 942147) (lf 738667307924226060) (lf 942147) (lf 942147))) (node (node (lf 7527046286980775231620) (lf 3228023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421184014633310388236) (lf 7896071240443822080028) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928551710789) (lf 1130538756467507222) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 13959299120) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 1008892084880957468) (lf 117108257235091) (lf 117108257235091)) (node (lf 29140480991253) (lf 8264952087519248678956) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 107762541953072) (lf 46734814781461) (lf 46734814781461)) (lf 2089207))) (node (node (node (lf 1204363) (lf 3490079) (lf 1204363) (lf 1204363)) (node (lf 1269899) (lf 1008922871206674499) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 1062934733338279944) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 1130537662727225452) (lf 1827027) (lf 1827027))) (node (node (lf 92919001325701) (lf 3408207) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384489) (lf 9371954874934276915216) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 1130533258372415502) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 738668407435853838) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 783705509597364358) (lf 3383707) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1433647) (lf 7084333437505344225310) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 16846028880) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927727) (lf 135253218738246) (lf 7449927727) (lf 7449927727))) (node (node (lf 7822230220957885309074) (lf 1008913529518686238) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859493557) (lf 9371756733043346669614) (lf 134702859493557) (lf 134702859493557)) (node (lf 134705007206597) (lf 882806692436803640) (lf 134705007206597) (lf 134705007206597)) (lf 135256306548920))) (node (node (node (lf 9463472261) (lf 3506477) (lf 9463472261) (lf 9463472261)) (node (lf 10551960982613777399830) (lf 9371630615761105649680) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 738675560435449868) (lf 4362575917) (lf 4362575917)) (node (lf 1008927826794610844) (lf 114358336749576) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 57727112224777) (lf 9371720692151699734552) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295801989) (lf 891797948303196180) (lf 14295801989) (lf 14295801989)) (node (lf 15369543845) (lf 130851816718356) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389073414974177288) (lf 878307490117713936) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 131403384938639) (lf 7084324435803647606824) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449862215) (lf 828752501791981604) (lf 7449862215) (lf 7449862215)) (node (lf 13651122103080490516530) (lf 882795691481890852) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 118207768879239) (lf 1008898686447255592) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416508055) (lf 9371810779537410097204) (lf 12416508055) (lf 12416508055)) (node (lf 65426781003847) (lf 1130517868833275972) (lf 65426781003847) (lf 65426781003847)) (lf 1040481))) (node (node (node (lf 2617368583) (lf 3522869) (lf 2617368583) (lf 2617368583)) (node (lf 29140078370853) (lf 7084306408210998558736) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 137998105378828) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 7969930263337716285448) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093899) (lf 3178857) (lf 112710479093899) (lf 112710479093899)) (node (lf 3154485291) (lf 9371954879332323426328) (lf 3154485291) (lf 3154485291)) (node (lf 14564335813) (lf 85222217875478) (lf 14564335813) (lf 14564335813)) (node (lf 16577781927) (lf 91270471270436) (lf 16577781927) (lf 16577781927))) (node (node (lf 82814444134824463330082835) (lf 954846689523949592) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11215908654132681343016) (lf 8265006128515753967656) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1843409) (lf 1130512369261789222) (lf 1843409) (lf 1843409)) (node (lf 16443547861) (lf 101162049536048) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759285257) (lf 878307492130979886) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 9371900864724097204300) (lf 35737953542169) (lf 35737953542169)) (node (lf 8191327264458147414166) (lf 1130522267014070342) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3547567)))) (node (node (node (node (lf 548871) (lf 3424537) (lf 548871) (lf 548871)) (node (lf 972878684850667668) (lf 1008911880586788928) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953526425) (lf 85221278351368) (lf 12953526425) (lf 12953526425)) (node (lf 14564368537) (lf 1071975468972752984) (lf 14564368537) (lf 14564368537))) (node (node (lf 9740061028098481635332) (lf 3162439) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10846892702916925472774) (lf 7527136352371890192400) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4362543153) (lf 882790748645785614) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 81373390077966) (lf 1990885) (lf 1990885))) (node (node (lf 2080514063) (lf 3342711) (lf 2080514063) (lf 2080514063)) (node (lf 95119232770189) (lf 8265096193911231774748) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 393243) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 15972810800) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 86321931657349) (lf 878294296917508126) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864357) (lf 8265006130714777223212) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 114359611818032) (lf 64327403610133) (lf 64327403610133)) (lf 140204310421719))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1279055281468424204) (lf 1008923970718318659) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1564851) (lf 1098963530357309448) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 76974940848136) (lf 1728715) (lf 1728715))) (node (node (lf 10268844169) (lf 3375445) (lf 10268844169) (lf 10268844169)) (node (lf 57727112241189) (lf 6641539518842936737816) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728707) (lf 1130538755930636302) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 972855590743572494) (lf 7047258181) (lf 7047258181))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 61026184060943) (lf 9371756724247253647390) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132676) (lf 1269864) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 135254426697816) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 878296496611885096) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 8265006131814288850990) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117540287063797563540) (lf 936849887965347896) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2056435))) (node (node (node (lf 10000375941) (lf 3457327) (lf 10000375941) (lf 10000375941)) (node (lf 855771350710796430) (lf 7895909104260166680592) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074909) (lf 137998104920076) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 134149546344456) (lf 8523620447) (lf 8523620447))) (node (node (lf 42332338626565) (lf 3490139) (lf 42332338626565) (lf 42332338626565)) (node (lf 57728185999369) (lf 8264925054926368129048) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 972862741596012564) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 7969930269934786052116) (lf 7986815079) (lf 7986815079))) (node (node (lf 79724190736521) (lf 963877532305375248) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664260750) (lf 7084333443002902364200) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322920488879407054862) (lf 972867689868099620) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16577880275) (lf 828752498369429540) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642899) (lf 1144021519011135528) (lf 14429642899) (lf 14429642899)) (node (lf 16577355943) (lf 9371954894725486215220) (lf 16577355943) (lf 16577355943)) (node (lf 103367511432038939215151174) (lf 138001863475268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 211114689036352))) (node (node (node (lf 9597689991) (lf 3391803) (lf 9597689991) (lf 9597689991)) (node (lf 99517413531813) (lf 9371702673355143708688) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 1130534357749841932) (lf 4228243487) (lf 4228243487)) (node (lf 6510338137) (lf 82472767504396) (lf 6510338137) (lf 6510338137))) (node (node (lf 112709673787525) (lf 3309929) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745452171) (lf 7822176177757792567324) (lf 11745452171) (lf 11745452171)) (node (lf 118761216065732) (lf 1130511268676403222) (lf 118761216065732) (lf 118761216065732)) (node (lf 1621353597059760168) (lf 114360215797796) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 12013723795) (lf 1143997876692082712) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 9371864816135868874792) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1130522264866586662) (lf 5839167571) (lf 5839167571)) (node (lf 1103514964915290292) (lf 972891874627551280) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330428896601853558792) (lf 1144009971319988270) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526453) (lf 9371954912317672259668) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 1130533262130511942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449)))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 1138821) (lf 1138821)) (node (lf 1269787) (lf 1144019866924638272) (lf 1269787) (lf 1269787)) (node (lf 499739) (lf 882790748243132424) (lf 499739) (lf 499739)) (node (lf 1777817) (lf 138004547862632) (lf 1777817) (lf 1777817))) (node (node (lf 92918464454791) (lf 3342663) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745435815) (lf 9371810759746200797200) (lf 11745435815) (lf 11745435815)) (node (lf 106115624304824) (lf 936833944174329870) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 9529851918) (lf 1990887) (lf 1990887))) (node (node (lf 96216999387275) (lf 3375485) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739076749) (lf 8264898036627138740254) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124497688531386380) (lf 16845832248) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676941) (lf 118759604551736) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108257235077) (lf 878297595452440606) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025198314593337380) (lf 9371864818334892130348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063486623764) (lf 10402725936) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17114783959))) (node (node (node (lf 2483101701) (lf 3211559) (lf 2483101701) (lf 2483101701)) (node (lf 990878240020267148) (lf 1144037459110920227) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466539) (lf 698136016963354636) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 81372987424776) (lf 1663131) (lf 1663131))) (node (node (lf 1006739467) (lf 3490133) (lf 1006739467) (lf 1006739467)) (node (lf 31338833174537) (lf 7084306412609045069848) (lf 31338833174537) (lf 31338833174537)) (node (lf 11953868503918561476612) (lf 738675560972320788) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315693605) (lf 90169885884436) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175854089) (lf 878287698908119056) (lf 26939175854089) (lf 26939175854089)) (node (lf 91277957943850287122169870) (lf 8265006123018195828766) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 15973179502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960209) (lf 135256305746036) (lf 16040960209) (lf 16040960209))) (node (node (lf 10256777031044682629126) (lf 864783498371137576) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857885867424759972) (lf 8265060175009817395246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 1130533261190987832) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2089087))) (node (node (node (lf 13221666949) (lf 3211569) (lf 13221666949) (lf 13221666949)) (node (lf 8191210140077751713934) (lf 6346391609265000529936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 499741) (lf 1130511268005314572) (lf 499741) (lf 499741)) (node (lf 6376054815) (lf 747672308155727880) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143932933) (lf 3408225) (lf 42333143932933) (lf 42333143932933)) (node (lf 92919941079177) (lf 7822284261949826400280) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430036103) (lf 1130533258775068692) (lf 14430036103) (lf 14430036103)) (node (lf 7449927719) (lf 130851950936086) (lf 7449927719) (lf 7449927719))) (node (node (lf 79724123619464) (lf 1144021517400522768) (lf 79724123619464) (lf 79724123619464)) (node (lf 26941189365777) (lf 9371729708147047514152) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436448785) (lf 1098968479434702884) (lf 5436448785) (lf 5436448785)) (node (lf 7852679253) (lf 828753594659766310) (lf 7852679253) (lf 7852679253))) (node (node (lf 14429642887) (lf 878307491996762156) (lf 14429642887) (lf 14429642887)) (node (lf 855785096216887446) (lf 9371864829330008408128) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804250415303) (lf 1130534361507938372) (lf 135804250415303) (lf 135804250415303)) (lf 3219847))) (node (node (node (lf 10134610055) (lf 3375425) (lf 10134610055) (lf 10134610055)) (node (lf 125906229469349) (lf 7527046280379342618640) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 698139315632504846) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714764496) (lf 101164465455116) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95118293049477) (lf 3244397) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 7527046286976412385308) (lf 26941055131685) (lf 26941055131685)) (node (lf 118761216049288) (lf 1130522263792844822) (lf 118761216049288) (lf 118761216049288)) (node (lf 197919140249640) (lf 135250937036836) (lf 197919140249640) (lf 197919140249640))) (node (node (lf 15944596496403) (lf 878294296783290396) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308936883) (lf 8265105207707556298792) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 1130533259983028262) (lf 16309199059) (lf 16309199059)) (node (lf 1684411689229664342) (lf 134148204068912) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 10330573028832560971784) (lf 963869282075697204) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526441) (lf 2056219) (lf 12953526441) (lf 12953526441)) (node (lf 53332287348761) (lf 1130537660177088582) (lf 53332287348761) (lf 53332287348761)) (lf 3293453)))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 1138823) (lf 1138823)) (node (lf 221195) (lf 1008918479804039244) (lf 221195) (lf 221195)) (node (lf 417819) (lf 1130517864806744072) (lf 417819) (lf 417819)) (node (lf 1810643) (lf 135250333057128) (lf 1810643) (lf 1810643))) (node (node (lf 11342520455) (lf 3457357) (lf 11342520455) (lf 11342520455)) (node (lf 15503532199) (lf 8265096187314162008080) (lf 15503532199) (lf 15503532199)) (node (lf 1597507) (lf 1130522263255973902) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 118756785979406) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911371) (lf 3473789) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062944631225090188) (lf 7527046288075924013086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510062301381) (lf 13288128539) (lf 121510062301381) (lf 121510062301381)) (node (lf 1067481769849749676) (lf 114362363281476) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136348821) (lf 918821190502998046) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740197) (lf 9371954890327439704108) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 130852286480432) (lf 117112149942421) (lf 117112149942421)) (lf 16443449529))) (node (node (node (lf 4630618117) (lf 3375405) (lf 4630618117) (lf 4630618117)) (node (lf 1302559) (lf 6198790635077291409424) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 698140415009931276) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 91268592222216) (lf 15101304989) (lf 15101304989))) (node (node (lf 13624254603) (lf 3424599) (lf 13624254603) (lf 13624254603)) (node (lf 26940786647049) (lf 9371702677753190219800) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295867589) (lf 828747553519894548) (lf 14295867589) (lf 14295867589)) (node (lf 15906676933) (lf 114359142055956) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361882121) (lf 774708755769425936) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384971431) (lf 8265105202209998159902) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436399631) (lf 16510050422) (lf 5436399631) (lf 5436399631)) (node (lf 15973843152) (lf 7969741127546529169444) (lf 15973843152) (lf 15973843152))) (node (node (lf 87421443301511) (lf 954855490918711336) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424645268) (lf 7527136372163099492404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587159) (lf 1130538758749208632) (lf 48934106587159) (lf 48934106587159)) (lf 1148555360443678910))) (node (node (node (lf 1006706695) (lf 3375413) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 8264852992934283558928) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 1130517865075179532) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 74773770403848) (lf 15101321431) (lf 15101321431))) (node (node (lf 86321394720907) (lf 3539297) (lf 86321394720907) (lf 86321394720907)) (node (lf 92919873962120) (lf 8265060162915189489688) (lf 92919873962120) (lf 92919873962120)) (node (lf 13356277897) (lf 16845553686) (lf 13356277897) (lf 13356277897)) (node (lf 16577847527) (lf 936831191234248726) (lf 16577847527) (lf 16577847527))) (node (node (lf 114358941237384) (lf 878294296514854936) (lf 114358941237384) (lf 114358941237384)) (node (lf 35737416605737) (lf 9371756729744811786280) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712333) (lf 1130504672680280102) (lf 1712333) (lf 1712333)) (node (lf 7852433461) (lf 972868785957175334) (lf 7852433461) (lf 7852433461))) (node (node (lf 48929945346069) (lf 1008913530458210348) (lf 48929945346069) (lf 48929945346069)) (node (lf 1107989974287171734) (lf 8265105220901695832128) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 135804653068487) (lf 1130538759554515012) (lf 135804653068487) (lf 135804653068487)) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3506497) (lf 13355901063) (lf 13355901063)) (node (lf 125905692565637) (lf 7084333429808762830864) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564831) (lf 16845488142) (lf 1564831) (lf 1564831)) (node (lf 123709823844560) (lf 118756651761676) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926672416781) (lf 7084360458003596869660) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980235) (lf 1071941933532561430) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 135251071254566) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 864776894858919964) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 7527055302971760164908) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 1130537658029604902) (lf 16309182611) (lf 16309182611)) (node (lf 16577880279) (lf 7969885260326791331908) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462601) (lf 1144013269854871604) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515689) (lf 698139315229851656) (lf 1515689) (lf 1515689)) (node (lf 14564384981) (lf 138002668781648) (lf 14564384981) (lf 14564384981)) (lf 3490065))))) (node (node (node (node (node (lf 90119) (lf 3326231) (lf 90119) (lf 90119)) (node (lf 119309428007049) (lf 954870336271843392) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416622761) (lf 738675560167014408) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 118757658525784) (lf 14564384921) (lf 14564384921))) (node (node (lf 22541666230281) (lf 3227973) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526037914533249156) (lf 7896017190651223769104) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 85221681004558) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 7969732107153134878732) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046286980976582788) (lf 3252619) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 90673421238059478307651596) (lf 8265006121918684200988) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 11007123492) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 14496235568) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516339626131) (lf 1008913529384468508) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987412517) (lf 7527136367765052981292) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 138001863180336) (lf 64327135158293) (lf 64327135158293)) (lf 16577781975))) (node (node (node (lf 1597579) (lf 3522847) (lf 1597579) (lf 1597579)) (node (lf 1286173) (lf 1008922877850550356) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 1130533257969762312) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 1130537662861443182) (lf 1827019) (lf 1827019))) (node (node (lf 10268778629) (lf 3457359) (lf 10268778629) (lf 10268778629)) (node (lf 26940786663461) (lf 7084252369413516525592) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 1071941932995690510) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 747675606690611214) (lf 1876069) (lf 1876069))) (node (node (lf 783713206245908618) (lf 3408255) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 26941189349415) (lf 8264925058224903012382) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 14496235547) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 129756331606096) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230218758660702340) (lf 1144001175226966046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 7527136368864564609070) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 1130511270958104632) (lf 121510330671253) (lf 121510330671253)) (lf 16510550200))) (node (node (node (lf 10000343173) (lf 3522861) (lf 10000343173) (lf 10000343173)) (node (lf 10551960982613777399822) (lf 6198808649475800924176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 747682759690207244) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 118756383326216) (lf 1826911) (lf 1826911))) (node (node (lf 42332338626571) (lf 3391835) (lf 42332338626571) (lf 42332338626571)) (node (lf 31339370061833) (lf 6641611576436974796824) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377247941) (lf 1130512368053829652) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820014244) (lf 134150351650836) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10035389090457605750796) (lf 918841536031588368) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 855780147877691534) (lf 7527046293573482151976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449665551) (lf 882795697320525860) (lf 7449665551) (lf 7449665551)) (node (lf 16577896691) (lf 891802890870849572) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429659287) (lf 1008913530189774888) (lf 14429659287) (lf 14429659287)) (node (lf 16577405095) (lf 8265060178308352278580) (lf 16577405095) (lf 16577405095)) (node (lf 65426781003799) (lf 972885282054144068) (lf 65426781003799) (lf 65426781003799)) (lf 1040449))) (node (node (node (lf 2617434119) (lf 3178809) (lf 2617434119) (lf 2617434119)) (node (lf 88255274378863047984037892) (lf 7527028265980833103888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 1062934733606715404) (lf 4362592303) (lf 4362592303)) (node (lf 17114587295) (lf 972852293282758664) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552835723) (lf 3211625) (lf 112711552835723) (lf 112711552835723)) (node (lf 11745468587) (lf 7084261378811794538524) (lf 11745468587) (lf 11745468587)) (node (lf 14027366537) (lf 137998776008726) (lf 14027366537) (lf 14027366537)) (node (lf 15503777959) (lf 11006246948) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 963853888912908312) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 9371810772940340330536) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712273) (lf 936839992360697894) (lf 1712273) (lf 1712273)) (node (lf 16443547829) (lf 1062950674377408560) (lf 16443547829) (lf 16443547829))) (node (node (lf 48929945329673) (lf 918841538044854318) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339638497305) (lf 8265105227498765598796) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798002144061571222) (lf 108862053875782) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178761)))) (node (node (node (node (lf 548883) (lf 3522841) (lf 548883) (lf 548883)) (node (lf 7969822186296669536392) (lf 1008911876090257472) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416524441) (lf 137997836484616) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 1130534362850115672) (lf 14564368537) (lf 14564368537))) (node (node (lf 9740061028098951421958) (lf 3211591) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 10847144907794660253730) (lf 7822284257551779889168) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 11806208975238779568176) (lf 1130511268139532302) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 6789068429939049660430) (lf 1876163) (lf 1876163))) (node (node (lf 3154255887) (lf 3449251) (lf 3154255887) (lf 3154255887)) (node (lf 130303739125925) (lf 8265105201110486532124) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 1269808) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 16375513136) (lf 15906726093) (lf 15906726093))) (node (node (lf 99516339658901) (lf 774708756708950046) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864341) (lf 9371810775139363586092) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 138002668585008) (lf 64327135043605) (lf 64327135043605)) (lf 17114783987))) (node (node (node (lf 1089541) (lf 3309861) (lf 1089541) (lf 1089541)) (node (lf 103914386137229) (lf 1008923977362178134) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564843) (lf 1130537656016338952) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 78074452492296) (lf 2056403) (lf 2056403))) (node (node (lf 11342585993) (lf 3391829) (lf 11342585993) (lf 11342585993)) (node (lf 31339370061863) (lf 7084261376612771282968) (lf 31339370061863) (lf 31339370061863)) (node (lf 1613893) (lf 698140415546802196) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 78072305287182) (lf 7047258149) (lf 7047258149))) (node (node (lf 9346855575561) (lf 3277185) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049777679) (lf 7527136360068471586846) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 2056296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 16509747304) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830433718291) (lf 783718705078321192) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702859460773) (lf 9371810776238875213870) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002018649834406036) (lf 1130517868027969592) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056427))) (node (node (node (lf 11074117765) (lf 3506479) (lf 11074117765) (lf 11074117765)) (node (lf 999886538786652302) (lf 8264843985735028801552) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499765) (lf 828747552983023628) (lf 499765) (lf 499765)) (node (lf 6510338079) (lf 135249057988616) (lf 6510338079) (lf 6510338079))) (node (node (lf 24740957921293) (lf 3539291) (lf 24740957921293) (lf 24740957921293)) (node (lf 89462576903014139050622984) (lf 7084360455804573614104) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5839052807) (lf 1130522263658627092) (lf 5839052807) (lf 5839052807)) (node (lf 7047274567) (lf 10066722838) (lf 7047274567) (lf 7047274567))) (node (node (lf 114908697059469) (lf 1008885487811190800) (lf 114908697059469) (lf 114908697059469)) (node (lf 1071961176664227982) (lf 7527055300772736909352) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920488879004368910) (lf 90170356203556) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16577880243) (lf 891802893152731172) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 783720904101576748) (lf 10671546503) (lf 10671546503)) (node (lf 16577355927) (lf 7822338327135587500096) (lf 16577355927) (lf 16577355927)) (node (lf 103366625961301253300994070) (lf 1062957274601717828) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3162371))) (node (node (node (lf 10134560903) (lf 3473723) (lf 10134560903) (lf 10134560903)) (node (lf 95119098552453) (lf 6420241635954756255760) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341871) (lf 1098963530625744908) (lf 8523341871) (lf 8523341871)) (node (lf 6510288977) (lf 90169349013516) (lf 6510288977) (lf 6510288977))) (node (node (lf 95118293082253) (lf 3342697) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772016811) (lf 8264898035527627112476) (lf 15772016811) (lf 15772016811)) (node (lf 114362498449544) (lf 891797948437413910) (lf 114362498449544) (lf 114362498449544)) (node (lf 1621353597059760168) (lf 118758262374436) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 14161207443) (lf 1144021517937393688) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 7896161319033439420456) (lf 3557187603) (lf 3557187603)) (node (lf 7718215763) (lf 91269867831334) (lf 7718215763) (lf 7718215763)) (node (lf 2023543) (lf 114356189265968) (lf 2023543) (lf 2023543))) (node (node (lf 10330573011789929414664) (lf 864790088998453300) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416622761) (lf 9371954913417183887446) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 1071965573368102982) (lf 1777753) (lf 1777753)) (lf 3326217)))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 1204357) (lf 1204357)) (node (lf 237595) (lf 1144021520621748288) (lf 237595) (lf 237595)) (node (lf 516147) (lf 1130511267736879112) (lf 516147) (lf 516147)) (node (lf 679963) (lf 130852286480488) (lf 679963) (lf 679963))) (node (node (lf 9731907719) (lf 3375437) (lf 9731907719) (lf 9731907719)) (node (lf 96218610196615) (lf 7896125277042280857616) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953567420) (lf 1130517865209397262) (lf 12953567420) (lf 12953567420)) (node (lf 1892547) (lf 101164599672846) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365063) (lf 3391869) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304812884109) (lf 9371702681051725103134) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124496039062568972) (lf 13153894427) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676909) (lf 12348883000) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136316053) (lf 810734798842003486) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 8265096202707324796972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308434414017740820) (lf 16845176880) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16577896665))) (node (node (node (lf 4630585349) (lf 3309863) (lf 4630585349) (lf 4630585349)) (node (lf 990895282651873428) (lf 1144037461594194016) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466523) (lf 1130481581190922252) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 82472499068936) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 5033271307) (lf 3539285) (lf 5033271307) (lf 5033271307)) (node (lf 57728185999399) (lf 7822176175558769311768) (lf 57728185999399) (lf 57728185999399)) (node (lf 11953940561512599404548) (lf 747682760227078164) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564549) (lf 9932505108) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898505) (lf 711647910458277904) (lf 44531361898505) (lf 44531361898505)) (node (lf 91277957943850287122137102) (lf 9371810767442782191646) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898083468) (lf 16375832692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15973843152) (lf 747687701318516772) (lf 15973843152) (lf 15973843152))) (node (node (lf 87421443301523) (lf 878307491728326696) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759956) (lf 8265096203806836424750) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 1071957876786708536) (lf 1761367) (lf 1761367)) (lf 8523800687))) (node (node (node (lf 13221798021) (lf 3244337) (lf 13221798021) (lf 13221798021)) (node (lf 303139) (lf 6420178585559972954128) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 891797947766325260) (lf 12953559221) (lf 12953559221)) (node (lf 1040479) (lf 7969741112153366380552) (lf 1040479) (lf 1040479))) (node (node (lf 42334217805837) (lf 3440993) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716168335497) (lf 7896071238244798824472) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035945575395639430) (lf 1071941933398343700) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 135249997512726) (lf 7986798663) (lf 7986798663))) (node (node (lf 936828446616682632) (lf 702645109250031640) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737416622121) (lf 7084360464600666636328) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510223377) (lf 1107975678689460260) (lf 6510223377) (lf 6510223377)) (node (lf 7852679221) (lf 91266444820518) (lf 7852679221) (lf 7852679221))) (node (node (lf 7895918115861830975622) (lf 918828892922937388) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1107989974287270054) (lf 7896161332227578953792) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 119311441649815) (lf 1098986071620747332) (lf 119311441649815) (lf 119311441649815)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 3408193) (lf 11208351879) (lf 11208351879)) (node (lf 125905424130181) (lf 7895981161854204739600) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575583) (lf 698140415144149006) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095064) (lf 107761535320076) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112710479093893) (lf 3309933) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538393350181) (lf 8264916049926136627228) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 85222218334230) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 11140464678) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004497941) (lf 774708756574732316) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466515) (lf 9371909852132142661672) (lf 1466515) (lf 1466515)) (node (lf 14295916691) (lf 1071947981182058534) (lf 14295916691) (lf 14295916691)) (node (lf 1684415537855905878) (lf 7969930289725995352120) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 84122774184073) (lf 1008905283517022260) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 138005084799003) (lf 12953526425) (lf 12953526425)) (node (lf 53332287332377) (lf 1130538759688732742) (lf 53332287332377) (lf 53332287332377)) (lf 3375377)))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 1204359) (lf 1204359)) (node (lf 1286299) (lf 1144026463994478659) (lf 1286299) (lf 1286299)) (node (lf 352283) (lf 1130522262853320712) (lf 352283) (lf 352283)) (node (lf 1810635) (lf 138005219033192) (lf 1810635) (lf 1810635))) (node (node (lf 84122371432581) (lf 3490125) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745419399) (lf 9371900831738748370960) (lf 11745419399) (lf 11745419399)) (node (lf 565315) (lf 85221681463310) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 129751902421006) (lf 1925283) (lf 1925283))) (node (node (lf 96217938911367) (lf 3506557) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062952877763674252) (lf 8264916051025648255006) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323589) (lf 13288824902) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 118760409858116) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 918841536971112478) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 7084360467899201519662) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 138004682096688) (lf 134704738771141) (lf 134704738771141)) (lf 16510779608))) (node (node (node (lf 2483200005) (lf 3391789) (lf 2483200005) (lf 2483200005)) (node (lf 34636696838159) (lf 7084234350616960499728) (lf 34636696838159) (lf 34636696838159)) (node (lf 2056347) (lf 1130485979237498892) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 9127198728) (lf 14832804045) (lf 14832804045))) (node (node (lf 11476787339) (lf 3473751) (lf 11476787339) (lf 11476787339)) (node (lf 57727649128485) (lf 7084324427007554584600) (lf 57727649128485) (lf 57727649128485)) (node (lf 15369609413) (lf 1130504671472320532) (lf 15369609413) (lf 15369609413)) (node (lf 15906676901) (lf 118757188632596) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398541) (lf 774698305241579536) (lf 44533509398541) (lf 44533509398541)) (node (lf 131403384971407) (lf 9371909846634584522782) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449747471) (lf 16846340214) (lf 7449747471) (lf 7449747471)) (node (lf 1949904) (lf 747687705076613156) (lf 1949904) (lf 1949904))) (node (node (lf 10671562903) (lf 954870334661230632) (lf 10671562903) (lf 10671562903)) (node (lf 12416606375) (lf 7822284277342989189172) (lf 12416606375) (lf 12416606375)) (node (lf 65426915254343) (lf 891820488761327684) (lf 65426915254343) (lf 65426915254343)) (lf 1148555360443547838))) (node (node (node (lf 1543577607) (lf 3391797) (lf 1543577607) (lf 1543577607)) (node (lf 1400995) (lf 9371657637358869921808) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 972862741059141644) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 1098953083654111240) (lf 17114603743) (lf 17114603743))) (node (node (lf 95117487743115) (lf 3162467) (lf 95117487743115) (lf 95117487743115)) (node (lf 101166412513416) (lf 7896161310237346398232) (lf 101166412513416) (lf 101166412513416)) (node (lf 14564335815) (lf 738675561106538518) (lf 14564335815) (lf 14564335815)) (node (lf 16040911047) (lf 7674674279463350894614) (lf 16040911047) (lf 16040911047))) (node (node (lf 114358941221000) (lf 864774695835664408) (lf 114358941221000) (lf 114358941221000)) (node (lf 26941055115281) (lf 7527136365566029725736) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027432081) (lf 882796796832153638) (lf 14027432081) (lf 14027432081)) (node (lf 13724904574675183108148) (lf 882806686598234160) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759301641) (lf 1144008871808360492) (lf 31337759301641) (lf 31337759301641)) (node (lf 1107989973884518550) (lf 9371909865326282195008) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122609976533143) (lf 936857584546742342) (lf 122609976533143) (lf 122609976533143)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 3522881) (lf 13356032135) (lf 13356032135)) (node (lf 125906229436549) (lf 7527055287578597376016) (lf 125906229436549) (lf 125906229436549)) (node (lf 2089151) (lf 738675560569667598) (lf 2089151) (lf 2089151)) (node (lf 843877) (lf 9396092940) (lf 843877) (lf 843877))) (node (node (lf 7526974222789667537028) (lf 3391859) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 59926403915789) (lf 8264952078723155656732) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 1130534358420930582) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 12348489776) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980732527781374738436) (lf 878307490923020316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638579237) (lf 8264925065921484406828) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 1107976778201088038) (lf 1744981) (lf 1744981)) (node (lf 2023667) (lf 972885278631592004) (lf 2023667) (lf 2023667))) (node (node (lf 119307280507017) (lf 1144021519816441908) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515673) (lf 1130484879457419272) (lf 1515673) (lf 1515673)) (node (lf 119311441764505) (lf 1071971070926241872) (lf 119311441764505) (lf 119311441764505)) (lf 3522833))))) (node (node (node (node (node (lf 155655) (lf 3375385) (lf 155655) (lf 155655)) (node (lf 828746454143238280) (lf 963875879145463872) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622745) (lf 747682759421771784) (lf 12416622745) (lf 12416622745)) (node (lf 15101272277) (lf 138003205652568) (lf 15101272277) (lf 15101272277))) (node (node (lf 79790579942186610048679940) (lf 3293509) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 8264952072126085890064) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592313) (lf 137998239137806) (lf 4362592313) (lf 4362592313)) (node (lf 1892581) (lf 8707601870102859120652) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 3277175) (lf 1171471) (lf 1171471)) (node (lf 90673421238057828838834188) (lf 9371810766343270563868) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 11141341222) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693645) (lf 852016) (lf 7315693645) (lf 7315693645))) (node (node (lf 117108525670547) (lf 1144000075715338268) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987412501) (lf 7822284272944942678060) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610181) (lf 108862053597232) (lf 64327403610181) (lf 64327403610181)) (lf 2023655))) (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 10478020865789331144716) (lf 1144030862041055299) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548443) (lf 1071941932593037320) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 1108016360619688046) (lf 2056415) (lf 2056415))) (node (node (lf 11342520453) (lf 3539279) (lf 11342520453) (lf 11342520453)) (node (lf 31338833174565) (lf 8264843990133075312664) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 1130534357884059662) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 828740400520232974) (lf 7315726437) (lf 7315726437))) (node (node (lf 783713206245908614) (lf 3441023) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 26941189316623) (lf 7084360459103108497438) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 14496784472) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 135253889826896) (lf 17114718443) (lf 17114718443))) (node (node (lf 7822230220957683957892) (lf 1144021518340046878) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702591025317) (lf 7822284274044454305838) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 891813891691561016) (lf 134704470204565) (lf 134704470204565)) (lf 16376332472))) (node (node (node (lf 11074084997) (lf 3359023) (lf 11074084997) (lf 11074084997)) (node (lf 86441664369572064459407374) (lf 6346382602065745772560) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 532541) (lf 1130494775330652172) (lf 532541) (lf 532541)) (node (lf 6510338135) (lf 9127657480) (lf 6510338135) (lf 6510338135))) (node (node (lf 42333143932939) (lf 3440987) (lf 42333143932939) (lf 42333143932939)) (node (lf 57728186064937) (lf 7084333434206809341976) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747289221) (lf 936833944576983060) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 135249863294996) (lf 1892455) (lf 1892455))) (node (node (lf 10035389090457605750792) (lf 954842291477438480) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1071961176664260774) (lf 8264916056523206393896) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920488879407054918) (lf 891802896575283236) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443662547) (lf 90166933192740) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671546515) (lf 1144006672784883747) (lf 10671546515) (lf 10671546515)) (node (lf 16577405079) (lf 8265096207105371308084) (lf 16577405079) (lf 16577405079)) (node (lf 65427317907527) (lf 1130522266879852612) (lf 65427317907527) (lf 65427317907527)) (lf 8523620417))) (node (node (node (lf 4764917767) (lf 3277113) (lf 4764917767) (lf 4764917767)) (node (lf 88255274414891845003001860) (lf 7895963147455695224848) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592287) (lf 1130533258238197772) (lf 4362592287) (lf 4362592287)) (node (lf 1144037465621446814) (lf 78074720927756) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 86321394720901) (lf 3228009) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611234443) (lf 8264852999531353325596) (lf 11611234443) (lf 11611234443)) (node (lf 14564237449) (lf 1130504671606538262) (lf 14564237449) (lf 14564237449)) (node (lf 1108016365720617126) (lf 101166076067876) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 12013707411) (lf 1008889885857701912) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 7822338313941447966760) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206673) (lf 1130517866820010022) (lf 15101206673) (lf 15101206673)) (node (lf 16443416757) (lf 936857579513495600) (lf 16443416757) (lf 16443416757))) (node (node (lf 48932092846101) (lf 1008901980485607470) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953443865) (lf 9371954907919625748556) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076770979996205891734) (lf 138001997692998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211529)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 972878684850667656) (lf 1008913531800387648) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499763) (lf 828747552714588168) (lf 499763) (lf 499763)) (node (lf 1843417) (lf 1130537661385048152) (lf 1843417) (lf 1843417))) (node (node (lf 9740061028098951421956) (lf 3260743) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 88859811084653856798556166) (lf 7896071233846752313360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115624304824) (lf 891797947900542990) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876131) (lf 82472901722126) (lf 1876131) (lf 1876131))) (node (node (lf 3154370575) (lf 3187075) (lf 3154370575) (lf 3154370575)) (node (lf 103915460010125) (lf 9371954881531346681884) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124497688531386436) (lf 2056240) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726061) (lf 16509747248) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108525703317) (lf 774706001822973982) (lf 117108525703317) (lf 117108525703317)) (node (lf 64324987297813) (lf 7822338316140471222316) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308436063486623812) (lf 118757658394672) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 140204310323415))) (node (node (node (lf 872488965) (lf 3326245) (lf 872488965) (lf 872488965)) (node (lf 121506572181645) (lf 1144031961552699459) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564827) (lf 1107970729612066824) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 639585917098639368) (lf 1728667) (lf 1728667))) (node (node (lf 11342651529) (lf 3424597) (lf 11342651529) (lf 11342651529)) (node (lf 26940786663433) (lf 8264852997332330070040) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734412128261) (lf 1130485979774369812) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852630117) (lf 7674674275065304383502) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175854093) (lf 107215269134371) (lf 26939175854093) (lf 26939175854093)) (node (lf 91276186993368266130636814) (lf 7822284265248361283614) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707800064226900869260) (lf 15838961772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718383) (lf 135255768875116) (lf 17114718383) (lf 17114718383))) (node (node (lf 47830836387863) (lf 878297596123529256) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 7822338317239982850094) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 1130522266074546232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 958573))) (node (node (node (lf 13221601413) (lf 3522863) (lf 13221601413) (lf 13221601413)) (node (lf 999903581552459926) (lf 9371648630159615164432) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094009373) (lf 1130504670935449612) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 738665108900970504) (lf 778327) (lf 778327))) (node (node (lf 42333143965709) (lf 3318163) (lf 42333143965709) (lf 42333143965709)) (node (lf 89464347826477860678565896) (lf 8264952076524132401176) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12027736550504384708614) (lf 85222084116500) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 108861718052886) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697059465) (lf 1008913528579162128) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941189365801) (lf 7822203205952626606120) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712209) (lf 1062939682415673380) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 972867686445547556) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532423) (lf 878297596391964716) (lf 118208171532423) (lf 118208171532423)) (node (lf 16577454247) (lf 7896125303430559924288) (lf 16577454247) (lf 16577454247)) (node (lf 103367511432038939215151126) (lf 1130533261996294212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 3506491) (lf 11208302727) (lf 11208302727)) (node (lf 125905692598437) (lf 6641602564839673528336) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341855) (lf 1130537656284774412) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457315920) (lf 91268860657676) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112710479126669) (lf 3457387) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 9371702679952213475356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118760544960648) (lf 1130512368188047382) (lf 118760544960648) (lf 118760544960648)) (node (lf 1621353597059760168) (lf 11006705700) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7748434236364146507923) (lf 711654507528044572) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482931) (lf 8265096200508301541416) (lf 1482931) (lf 1482931)) (node (lf 5839151123) (lf 137999850209318) (lf 5839151123) (lf 5839151123)) (node (lf 13798732086116386390102) (lf 118754235842608) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10330573028832560988180) (lf 878307492533633076) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416622745) (lf 137997836312584) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 1130534361642156102) (lf 53332287348821) (lf 53332287348821)) (lf 3195149)))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1335429) (lf 1335429)) (node (lf 253979) (lf 954875276826345539) (lf 253979) (lf 253979)) (node (lf 516139) (lf 891797947497889800) (lf 516139) (lf 516139)) (node (lf 1558297153620230170) (lf 138004682096744) (lf 1558297153620230170) (lf 1558297153620230170))) (node (node (lf 92919001325703) (lf 3391821) (lf 92919001325703) (lf 92919001325703)) (node (lf 127005338443943) (lf 8265060158517142978576) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953567416) (lf 972855590743400462) (lf 12953567416) (lf 12953567416)) (node (lf 1892515) (lf 107761669537806) (lf 1892515) (lf 1892515))) (node (node (lf 96216999387271) (lf 3416479) (lf 96216999387271) (lf 96216999387271)) (node (lf 846771849111306380) (lf 6420241643651337650206) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871749) (lf 13154607172) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 129754720993336) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339626117) (lf 864777994370547742) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025196665124454420) (lf 9371900847131911159852) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308436063486509076) (lf 129752774836272) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 16577896633))) (node (node (node (lf 1409392645) (lf 3326247) (lf 1409392645) (lf 1409392645)) (node (lf 990895282651873420) (lf 1144037459110920259) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056371) (lf 698139315498287116) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 7674521149379438624776) (lf 15101305045) (lf 15101305045))) (node (node (lf 9597722763) (lf 3359063) (lf 9597722763) (lf 9597722763)) (node (lf 57727112241161) (lf 7895963151853741735960) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940565910645915652) (lf 85222083657748) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 101165002326036) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398543) (lf 756694357259911184) (lf 44533509398543) (lf 44533509398543)) (node (lf 91277957943849737030778894) (lf 8265060166213724373022) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436432455) (lf 16846323828) (lf 5436432455) (lf 5436432455)) (node (lf 1949932) (lf 6789149506826970382372) (lf 1949932) (lf 1949932))) (node (node (lf 10268893331) (lf 918826693899681832) (lf 10268893331) (lf 10268893331)) (node (lf 9002839869819446395028) (lf 8265105211006091182126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587207) (lf 1130534360702631992) (lf 48934106587207) (lf 48934106587207)) (lf 14093884494345342271550))) (node (node (node (lf 7231862348606289805445) (lf 3309873) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 319523) (lf 7084261372214724771856) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 1130512367516958732) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 828737101985349640) (lf 778271) (lf 778271))) (node (node (lf 80999653353768227677749252) (lf 3473761) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716168319113) (lf 8265006119719660945432) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027382981) (lf 1130534358286712852) (lf 14027382981) (lf 14027382981)) (node (lf 7986798631) (lf 7969732112650693017622) (lf 7986798631) (lf 7986798631))) (node (node (lf 936828446616682632) (lf 711652308504789016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 26941189333009) (lf 7822230227550390878248) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750395921) (lf 91269867372582) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852564565) (lf 1098969576328527910) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253401) (lf 918841537910636588) (lf 1253401) (lf 1253401)) (node (lf 1107989974287270038) (lf 8265096213702441074752) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135804116164807) (lf 1130537660042870852) (lf 135804116164807) (lf 135804116164807)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 3440961) (lf 13355835527) (lf 13355835527)) (node (lf 99517413499013) (lf 8264916043329066860560) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114341567) (lf 1130485979371716622) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 108861046964236) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112711552835717) (lf 3342701) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 7084333436405832597532) (lf 26941055082509) (lf 26941055082509)) (node (lf 630859) (lf 137998776467478) (lf 630859) (lf 630859)) (node (lf 13355938164705535279146) (lf 101166210285606) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 46731190542357) (lf 878296495806578716) (lf 46731190542357) (lf 46731190542357)) (node (lf 1990835) (lf 9371954888128416448552) (lf 1990835) (lf 1990835)) (node (lf 16309215443) (lf 1130534359494672422) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386390102) (lf 936849884542795832) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 101715094462613) (lf 1008905279020490804) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581241) (lf 698134917183275016) (lf 1581241) (lf 1581241)) (node (lf 1549287205854937112) (lf 1130522267685158992) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3408145)))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 1335431) (lf 1335431)) (node (lf 1302683) (lf 1144026468625399884) (lf 1302683) (lf 1302683)) (node (lf 11584834534455200006170) (lf 85221278810120) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056413) (lf 1071986464089030764) (lf 2056413) (lf 2056413))) (node (node (lf 92918464454789) (lf 3539277) (lf 92918464454789) (lf 92918464454789)) (node (lf 15503581351) (lf 8265105194513416765456) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 137998239596558) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 134149948997646) (lf 1990851) (lf 1990851))) (node (node (lf 6420178585566483398790) (lf 3539325) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 9371720695450234617886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 16845946950) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960495) (lf 134153572876356) (lf 7449960495) (lf 7449960495))) (node (node (lf 6641530511650192507012) (lf 954849988058832926) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322573477) (lf 7896017207143898185774) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307415701) (lf 138005084799024) (lf 119311307415701) (lf 119311307415701)) (lf 16510779576))) (node (node (node (lf 4630683653) (lf 3440941) (lf 4630683653) (lf 4630683653)) (node (lf 52228882882575) (lf 7895891089861657165840) (lf 52228882882575) (lf 52228882882575)) (node (lf 9224227824150015983770) (lf 9395462156) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 101164197019656) (lf 14832803997) (lf 14832803997))) (node (node (lf 13624270987) (lf 3211609) (lf 13624270987) (lf 13624270987)) (node (lf 31338833158153) (lf 7527046284777389129752) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758931077) (lf 882790749048438804) (lf 13758931077) (lf 13758931077)) (node (lf 16443547845) (lf 9932963860) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398537) (lf 878296495001272336) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015105872015) (lf 9371954882630858309662) (lf 105015105872015) (lf 105015105872015)) (node (lf 7449698375) (lf 747687708499165220) (lf 7449698375) (lf 7449698375)) (node (lf 1933520) (lf 8781397866791225835556) (lf 1933520) (lf 1933520))) (node (node (lf 118208171548823) (lf 963862690173468712) (lf 118208171548823) (lf 118208171548823)) (node (lf 16577405107) (lf 7896071253637961613364) (lf 16577405107) (lf 16577405107)) (node (lf 48934106488855) (lf 1130512371275055172) (lf 48934106488855) (lf 48934106488855)) (lf 1148555359906676926))) (node (node (node (lf 2617319431) (lf 3424565) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 6346436645261274316816) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 1130522263121756172) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 7674674271766769500168) (lf 15101321375) (lf 15101321375))) (node (node (lf 112709673787531) (lf 3195235) (lf 112709673787531) (lf 112709673787531)) (node (lf 101166412497032) (lf 8265096191712208519192) (lf 101166412497032) (lf 101166412497032)) (node (lf 14027382921) (lf 747682760361295894) (lf 14027382921) (lf 14027382921)) (node (lf 16040911015) (lf 7969930271034297679894) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 878307490654584856) (lf 1204243) (lf 1204243)) (node (lf 35737416605713) (lf 7822284270745919422504) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206733) (lf 1130511269750145062) (lf 15101206733) (lf 15101206733)) (node (lf 16443662549) (lf 936849882931986480) (lf 16443662549) (lf 16443662549))) (node (node (lf 48929945346057) (lf 1144021519279570988) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515577) (lf 9371954901322555981888) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1130517868967493702) (lf 135804116066455) (lf 135804116066455)) (lf 3482023))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 6641602578041397330052) (lf 7895990169053459496976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 747682759824424974) (lf 12819226783) (lf 12819226783)) (node (lf 942183) (lf 129751768203276) (lf 942183) (lf 942183))) (node (node (lf 7527046280383705464964) (lf 3195253) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90671650296583557193433100) (lf 7527136358968959959068) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 1098963531296833558) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 13153894448) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321931657363) (lf 918841536836894748) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638579221) (lf 7084360466799689891884) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369477) (lf 1130538757541249062) (lf 48933972369477) (lf 48933972369477)) (lf 17114783975)) (node (node (lf 101715094446217) (lf 918839882200670272) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288703145) (lf 1130485978969063432) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101272279) (lf 1130534362313244752) (lf 15101272279) (lf 15101272279)) (lf 3391763))))))
set_option maxRecDepth 524288 in
private def p35763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42e644890b5a16a1ba285bc6990e6142d646788eaa167222c47150b186520a3a2f4c49d0d6a161c25b45e78bce188c2f450af8b1212da476c87111da1baa856c6d50b92133a3f5d08900c223ac04583db919e1faa1ecc3d908560f6a855c043029641ba814c25520510eee12b83baa153095c15a8291207a1bc2853c01103a9429612b82b3051e412c04543bb8d9e019414843b78776108c1db50a3837e198c2f250a1831e18fc2d6509f888e11445bf509d8f921f145bb509b8c3e186423e87bca133010c058801b01fd3c4e84c8eb703ca3c4a84cc1e303d23af22d1c7830b45425e12c804d04fd42560b2819ea127158c848c60f0cf1423e01180e31f614236182908b9236210647d8840908b21fc42250898d9a1bba843c2e3066542163618286a1070f441e382d8a10302dc07d43bf877e10fa83fc47907a541f60b281d4a0f7225c48b88a2a0f321c4476426584aa00e417e8264a0ef05940d248018dde095417e8039100141d634386890e621ce2839c0b7024541c605b811ea0df02dc07f506d82ca02dc0155069830e41a2835c4a50c6e18e4264467b8812125a33cc67b0c3219e2834c63f1f05419e18c832105ce03f211bc21d046d4196204848ea0c702dc07e50618446087407e505f8ae61d3a82ec88d11ff244447f505b816e048282cc25d05ce00aa82bc473091d415600f86a2a0a7127c03484cea0a30dbc21f504f84b61b7c351504d8522412e46e87e4a0930b5436f806f0541411e04488299052411648887e6a087239c42ac90510a94106376903f851e40f646e88e2a077243c4285039803a008c0905037923222be48688ae8e971a8c3d5874b0c6940d612a8fe104d140ce24e84b49117243c4455031a06240cc77c82a51ddd40ce15e82b11dc540c67728f0705563bd2817c25504c940ae3d5902aa05b127435584b4a0571d1c31a502987121ab401e8266a04f1aac377486587d220c44878864a04b0b9405e811ea047408c09e812f1d31408e73381371cf140860b281a0a03f13dc288501d837e198c12941058cca120c3df41018202004c082501b8aae05127d6c47b1f59406631e84bb0a593f7e3d486610f261ef2785c21708d6043c1224ecd8ab61cfa127c21f049d202e3298217035e09040d4c5cf0fba207a0d1c1a3002a06a224cc259008e1b041d382d70509125e24c8421092d1f4e011801d0cc604823e8c00f0fa61f42041c07b0105177e3d487790f7a188c3a744d591aa12ce486880a824f002c0008fde8107129c2ef86e109a9001e0308139000e3c02040c6ad04c9002655887251575001e09c805d1d9a001c09c812b00be016c02c8e931dea3c2c1a18008800f04e409d80071e05002637284a7024e074426a4007894e04e4041808100be016477a86e509ba13547838f050b6a135c3648eff001212cc0038ee50afa161c75a8f0d02ca01441d781c50349405e1fe87a48b4711f43dd45998b32168c31a50158d921bc2259c00b000212ca809c377087d404631e8530a01f1d9c3d148c186de0f523eac053034917de3ea88c10bed1f063d487c090cf23e4433500d894a096402a802aa01715f42fb5009a00e1bba480c2e5062d1f5e3eb8900994b329c6528634a00f3f6c472417d919e221a003c589000e00040be4fdb922220a245fc165105f01441d781a480131b24355800900023f6c37780d1100323b413287db8fb620ba060c223018112ce35586ef1fae12da0bec5f7096622fc48880cf100205f27efc5f71fbe12da802c8f91181400e36e86e5068d40067ea8c848e930e7c36087490ed53fe6136802a90373fe440d4fff8a923ff63ef88209f1b18ec7c64ffb88be08d27fcc92311a13fde0cc818700553fd60c1819300553fce172834a846b18fc11a4ff18c7a16aa7f7c4a709a93fb625386e509a93f9610e8fe49fd7116424a4fe3910a1fc648287f09fb71b247ed4f818c263e02479c21d1fc5228649188a090c7241447947e38fc6218a7f4c91111053f9e00580010d621c2c25a88f3120a221245bc923116d22963fd88d28fbf1f7c452483d922e20f23eec7dd11753f963208fe388b208da7f0c887119e20b2259c00b000212cc2fb8fdf9106244445f4f8f8c823e3a7eec85f121a204a3ddc7a90f753f6e00580010d5612d47ecc6ef1faf220c48888e49fab087c11181209fa7217c48689189fa30b941a34fcf9f1624727e6c0851c793f2e22b848e9f9310047ca4fc781ea08da7e2c25d04be10fa7e1c2e506393f063ef87f90289204643a87fb922e20423f0c7e10ff53efe135845b062d094608e82509f7b0e5443a885d922e21727ddc56b0b9d3ee607b8277063d3ede1b78fb585ca116c21f4229842a08a27d9c45d031a3e0a7d8c237046611740d24faf87f2083a7d6c21f037a093a46ec90f10610496092801b024d21f63f1887c909f1f8c42747cf8f9e23743424fab87f23ea604b8fa78382083a7d2c3331252212e47d884a908f248c4234fa382ca00aa7d0c21f04a13e7e2b885ac922b245c48a4f9d80d604827cdc8731f33248c40d482391b2208a490c92312413e5e21183d487ff0ffc7cac455091d3e4e22d83189f231a14471890f11b93e3e10e80f91f1b117c11b4f8b8fc2205a7c4c215019a08ac7c3c1451f0b204448b87f6846b08740c782349f07087411a4f81815e08427bfc4f90a55) (ReplayFast.packedGroup 6 0x45264728fe90aa640b289ac6ab229143e603390f8a14b0b1c55b4ee987ea123a748cee91d213fb63ff88d29fc70dbc1d84f518dc60a827a6c37720bd3d1617686a29dd344d47744f398b4e1322774cee91e7201bc7f64f4388ea125279cce91226a3ce279fc6b1016600ec17d80d91fc640ca79cceeb1e863ce40388f3e9e873bac7a2807109b63d347a18eee9e9b14f47a88fef05621b747a44f45a14a3d12379c2b10de53d167a286f31e990e8e1d483a31f05454e283902ca2a311f421f514f8d4e42e28a6c425046d452e35386e8a293221c7e35147875216a28a2c8e50dd1450e36e8feea083410480f4f438de6450c7a146f38de6407a8a1c0630d560a428a0cfe9227f2394378513d890644ee3328fa09e7f14f47f786dd1e7d44e647586f08de723743794f518a7a3fbc36e8f50831306240b751378d521bba7e3c03b1f8d44d629d8eeaa2671ad425b51318d5623e2897c327051d44b621083dca25711647c150b388ea092a7a5d0b30de13cde1ba816e922324447a58f3705623d02894c6410465449e31e91258b56448e315852ca223209430b510787fa0f62379c8e30de31bcc33e86f0a193238c37450bb8cca094a856c4fb018135266a38d490c6942967a68f3905623d12826cfd7204d410681e9026a07f409c355803f11ca3fa425b501f80c60c9c367828e9f2f3e5c2484fc78a1240b27d8c7a70e8a1e927c4c6a90de53cf606d802a925b197c7d0492388f63e8248bc63b046524464888f47055a3cf2488c2b5058e3cd2487c6df054124363559088920f017c85249058566413247ec21d1f6123ee2278f8891f31b3c82048ef8d4e444225ac49d09692386367903e91b3087c88346d780be1b5a2e4c0670b91233e02d90c8919b01a485d48cb893e42b2040c255010122ce2a8901e848b085c122487f8c823f1a134c25504d1099e12a8266845708541154227842a089a258c49d096112e624e84b8848f085c1234243842e090a120c21704810a2e12b828a899f127c267428f84ae0a3a146c2570519094623f8250904b21fc412481990fe2062406c87f10191ff643f87fc90d72364435489d91b222ca438c8d911391f6643887d890b321c442c47ed90e21fb2448c8cf11211fce46787f28def23ec37b489b91f6226a41cc8fb10711fe647d87f890bf243442f4743922e1d0a3ffc9170ffd1f3648b87cc82c7245c0b14897922e225a436c92310d9232647c892c918f23e448348a9920a22a23f7c9110fdd003e487800e8e8723f43a146f791de1bda342c8e10d09185e4668616918b231c30b48c39192185a436c8c30c2d21ae46586168fff231430b441f90da107a3e6c86b083d058e3ff8162801f1f3400747d98fb2003a86ec21d21b9432e03490caa10b0964842505f8f56417a132c6b304c9407610f901c9e17195c7855029858240a27e5c4731f953e3610e8f8c82df08840b7474f8f561d3a177c25d05dd1ee63d487b88f7b1ea43de47bf8f521efa150c25b054113f625484fc846308741184233843a08ca11cc21d04710a1e12c8286850b0964142428184b20a02141c2590505132625284c88e031eb4380427f84b209fa126c21f0499094e10f82528497087c125512188fa3f7a082c7a90209447e219842d07a944760da802aa23718fc0d242918d9e095c41b829086431aac443911686370c6c2128320a23301c47f7486f8c2e107c43788caa22f00fc8575049833e008c07d5041856241027dbc4791f6d205e40b841f10df2364437434184b6412419d8341077944561bd81a4a227234c3375111858e1bb285ac4fb0a610ef61de843e896b00ec06884b4a07f0ac412b9015065240fa820c25706524102443d0b5110d443e0118122a21b1aa437448df807e409c7eb90ae900b237c402510b816244260098122a20f11ec12547d18fa22232847c641211d441646988ad922e22b2857c49d0d5642ba408c811091943e624f90f8a1531b3c854510380f63fb2880c07d1fd912de24e84b6a1ff095c14850fd825a022287dc03103ca022a87cc5bf099d42c612b90b0a1ef1b9487948bb8c2e22ec48688c6a1931b3c86450f5817618d2879c0771fdd43c635590ef8d921bb2876c139011143ae3549088a0f33f5c84448ed91da1fb22edd0790fd9175e2ed85d691e3244447848658d6a16343ae46d78566219436b50db85f61ac428690daa1d320c41b250e785d60d12872c65d0ced21a64918869083d438e23b8494a193095c15790c8a1c31e241ec45b3808a02c22d7c5af0c3616ca485c0691215437e3c485e6a1bb18fc119503b8c5618942f04831a07620c2401c881121e200a485d0c312161b5a86dc6f50e1543661d481a2a1af02dc0958122a1ab0c8c09150bb893e42b4865890ba176224228cc5250a3218d22ebc5d70c69220e48888830bd124263bc86a2879f018486143cb87960f3c21f48df90e2242a3bbc91111be1a122e4c6d5093e42b42e488910eee233c48447d78fae221a047c023020502360468001011d434e24e8035096d43463fd881ca19f0bb421f5045a08a220a3bac22d034d1dc63ba867f0ee1433601a85e88daf095c36b8290a197095c36c8290a09b095c0ee904d01194326193828ea18f0c8c09450c580964082861c49f0daa16f426750c191c61bb285fc483217b1994127483791da20da85dc8cf1069)) (q (ReplayFast.packedGroup 6 0x4ac0908c32a627129c62a854518664c462b28fd4a61f06bc12041618b7a0584861530d8dca01f48ee530b874e0a02984c0d504554c1e149930587f20b72981c2db04b200ac13a86a2a6031c3438986a2a5ff154406a822b24624a1a97ec6bb0d7216a297dc6630f1207442f252f984ba096c1a252f78c7e02fc05b8635085208da8c1c19d23054bd60e481cf00554bce1d792c8a5e30d740428148a5df11ec33181d1049d4bb6323864b17b94bae23d81bd04954ba633181bf04994b9e2a492e58fbe22f2971c663037e093a970c47b039a092a46dc7fd11b5104626884ea861318ac31285e486070c242088302a5bf113c066822aa5bb192c3268b34a5b717b42c952d985260d2296bc29907b14b563ad87b1206e4b42969c65b0bfe19ca968c56b0be2164a915d22b25254b3e221835125854b36054815ca5971a643b552c98d820a1a1a6c4811fbd0d261a6842d06914b1e0c790dca547117495152c5869e4b0e1718304a583085c32b84f710da160c28a52bf8ad621b295bc29307b14a9e39792b68f271e4c95352bd831e16aa95dc57f10d94ae60e1820ea56f12043df52b58c763eca959c72506654ac607782329f4b1c947d287b6a55f1d6c1ca52ad8af205ba955c40b23e14aa62008492a54f07141eb52a58cba19d2951c18d04614a8635e8282909f0ccc427854aa477113c91d875b1032247c949529f9fa60cca94ec40309254a6e35e8280a5331e0c3de4fd3904621321c9cfd307254a5e9498fcf044d43962af863921c94a561498346913b03bc7f248618e4a1eda30ac39510b62184434889d0c2a164a949c7090f614a4636087a2a51f1cbc2d1528d882a0e52945c0a9081a0b7a944c1710b214a1e27b85128f230a7483f478d8f1a1e44942c7150e1e1a8a933c45f01da08c40bf818b012202a482c9266a50703a494152598c224962941c0dd00554a061b783b4a4ff189429845678ace0572435c86b123949f614c83d2a4f718ac298527981e2057293bc4f70a1d49d631d8f8d1f06012c070817f005549ce3978481068e01d41a5526988be49a2938c57502dd49be1548f54a4db22d43f18398a4d7206445a52698c7648a2933c0ed04620c7418b818b24c9493e32b924ea4cb1af41425263831a0ed2930c26b0765497e22b923ca4bb15c42f1525b81da08c292cc5670cf1495e27b854aa4ab01d401552538816125a928c71701e20c72927c10f048d3ff67fe854aa49b197c7d6524b88e249261fb8492a46f11fc91b5247821e195c392854b1146229c3ef87ff104a24a412385c50f6d49160ba8228a4874344114524183363e0a91fc8af0b1d48f62398494860f0e14183523b8892035491cc17b044d18de3038636a46f046449646378c6e19d291ac1190695213e42788a6a467489c0f5523191362052917c6c1050148b627e8634a457246c44d8512a45303b411b52278ff62022912c47124470fac7ca522187ee125a90fc05104fd48761498344a4371f7c2a45219850209fc34380110541485e31d82369dd311c4774501b81a204241a98245203648563fc8820a3431adc8d0521383ea41f2908c0470505483e15c91a0a41b016c0998086a33f078c8cf8829011945ae0b281f9009645aa7d1c0731f45482e09f808ca4131b641475207850e03e40d15205a39210fa901c0330272411c8ea40078116001c046441f8666212c20f52018d9e458a8ffc08907b623ac84451fd806243ec82290aea267163489951fb806a1faa8fcc8eb0dd947de3ef88c2a2b701d48ad51f58d9e1bba8f9c6cf204d47c622c848ea3df1b3c02d91ed8fca47ae46e90fea3d321a441d8304a3cf00c48c251e58baa3fba88ac6b72229478e3318fa0a3c301340ab51df82b604023bac04b0ee94776361805522ed476e02886c1075e0a128ecc8b90b95475e01791cea3ab1ab48d051d38d86015426451d1a27202328e7d13901114736366803323971ab48de42ef85de10fa8e4c6ff05dd471e01a808aa2730f6c89c51c58d5a1b2480491a0a3871ab487748ed91da43f6017805b21f947060b283a5034946fe01786c9027646f64768088a3770f6c4759014a37307a404651b78d5612dc819856b236b144c44d88c2a3670bdc1b250b18da642c28d8c3a5050946be35b9032a35b13e438051ab86de0f5a8bdc58922f546a604491a7a0960a3a8d2c6e5054145fe1d0917e9fb33f6481951a380d6052c05b915ea34300e417b902ea33f00fc1c48266a33b019487f519b8b26466645788c4a32f1b041425195a00e1bc28c9c36f08f20f5a821c36520861bc28c8c6190bc9463e3438282a31b116c7e1518b837205ba8c4c1b720b1461e44487db04cd46162c484b6a3071d9c2d75181857a45ea8bfc30f04fd45f63679164a2f71adc8178fe1096d45e68048080a2ef0a841428fb7050545d63618284a2e710b418e47d18d860a0a2fbd0f90b7e05862fb888e806f058405980370fa145c603681fb01611f4624f87d121f145be023827ea2db1ab4804516b8b4206928b4c18d22cf11743208f82a2cb010435686ed11ca3fa47ed9033205e13fc17890aaa2c71ab43775115808212dc133857d2229410636790408a6b1b3c15b828e8a5f14bc30e8534a2c32374865515f8db201a446e90d5051d457638b8738a2b70d0c48751598056071c08f5157a09a3f1a8aac47b07ad) (q (ReplayFast.packedGroup 6 0x17c1b28831051d25e61518223044240341688da31b92078c36488ef0bb6001a4bbc50d0d621b4686d88f502fa40ca1ffc2a300a2011c1118221201a31445fb8c370d620cb46228c610d924c2a196c223043e0ca4369805f051e20cc7f491e718ba04a461985450a7a315426e8c5881a7109c21c831d0c660884310822307fe034c12c8261201a2644992802b0a660cb436882fb26424c7c63046d1894e18843198533087208742178c651c3e37346f486d1068e35c419489e501aa25e2368c6d100760a8c1698c231c2204e4030932c865b34bc2138439063a188431982230442034c806853304b200ac992826107fe10bc99083472635034e1ff842708720c74110842f04460cb48d48d9713aa27341a3825b0056034c4bb931318c125de252850d1a2d034e6cb821d12ee31946a780cf01a64ca24e6cd970442088c10f89cd23f24c6c70f8d4f06520cac01c8d711942096c08f802b02564ca298dc9cd0446087c09482210446302c12d802b094a4cca8fcc9cd0446087c634832b025230ca6cbcd97263631928d4c32d07fe109c21c831d0c6608842178621044614cc252802b04b60d1c4c68c0b139a365c8d48c649b2f0bdc17d8d4e9817302c19583271ae9302e31986290c4218bc63f832919492636111821f02510cb61ff842708720c743198221085e1884111821f1b2e31246cd8d4118160bf429984a50056096c1a38d57139a0cb40948c8487ff109c21c831d0c6608843108223043e0ffc6cb8c49264a350417e8c0b0a661294015825b131a355c99382a323f209946c388270db201a446e828f064604a40878c84a64f096c6ab89a90556364a605cd4105fa088411189d50a1614346c58d83094a00ac12d8d5709ca302c16d82a913514c966248d97084e10e418e863304420874310822304b240344c8802b0a66360c15184a70a1a1ac401d8d8713ae25fc0668945206602b44448c0b0fda4c9a8d4cc451866310c19382f91399264611082231321141662282b118c10ffe282842708720c74992822104460ffc17c82fb18860964806802b094e1a3462a8283054646a462c853b18663f54981c0ad09d946a617d84a718aa088c11082f91886403462886210c6614cc6228439085e46a41a28c33064e1c244f251a980d21b648978bf7006a274e111821f02523f54191812b23511a5e825808887ff14142138439063a4c9431982210c42088c34b85332606275499b83ff225e0a8c99a899185060964346802a87ff109c21c831d264a141434b86210c6614cc98189d5266e153c083871d044210bc111821f12ea4ce412c802b0d1a26444d582870cae13dc1ff854b13a6229c233882504894ce61108223267200ac16d89aaa6730b6c4d449d58442088c4ea89d700554cde99b850b0a0e314299bcc590a1a37024bad12f12e94c0e21c8221085e088c10f8345139a4ccc015898d26062752999c21f13ae2644981c10f1916143461949758442087411189750056275c4bb89ab015a4c0c49f4975843a25d44ea933713511a5e2138439063a4c943198221043a188411184a5201a00ac4ba93330a62275499889a90d2e4cde056893b2607154c0678c588d2f26a434e86970d4208841119302a66b4cd415282bb180d4cd669f82af18094cce27282db13524cc699882bd056234fa998cd4d054a35b2897c14f1fa914162138439063a4c94110822318ca35c4282802b04b2353c17b82a5135244bc6e6825918ca109c21c831d0c66188499889d50a62139416d5331843a25d434e86970d42088411180cf127602b498151f989b60b6a897c42708720c746b882591a9e0a9463282f7135208744ba86330c4212b429989d5019e24ec05682da8a0b109c21c831d264a35c4632871d0446087c25284a71b9a37a401d86d900d214146a782f70d6e0a94817912f104d141634682830a0a3842897c8dd225e0a3c8638ca08a0b0a8c6b884a71bd201a436c84a51b9a00ec21c8213043a10bc35591f902fa224425b90331f8e133c282856b0c9e1ffc451854b020e0c9c1a2897901aa273a8fcc6d923f14cae0a7811ea64b18cc11086210446096c01584a5094e1a34299932518ca37346f4803b2656353c14182a305a6308c7088139265f0184366932d8d5646f2995c4a51b9a00ec10e82f713ae25dc06793299c2224fc2538de9057a02044d5882d015a0f6c611932780c20222992c6210c66129429984a726420be435989d7264e314462a8041264a3182993c4a5007214346e482f9094e12946de86b3264b1b34991c2bd22f14c8634684a7094a087499082fb13ae25dc286850b019e37042b2893ea643088410e8c5118aa310c358828305460b441698c4d17ee318401a80610d9a1bb447288eb1fd20f6c25b808b0afa075c0f181a1186d4c4e634873926264c7e6348c650d4e109c21c831d189208842178223188a0d1c19489cd05f2310c12c802b094e315498ec06911f127361108223139e273401553138442088c12d931300554c6e17c8c42a633096c110822326320a8c1648bf7008e00ac3468282a633088c110900d18a21b2412d930b0056129c3468c550506151416986ed18662fdc475803500c20f6c044931782563f52985c22304424034628802d008e01445fb8c37207e1bb42c688eb18da0f6c360931503c63134168930aa62b088c10f808d241a) (ReplayFast.packedGroup 6 0x30146038a47222e17a45fd91db1855291e1e28c2f0d96221a4eac9d50d961b3c61783c5180d275601d86ab0442087437788df11ca2fec7f48fdb096e17a48d0857d185630141d48051034d25de3558221043a0b1c4ea86ef11be23944758fe91fb60f6c4bb8bf717f600ec8d084b70bd230142be8c2b00a20ebc0d349d5858e44fc36786cd058e08841118fe91fb6445c37888eb07b625dc5fb8c17180e2fec8d0825b180a0144253802a92ef00d40f48007262923de37c904e91eb0aac6a048ed894a129c277486384420874310862f0342451c0cf48578442087c2ea81d490a71aac3568d8300aa3502418c6cb0ddd200613b831684ab09546c347f38d221c6a3f4cd870a72362a12acd8b0a763212069c83104c902ce0598d0c818f12b43f49035206502d609e850914e502ce0598d2e810f01740ec80868167034c2138439063a18cc310862f0166031c17d80b504aa012402285330b56028440089770fe6370499b813d14e51fce26f8dc90fe636f2400c2fb0a1a2e3c5398801025e04f4639912f198d20062c48d268fe71acc15e86cd100109560598c00816b109c21c831d01a602d40598c01018e012468b86210c660124299804505f6143412a84e9198e04f40508a7284ab13a412a87f1813e29cc09e8d2084ab0124023804504aa08745798b452662456c3f88abf02ea05dc5c08767171d1fc604e902314e5095610e8af3084e188421a862f077216c45c0817b171d031e0168bf70092011c0228c511b2e310c61b8c61057a0204416817d22a642bc62c84e918b902ce62080b501a600b42138439063a04e406387f300c202cc0b98c9d131a0d0c6b682af0db2274a0b9c0610d4e0b248ff40b380c2127c09c82fb005a02cc42988571b9201540298d4d199e095415d8265104e20ac416800f0fe20f6c06b8173010d215e09c80d890a71a9c16486cd11d91fce01687f302720bec6f282c910c61f9c419885306ca0c8c42b805319862634647901f241a35840ec81e319da23c61e18da690af18cc310853310ae36f2431c6a70c66088431486210c5e088c7f48fdb04ca35248068dbd10b3143481947f3827218cc31084d70a661fcc98882fb1916215e286856514e51fce09c80d91b920b2489c90fc818f04e417d807f01a600b42138439063a18cc31085310fe6142c99b8df900aa0b24775825523aa209c415882d10aa0f6c1b28323131a055c649805b018e48323f9c6330c4214c409c82fb00fe109c21c831d0fe520c641683db000d1fce0ae8a72818f00b410e8a73148e24f42859337018e014c0078173198d1fa610e8af30c4218bc0bd8175171e2afc30585aa897340cc822808884d3088c10f8343025103662868f3e816b1fa405a82c91a5502d63f480d310ae02d4256883112ed02d642b8bf705f6109c21c831d01a610bc134834b1a6600b43198213043a1884111821f0a66304c35890db0a1a23d447b8af316361fcc0be8859097204840838323025603641b380b508ce111432b8245103a1fec3ff85830451215e06980a10446087c21c842f04d204841a547e9887210bc134834b0646034c213831d0446087c3f48863005a215c4788bf70092011c6288d9718861ac41b2902f139b3f6c42948f185f60d9442988f11fb6436c132897792ee01540248c0492ef304c0238d4490af18cc3108c69184e0bec02485331ba214345a2809f14e51fa621c842f04d20d1c19180d3005a1fa46cb88570d6640bc415885506ca10e4217931706951fa621c842f04d20d1c1a580d3084e0c74111821f0fd2218e09581208fd30144191802d10c61fa44bb497999d20f0c6d147e98446088480680890fd221541b282fb18a21ac498c8c6092ef0c8c63482fb20863852431c22304424034431808d0fce1fa47f4885500c20d9417d8c51186e315435891e72066317426e933690c7017403082230442403410f81d710c625dc0ea89790786330c0f18da692f301744bb83c312f217540f181e9199525de37a8c3b12ee33a24bcc6f5189a368c4bbc2fb0a1a3f9a431c05d19aa33ec0f183c31b69215e0168d971886354409c836510a6215c47883db21b635140298cb3000e0cb60f181d91a860f0c66e4269865a09a468243ff8bb60222134c26907fe0aec418c2bd183d0ffe1ff832d1a66365c132882b10aa0cac111821f025231e21ffc26901a60cb46998d9707fe2fda385c05f21610ffe62186b3005a0aec8178fdb11ca43bc63042699882188431980d3009214cc2138439063a0cb469986f51b2e088c10f826907fe1acc132882b10c6215486d870b266e0cac9958c8a86570cac097836487ff0124111821f1a8a14345bd8b450656027c08f8c7c84d3012415182691a8a14345bd832912ee34fa134c049057a09a42868dc884d30a9435982a3008a1bd4016821d16f62bcc385835711ee29cc3ed809d12ee09a455f817519690cb669986210c66088c110900d0a66034c0288047084e10e418e83ff106231445fb8c370d620cb462282a10d8e3184164930a865b0abc19648318446087c17d88310a1a2dec4bb8129181525de5bd8629085e0a8437187c10e4a2e4a418c2fb182604e44188d5d05421b946de8dc900c21a9c16491bf14be15946e0483186520abc5a043ff80a2011c1118221201a00b415183ff05f625dc6098cbf027225e46ae83290da6)))) (q (q (ReplayFast.packedGroup 6 0xdec61b8045034d273668683a90a0a096c60980b505460b4c4e68c27181e35c467d4c0f8c6634341d485050c42096c609852d016a109c21c82d3062e0a8c4e68c270166303c6a14c2784b608841118b93894e029c01549cd98b237046fe8df91dd6468436486ab201102d669083a90a0a096c1108223016a011c01584a7184d02d668683a90a0a3284319862104b6304c29680b30872109c18b8d43008a36d48d283231b4604f405a8dc91a8a365c5c989cd13a9368e6d18c509b6b18cc310852d181d365e6e482bd1a89303e6078c05016b028405a4c05980a36f26a1c221044600ac346869b0e35328617889911942353a4c8c0471321328612d8c1319420884314862f0446365c67d84a70dca00ac0228da305ee35346a886c922ae0b1c6a183c3078a3fbc27085e49b47310c6308c69186e0af4364903f0b12138462e4d978996303c6b8c2f70a7235426a7cc5905ee3baa650cca118a133fe3c483d6984f348468e85391a65308e0bc92d4982f341415c8d1094cb309c62045058a0a0ea453284db1a39299668683a91a42308c2138439062e141431986210a5a305c5328c4099f718cc31486210c5e315417b8d4899d332741938d6c999734fc1938c7c985f34fc998901f1a99304e1108223094a012401545058a0a34844bac53b18f1141628284270872308c18b8d2107523434319862112ea30bc2968a65a66204f410e8c13148b029c0508a4514ca035452f4c13a66204f41108223182530be998813d0442088c0248c138056341417b8c13015a24ea613c2f71a0925d66228c4318c20a9436c80690446087c90088e311ba431c1474505884e308c6908d0d0c5210bc31084a512ea31446228c430a0a01a436c804118c2409c47288e31fd23f6c46e902d01020a3c1a88551092a19dc5074975984e109c21c8c23062e18cc31084a50a5a006469083a91a1a088c10f9331024225d46178ca185ee3512617c509015a26e2613c439184618cc31084a50a5a3484686842f068a309c6179331194235b46ae8cbb8d9a455a650c6d9064e322c64e8c658562455a617c9e50a1230ae29d8c8a984f14ec6194c239a42088c110900d0c66188429683a91a1a3104111822104b2011c015900d1a2e04f42848945015a26e460fcd07056234aa60bc4a71a39304e1108223135226ac015436986ca0da417882f709163bac6d5804705ae2642607cc550a7231a2603cdd11916456c6ae4c058a7237425fdcccb03d232ea5fbc089209642c25c9d1b31a890ea61d48d2a96f707541eb4b1b85764682539c05125e5174e70590f11b890ffe02d84dd19310ea66868c0105920ea40598223043e0ffc5398b1b005e174c5bd8b930d9a01845798eeb0a7214ec6a88c7d13a604a41a18d3e97270b2431986290c4218bc6a49203238a017c02d805d1bda35846478ced171f456c1e182de970336f45798d4496f70884111900d09d9174e60080b31a1a0ea41ff8b1b0442088c2e98b7b1a9640342794b7b8592480c8e2805f00b6382c6b482691931174e0598d0d075230041ff8b1b14e62dec68283ff0166343460083a916362e045398b7b094e0b24110822304b2403401580510ba6374465f9015005e23944758fe907b6001c04381d710ae2e3a2e9c4a7005e0b242e988e511d63fa41ed8b931f8e001c04381d710ae33c22e9d0f1204e1b1c36585d31c4d2e0653982c922722e025c9c22104460964806802b00a2331c7e38cbe971f08841118cdd19e240347e38ce8970300bc00390fd0112075c02f805d10ae337c1348c7496f700bc16482f723aa480c415882d00b6017442a83db06ca001c19181d710ae263463a4b1b94e60b2462e8b1b16f6310c0198b8107b623ac16486f097034c5404481d700ba2e025bdc2c91636129c110822304b21af4806802b18a200b40288c3716f64c5404381d71703215c61d4b7b8fce0f6c7f488eb226643c48138c6d18d21b2c36786f918e231143a2904e963708841118c5516361b34030900d18a200d49964a73827e04e462c43ff9802343453983ff027231021ffc0b30e66343416486330c52188431783ff16362dec6a491c51bd92dee01782c900c22bcc04491bb1aa12c6e6218c5515e701848e643ff81661ccc68682c90442088c8068af318a231a462a803521e201841ff4af38446088480682c9163637446f686cd15e52c6e1118221201a0b243648d1715e700bc81388eb07b62afe04480611a3929ce1d484dd1a4d174e2e98fee93ab0af48ea43a99a1a088411183a913aa2fdc609900d180a0af48ea8fdb11ca088c110900d180a0af437849d59a1a0b244ea8c510de204e401782c911d60f6c003808903d2077c02f8da319d20f0c6ae49d59a1a0b24110821d044640344ea8c430d5a00cc37888e511d63f6c1ed8267262a0dec0eb81df03ca30ec61b8053212927564ea81390446088480682c9227200bc003808903d2077c02f8d4319ba0f0c69f49d5859246548ea43a9875234324bbc061099d0ea64ea82c922722754164897722820b2401a86ab222e12dc2f4857d1a220ea409c80070112075c539805f043a35e486c8cb494e729cc1d4c21d186e31b41d481a303ae07dc045805d187529ce10e800703ae077c53983c303460ea467f4a73878632b2523c221043a01440d049d592ee1aac5fb8c0f0076275415182bd0562) (ReplayFast.packedGroup 6 0x34ac29a8d06919b029c4c8801f004201fc69786a30d7613b21ddc2bb0db623346f28c551ac20eec67648cd8576304c01791cf1ada33d44668e1a982730ec62288cd18e11fc65378d2f0e6601fc10f87f0980f37948eb8c5494df26445378de5191e0aec62a90fd07b623ac15d86f094df29bc6978c07005e30cc2a2853b18d21ccc62c4c07814e016405a82bb239d2e4e27f902c94df32745378d2e95e30a741a24add8e6634ba523cd6d1aea43c46ae4991814e02d44c8807700fa016415d8add18c232746b68ce9148d2b7603b807b00fa016415d8add18fe31d461983bb805e0eec0444add80fa0aec56e87e511ba407c6834adda1fa31024c8c0a700ee01f403d82bb1aae32146c98c4919c643f41ddc7e511ba0eea21acd65064e324a15dcd2f054600dc21a82bb0a0a029c03e82a3006e0aec28280a7086a01d44c882c9193a3794537c5450a7638543998df8932300dc21a82a30576141405380751b0e32142a2853b1b3623d63998d8a85770aec6c982c31a810aee16482bb1a9900de01b8c008a0b013428248658d7612946a5825b0c66088431486210c5e088c02989bd0056352403c86cd19ba077c2df90f9111e401480584c90a3a13c23ebc7d710c921be0e2820a90c707d405845058d7a0c4c141403790c6341c0378037054634340538505182d218e01b8d11055a343201bc3fd006d19ce29090608bd7052c05345e1843a088c05390610e2e03ea01bc0370bc201bc0368cdf19c60ac467a45e1806e0a8c053850510c60f0c66e8ce3057a33d2282c313132109563078672806f00dc059c0110086029a01bc50510de141401b82a3016202cc0a5886303560884314862f0446096c1e2802b094e17ac7488255057a1782437c06f10c74cc46c988f51aad141615186bd05060c4c2824037806e0544282c0a700de141201bc4e503560a8c31486210c5e02c427484df00b201ac03785e310c616ac5378add0d7a0a0c18980371b92333c6f2886f1c0900de12b86cf056232146248d8f1b0e00dc65b4add8c5e18842d586290356178c56e8af1172621bc6a582ab1c092e4e6f282ab1a8d2bc66a282ab1b912b7666782ab196529be31786210b5618a40d585e31ad235846ae8cb510df16fc2c481db15b908fe11e823f10dd29960f287ea948f43f4825828a939b013c28f9060938310e4213821d044603f4080804d063126f6110822304b601f401549b78d6e0104823902e931b0b2c0ee808c92b71824278493f85521b3c8e5493b8cb2091249cc077131924de008812892671a9c15b86ec90574cb46e047f182ba049233bc07d2349178664e89cd1bf1141660f8d0c886b10d46ab82c91ad910d615782b71b250ea605a8427085e0ea453484950f92298a1d4c6290c4219da1c4c5db11dd0b5619490e92161031e3c085e0816b029c6868c41025e04e463c806b1801029e05383a901663434620812f018d029e1d480b309ca02d405680a71a1a10e4110842704460b540158259062e299449d42d581660ea426f84e5016a02b41518d0d0872109c10e89331882345c6958d1d0d560e2418b82d501aa24fa1c4c2a305a6341c1b4c06905210b566828c271a2d031e8978c78816b02cc1d48d0d0872109c05a825904b60c5c99889a9018e0bdc897825b188a10bc97c8c33064e26b2063c21d12e2096462180d5019a26dc2ae8936816b0ea405a8045005a34ac0598d0d018e310468b8cb113aa20b40be90af09d2349a063c0471a0902d669583a91a1a0884111802b016a0b1c15e82d501621a3406342d58aca02ca063cd051a220fbc14240b5816602d42b28938816b02cc1d4821f131608744b9855b137244bc067810b186502ce0638df90752141412d8c13018e316405a8d0d0166088411182d522b6324c09783690d7a011c142802b07120b1c1f88daa8713129c110821d043e25cc4c58939015613ac4ad8389137a17e40ea89c1035e33c21c4c57d02ee291c6634369818e31646868505016a0b548ad8c93025e1b7c150832307523bac15e89d5105621541b442d58752141412d8c13018e37043558c590c6618842968d0d08720884213822305460b541698dab062e353c775920f1fb623941c4802b094e24346ee43899dd636ac213821d086a011404f8cc707621fc41c48af1019e29ba063c3a90a0a096c6098d0d0442088c62080c705460b4c5c98c071b92353461bc509184f00ec17b86b7181f40bc7f09032980f18cc31486210c5e301c7e3915711121b343ed89d51a91301e6de8d450d9a29168b689d4818f303c28280b50e3a0ea412d8c130512031c6de853b180d031e11182210a0a096c063802b1a1a02d48ad8c41027a18cc31083a9182614b428481591289031e6078d0d018e141431986210752096c609852d016a456c620813d0872109c0238317148a3f1c44487db13aa31f429d8d46981f343406385050c6618841d4825b182614b4620813d087208842138223094e00ac0238317148a3f1c44487db13aa3412522c047043a365c52240c78a0a18cc31083a904b6304c29680b522b6343462084390442109c1118dc90a1200ec60784a70056011c02283171a9a333c17b86b7018d303e64e89cd8a76379205ac3a90a0a096c6098221043a02d415182d505a627346218c6118d2314462680410d5a43c44728fe91fb612dc13390290afa)) (q (ReplayFast.packedGroup 6 0x4d480046f38776084c0258011099e03a415d86f30112023402f805d03ae32d466f885703ca35a2379c3bb04260134025804f002e133c07482bb07b623ac37987db00be24fa3edc3db11d61f9c7f484a7057634bc6ae8a47196a1be436e9133204e35e436586b91afa1d1435146f39a8a47cc69f4213899e03a425383bb057634bc1108223137a084c27f85270fd21bcc3ed80890fce1f947f488dd132240b46a28d5d04b2233c015807714dd1f6e110822300b2017c01582591a7d1bce1dd84cf04261fa407484a7137a0aec3ed86f28fd334bc10e8223025604fc07d87f11fc226423edcd2f0a4e13fc15d87e707b63fa4475902d24023572109c0e9094e26f426783bb05760874111810320c20bc40958213010220b41ed86f38112017c6834213a0c204ac6978223043a040c18984a7137a0aec6a08d3f00be1b3c04487e507b6237447588cf0a6a409c10944cf81d2129c1dd807f057634bc10e8223005a00d401980310fb626f409f817d0a4e040c17883131a7e1bcc821821394de0c8c49c417d9a8a32fc35e850506260a1c1d282dc81d30eec03f8d2f0fd205f4074802d006a00cc01889050426153c26785271a2d133e10e822302060c4c6a28cb30d7613242cf84f0842701fc15d8d2f043a088c6038c1702060c4c7758d4519661aec26484e30b4e21946a98c2f207a43aa074c2bb1a5e087411180e9099e20a409580fd0ce603ec47882f1062622241098eea9053133c07482bb1a5e20a403080890fce3fa442988f189fe40b460348538576018404487e71fb634bc10e822302060bc418980810e663baa414c2bb1a5e08741118ddd0a4219cc0a68103191e0bc4189805b1a8e02244148080899f03a415d813f099e1f9c55f44cf827e0aec6978633043a18a4310862f04463fa47ed84cf1a2e40b427f810305e20c4c04088531a91133e09f854f00fe0aec6978633043a18a4310862f04461aec29384c9020613c42ce82f1062602046a48d5300c21b3435491bc81d334bc15d8011009e012c02680e911e213fc07584cf1fd240b46de8c071a8a04fc57940e9809a012c00882bb05e203a42678fdb01023412267c9cd0442087c3f3888d0112022c09981d71a3a1b3426785b51faa075463981d918e92736111821f00c2017c02d8d61191e0d0c08f48f1809a012c02782bb043a040409589cd0fce0224030805f00ba36f46618d471ac233b4355919f11e1273615d8b811fd20aec35588531986351c8cf9133222e369c6f8879b1bc1214e15d932e82fb0aec697821d0446361c030817d0fb602243f383db1fd23f6c47587f11322040c4299088932313fc293902d1b051fc615d8d2f05e20c4c0408d408fb70874111899082fb0184697821d044604ac0be802d006a03f42938d8282fb04ac15d8d2f043a088c0be80fd01f613fc29382f10626360c8168d411112084e3ed808082fb04ac36680c30576084c10e804f009a214c6c18d410fe204041788081104e20b4445817d099e40cc27b864f0aa646da3f8c04f1b061b3415d8d2f0a42362c8a490268fd30eec69787f1025627346c38d9b00c21fa40168bf68fd3366c33987e897ef1b3406182bb1a5e084c10e804f009a360c6a085391b16148408082f10102209c416888b02fa2fda4e6c12b1a5e18cc31486210c5e04cc09f89cd180a32946fe867300223f52602c6cd057634bc10e8c05180e4184080802d009e01341788d450d5a45e2602c6cd00c2030c15d8213006a43c447288e31fd2222c5fbc4cf0a8614fc8db49cd857634bc10e8ded1bba148433989cd020200b40268dbd05e2351c878900701011fc61dd82bb043a1fc412d8c0517ee37b43648c1f21e21aac47288eb1fd20f6c25b8089011a15f402e81d719da0f0c6d381e3218a330a60fc2bb1a5e08841118dbd094a013c015890500b2472a5fbc2bb1a5e0874111806101121f9c1ed8fdb11d6307c613890d1ba22fdc293808105e2040a613c6cd0576013c8138dd0983f0aec69785450a7243c45798c17009e01345c04c17980e08741118a6f01fa040c0a68c1386263baa603c5210a4e3702602c25b057634bc110821d044600b401a803317ee24142a28a6f00ea00ac2528b810626040c29085391b812416319821d0c52188431782231a9224146de4bf7843a088c6e889051aa129be10e82231916241463e4991805a2642466c14d1fa91fc61dd8439085e0d1c3f88d871b3615144668c84932300d40198d831a82241629383130205233610f87e9029a04923f8c7f1077634cc02f82bb1a5e087411190b111f20b5441a86ab05e20f6c044802d020614842938c051b811fc61dd82bb1a5e08741118d611aea2bcc69f8313009a040c29085391ac90eee15d80a7016a01644c88a6f00ea01cc1dd87f1119a31146b08cdf1aea00bc3668539011235943f283db111623ac87c8a4709c635a2466c2bb014e29bc03a83bb13221fc40398059016a1b3c466802f1892315461d8c1318d24c7448286a9189a1e5c63648cd814e016415d86cf016a47b404447f1814e016405a8d9318c235b470a802f17ed0eee69786f9014e29bc03980751322016405a8733077623343f88323057602d40538059132229bc03a8073180e305c6308c4518261b3429a874511ba31b44719136982f029c02c80b5057600bc04487e511ba029c537807500b2) (q (ReplayFast.packedGroup 6 0x4bc06c4c4988ba498a622c44b2489001e017800698870ad48f94c4188b64982579c2c315e530ee01f918482c708640b14c33889e4c22617c453045530ae02091ae984f01a49044c1f807e44ca60bc06d2425304e2289292981f117c9144c0b8c7e4902603c04d22fd3016158901e9197019c465487f843a21fa128c21f04a1300622c82348d2f1af434b428f8d7e0a3a4dec4a713791f4602a87d097f701548424bf790224c225c0cf83046e02dc7fb4add82ee2afe229822894df0a4c83f4a4782e2089a51dc77d0f0e4c02338c6390abe19c24e9c44306be12324e6c45f24e926de07692a2935b0a5c3968fd0932303bc96349798f060f5a4bac72f020924fe62f8c5d0c6906a60d482429273091490a81469213194c0d78242920b17bc7dd48f588f24872478c66509061ef2467c4f70c2d23360de847b07a52196219842304d60c6242bc347069602dc92a48538c8208da415c0cf045520a6240872f0f751fc632b87bd0f72118c38e8ffd04891fa63bf89088fb7120c33281050f7a1cac484409381da117c13584051f7e0b7c2198093013e0ec40c290588eeb09ac16f46f3890642ea34bc04d06260a1a339c5170a4618d2319c6b911ed18be01a86ab0fd61b343559089006a23944718fe9111612dc2f889768bd71b947f786630bc311ec12745358c9e15ac97385cc8a4300cc35687ea811f012c116808f0ee910d602f8534871f1aac44390cc865b1af4188828285773fa47ed9114851f014c79c40e98442088c07442698c021e92059c4bb09e5026e41b828e80b30164600809b016601ac2f540b3813602cc15d8d2f012a029c29080b30442088c05682690056129c3394269885e096c97c89ad1a0e31e41938d0c813734bc05985e101660e3c15d8d2f0c5218bc038806f01360264035806d0bc618cc05a832d20c210d429382691d2118ce2178439068a087c5308a3b14a2299c0d78ce319be0c9c63a42698446087407d82f120c213fc15d826907771adc1dd438f8c6613841c74435843a088c18980fa84d309a46de43bb8082303a1c7c059071e30021d4c6bb009e149c30484c8871f1a5c15d8d2f09ce13a41d4804307760e3c6f28d871ac236f40a59041191d0ea615d80a7012a026c1d443bb857634bc21c842f00860e3c056814b012a0d141dd8975086a362a34bcd2f0c6601bc27480a700860e3c2f586739a4225d468e463380b23002290c1510ce5133e02086b7205d0eee1108223135a26bc015438f843a088c07d871701f90cb60958673016909a66158dc08427008482a417d91121fb404640e984b2013401540599a560eec03f8d2f043a088c07484a7042601640168035006600c44de8c0702fa040c26b8c1280b3084c07483bb1a5e09a402c832d0c6634bc25389bd009e1ccc6e0432d877603a4109826900b2129c15d832d137a013c025804d1b061fa409581331faa322a196c3bb01d2084c134805905760884111832d201a135c7758dfd1b16359435683fe865b3574196805f1b06322c09980891b06302c26740599a5e301c15d801100b201f403b90610d2e04ac26b80891aba47bc6454269842603a41dd82bb1a5e087411184ad04d20e3c008805900ee1a5c29087330ce6040c09582f1062602244db8d411996133a34bcd8b0d2e35921c7c269042634bc1c786338e66359402f863305761b3c56e89d30d2f324c0998697119d18ce47a8d2e871f09a435584ad042603a425383bb05760e3c6ab8d8b00be18cc0258cb723fa13746c746339a5e148415d8221043a088c339802b020604ac12c82f1136e35021c7c32d18160e3c02d84cf0ba704cc04444cf8fca0f6c46e88eb0a6a291a1c7cc7f071e0ffe02f88f8865b041c7ea838f025605343648d6500be20aa134c21301d2129c1dd807d137a012c2e9812b1a1a04cc1348fd518e509a6134812b094e26f4026807d0d560aec099838f099e1b2447288eb207e3f6c1ed8589065a022c7ea83fe84d3129c4de804d009601f413486330de6362c0998c928de704ac15d8d2f043a148426e810105e21bcc02d813323fa363a379cc7d22f63262319ccb7026631ca2e9c3bb01d2129c4de804d00961aac10982bb1a5e1fc42e98cc721e21ccc66a45d3857603a425389bd0776012c02686ab0fe201f4109807f1a5e087431987e71fd23f6c47891170ba609a456e8eeb01020bc48ef45d3895a43c42e984dd1bf918ce25389bd0096013435587f100fa0224046805b03ca0ffc13484cfa1e20e3a1ffc05b07fe324a1c7c6330c5218843178ca5119a37f2109c0e907760aec26782130022013c025804d0de61f6c1c782690fd21aac37887f1802223944758fe91fb60f6c25b8089011a01740eb832d195a0f0c42b8bfa865b20a419647e99a8a32fc3568dd10d921bb447288eb1fb60f6c814808712f10e3e008804f0fb6013402584a7057634bc3f88d45197e322c356805b01121f9c1ed8fdb11d6099c376838f0d961b246ea8dd90fd237423f8c0110fb60134025854f094e01fc15d8d2f043a214c81684ff02b6040417888650fce0f6c7ed88eb010243c48138cb30d9644cc3f848658112016c63c485391123fa43f688e50112409c02d805d0d9631d41e88ca8905305e413347f19aa235546a987e98df21d1435c904e8fb7087c095813f026a416c64246f384260044379812b027e) (ReplayFast.packedGroup 6 0x1d943b088a71952246c5dc8841259d07c663986210c3e18742238cdf07961234439887510f221dc7cc8839096632c457182cd122a07c2167c26b10ca0ec2166c7a70bda32d20f8c61f0c423edc5dc836f0c822f9c31f8beb08ba187445387050e0e33741d8826103e209ac5bb41f1946e28cc04282cd059e0a2436786e911ca1ddc37f87a507b217b40d581f08dff15b43b28751147228d43b68789194a1d0c5f682e9083217c437f870099bb1904147822f1ce614347884cb18c261e9c3d287650ec232a45dc8a39146a329465882e90e010f2e3208be70c7e2fac22e861f0c3a28e451a8cdd15c6184c3d387a50eca1d846548bb906de1e246528bed05d215ac1e58701167e32c410b8653104a233a66fc4651f6e2ee266ec45d07ce2ddc135836f063608bc1d84c0b88ba302a66ac6530485333e22d826b10ca0ee2663c1950b5d0a5e14b82d8833718240cd8512995b09cc16f4c7386c20d641af8b7717722e6c13582e51f25144e25d85ae89131a8c652829f07a9121e3a9877687472f7c2238a39146a0e8c1f885130e0631cc304861317d62b8c656841708c61194244848717720dbc663879f0efa1e1c51d8c7f17ce2ddc042928517360344182883f108612cc7c581f315ba05c4587845d0769331e1b7861315c61c0c51c8a350f2a1d8445383d718fe24640d58b77096602140f84cad8c122fac3008bed0ad6184c5718703147228d46568b9b06be331c3cf8ccb07ce2ddc1b7877d14762f9c0688c7f17724b3c41d88431f323e2c4848add167e2c3c10f847b08ba0ecc35e8ca50f5a1bec21f4c7f85260b7416c84e90d7a31fa665c35f088e123443a87fb107a2b74587845d0e0628e451a836f14760ecc5f3826101a20c0a663c4470ea2229c48c891b123a22bc4208f8b0b262b740b88b0f08ba08e41b780c3076209841814cad947228d43878715195a32fe3cf8ca58efa3292656c45b0ad61c0c2238751114e246448e88af1f16164c56e8171161e08e41898fe298e731cc24484871ec13276068830498e7111c38187a7114e24747c5891b10821fe448c88af12263e643b38beb0ec21d943a887a5147228d46398b9b192632745dc92cf01a228ec5f34c9d947228d463fcc7d0e7931ce51c8a3508b61c3c38b86a317ce1b843c2882b17da2c3c2b58c9d0b26163c5dc8171095a0d6411c84eb09de030c2a7807f0291144e1d183f117be32b42898465090e2ee43be8ca9191e2e6c63987af1e2d144e1d183f117be32b43be8bdf088e0e8c1f88c7f0f4e184c5718cb51736144c1b78cbf04e60ecc362845d097a2c3c0808be7019e1c2473f4cc384e60b62639c44719261cfa289c4470f4e184c571860117da32d45cd835f0c122fac2b58cad0eda28e451a8ca917720b8c3c386a319861ebc69786ff0e6a153c2ad8be701a213dc1828513101721c442146ff8f5a0dbc2b5871d0dfe0434199880b10922cfc3fd847b15ba31cc21f4cc39926330c39a4cbf97be2e6c1af8b77010a0f9c39f84e91cad32d622d8cb516ee0d8404283e7091a21dc25981f302e24a0263fcbdf07e232b43ca87650ec22f7c63f8f04995b1e7c3d287510ece1d943b086130c022fac5718bed19522ee4232844719522ee463f8cbf16ee32d45cd82e319261cd438e810d06662124426884b0ff622b43f0887915ba4b442468b0f02e2078c22e8cad0471330e171871d0dfa04341998849115a24542c78c13095a2f9c2ad852a997f02141f3848d10e621dc7cc84b3121207c459f81ab196f0dbc8aa4cb584d61cfc27482de995328e451a8c9998fa1cda453c7510f610e8e5ef8447147228d42f683a3082e11942448bb907e21e9c3d287510eca1d843c38c7d0d461cdc387870d0e062e6c5f387b101a242321d1c5ed17be111c1d184070f4e1e943a887650ec232646548bb9114e1c0c3d8891b123a21047c58cb317360b8c18292df01862c3c0c6845d047132ce51c8a350e1e32963c386a2914f32a45dc8407193217b43d3876717d61d843b287510f4a111c6528b9b0f12229a652cca50e6a324e2a7855b19253296171871d021a0ccc42487fb1949229e4538bec9963116c51c8a350db61a8c1b787ad05d20f2c7858b3e914f116c2b58407193228e451a836f0f0e1a8c3d682e907962cfc10b88a70212194c1228701103a13d43ff48a785d21c74086864f114d32b606181408797087c1e588cc914f3b3439f831d17ce153c06184f70a9605143fe88a69953101c2f687a70ec21d943a887a5088e28e451a8c7d0e6e1c0c3d88913123a3e647c58ca90f122fb2654cc9d1736329696f8fb3161d328622e8f82993b28d451c8c7d0e1e0b9435186e306920d1c327810708fe091459f4c9986c20d7c5bb8b9b015e1dd2649cbe701a21c2427b922a874717b41d183f10f4d323e22d827919170b9418c4c7388ba2c3a1d1cae30bda2f7c223876717d617c45f68c7310ea1fec56e8b0f074631d2642c0d125e131fe51c8a3506b21cdc5dc8c7d8e521cb43514c7398e631d63c487a498e70f7c202848d06c22dda638c46b203531b6025920698d326dc93349338d9e24ca630c21d25ed034e22792fe807300e40694c5d857a480a62cc04123013156009908e920b191c48245eb80fa17aa418c6a910611e4e23e8792984711346114c518aa24a1a626c653261d021e018808681b3))))) (q (q (q (ReplayFast.packedGroup 6 0xaca87ec91f0f6143a612780731f41418622d819701e608c2812c0b1203e0114118501f808602c26e8cd0d18220b1c6104d0d981a36041658d9499e34094838831c98f310cc18b42b3a096343422d82b30532123c5d58a0b141e04ac6e88b3319e2042463c90609ba3116c825848f1416283c10f90609a1b0acc22d848f1756283c0958b6306ae343c686836f087e37441eb86e3054201d49708e9302122cca6e8cefd06de01e478382c105963b9471e82772312407a159c45b091e2eac6e0845b091e283c0958b6306ae343c77e8d0d1dea0acc1b783d31c7a01b480f81b71ba1436e3718075054143666178f8502810cd619a8820a193432415a82b31c8d432677c82cb1c75431e229923304510e761ce843ea18b01ac885501f88b601b480f80b09c0b114c38187170f6238145e8501f84ee407a85dc45b04ee065c1d8433590960cd2857c36f0f060f52850c12b1f6e368c1118059016a00ac38180f71381374622d843f1ba2064482c4809915a2022847c29f068d423623a848e9adb19946b64d41991e1ca43968c7d0f563502842c01b01f941861b78c4108b637943b09060a0ff01141db50619bd21a8c652829b07a941560e6927ca09712146fc50478bda07ca647c715191d40f64b483e7138940d607983169f7717c47dd43358e4a0cd2814c78903a20f5a811c1ab049d1f3e3e790c8866b043419a500786de37947db87ab200d407e02283b0a037456c1ea500b86f6402609581f0a00f0dbc7db84790f5a1222802c70d235940063b6871d0f6d3f9e061826b06353f8630987a69fab09ac7e0c71706351f6e08287270fb53ed60858dcc9f2743444154f45819a39c279fd0d117013ce613883b09e2f11144154f1180d601cc1044e7f85260f5272bc1c309a6179a713c91b1825387e4398f991701386e2338b809c2b04ac14b4e1184be3512705c61924fd381648e8f8b105537f63e28bb89bf337146f8c37b02561f140f84ded8f1218143d24de98f5a0ba421f4de588b609e46f0c7650765337e32c8cde9bbb21ec0a34dd983764472697c0f91a5d375624181072275374622d843f076209dc82c4dcd9f822082421c1450fc31f844214dc9836a49c26e2c12b06f636f63d982969997332c6de4dc184d60b626dec12b1b3536d62fe8571214136ae23582449b4f45a45e84da384420dc47da4d4b823a352a3a1c10908d61d0a6cdc1251d25365e03a81229b274b3c6c7c8411029362e08386f29b0f156c8ae4d83a0e23446008906e852f07c414b8d11042535f67d080b7197d0c7e22d871504f20c7a6bcc079054135d63328fac9ae3190c31a4d6d887e3e8405e8cbe9ad306140cb802a842711f41b785df0b461e0c6a187a522421c9c39588f107aa0f5c3098213209e00a40ea4d658c7a32726b0c4bb0a5d324e3848c929abb11942338b249aaf13ec65f4d5590e6354e7cc8f0a9aa3030c6174d4f8f0623c26a6c4bd1951345e21984250872345a6a5c11b005535260c0802a86e70dcc3a747d78fae307a6a3c3b3076a014414145df86e61d842ef4d4586e200aa6a1c7650f3d350622d8fb51f8a0dcc3514d3f8c121e9a699cf0b08d64a7a438c35305c6114438480d11466210c4388c7e9a5f190411c4d2b8e5e1cf2693c18500553486654801100923fbc2784d1d86c20d7c5a3487b8fc221ea68bcfc51e8a10fa688c3f1052d341e1ac835f16f93416026908099f708dc7c1804b20dd33d68118e711e0604c47494cf1a04a41c47df4ced827639c2674c373087d338e25284a709d5337e084824499bb10fc7e282e90d45332e086810b164932fe1278fa100e6048a65acf9b091932ce02784c899630d841ac8b50995313cc88c84ea993b12ec2954b818216195c12249f58c1616ba1cdc39b087d248e0d581ea852f0a5c0f843cb8c7e2e02166c293015e0b7214bcbc1052e0b345e08ba106b2248a166c70313ea27e416683cb105220743bc877f112e4a149808b83178a324e0688c7f8aa64a1a639c613015e13ca519c70919390a5e5e082970746248e5d0878311e204940868e9290cb03440a2483b85d246b2289c6090a2520e630592bc8e87194c12246fb88ce0912310c45f01f20c721e5c72f090225d43df8b290c8a042c12243a38e5e1cda166c46508ce2e844ba8b28852f0d6439b872f174107c65e583a30c42187c5ef8447147228d41f881f10e060a5c5cd835f059a1e9c3cf86090c2618045f58ae317da0f2c66583e716ee0dbc51d877d18fe2f9c3218bb901a211741718305076620ec35e8f99194a242437d8b3f0dff11ec21f43cb8f4e18243cf8a39146a11945dc836f14761df463f864308ba0ed41d9819725410b3630f8621052e2e6c38184470ea21d944538c93123a3e2c96f8b0f0c821c6c37c873c852f28e451a870f0e2a337c65f87150e06111c51c8a350ec2229c942891f10fa0a5c24682cd15c6184c65987a4859b0f9c5bb826b05360b6214bc36106b22ddc5dc826b052d07c61d18bdf07e218640f882cd0dfe1e9c30483ca8dff2c3c5cd92df101e211c5ef8c73088e1d443b28761192632a439a8bb90e3a11941718333020e04244918b3e859b0e8c5ef83f10c42187c2238cdf0dfe1e9c166861315c51bfe5ef83a307e207c43b383cb9d9a190a0f8c64108ba2f9c0f88b9b0e1203441e5836f076a08bc73f43cb888e) (ReplayFast.packedGroup 6 0x115c24a5255835e07ba922c3fb07a9483e16c920f05b949060858c4ca467194c5f6522982ea3ad2913c42307ad487623d91e287070e0c17f5213a42623d290ac7511b893e5e23887831f2d484e2198a6e9a4f349c409513f909244fa824c04b209146961ba8a6e867b0cf48d2448f868e1094247520f808e4b22198c3d505120cc2906c41906fa0bfa86dc07f0285411e03f9046919b4bac0de90db119948263a8879ea40711bc5c051fd862e1af48fe43c987920d1282fc3770ebe417a8fec047050947b63c481c521c219dc88c4d618ab635828d0cff10c5640628bac17b255d45563b187a6a1fb112c0bd8228a1b301140cf500b80aa45d27a2c06b02453cfe00a801d016138563b186a29bf3114c87e8c2e9be30c7418c804d232d351e02890209a23013402583b0946b04d471e4a0b876a01441d9493b86960d1c03a905a85db009400c80fa856711bc49d429785d6344409041a987e206a20f8c63d0a6618ac2d841a983e206a44ba82b303e20dbc0d4847f043e0a5c22e90cf1c2a37e43c8920315ae351c8fe8b63052628d41ea4297852e0ace9018df0852f07c490181a91c2a2c1496f88151136324c5e88a0b141e37e41b7847f05660a5c14983d5146a28ec17687292359385690182b322a937e61b7920303e206a41598fad25d606f44668df90c32041c53785eb17163ecc8f690d91609351e5078a0b10fe2f4267fc61309e5312670f848c852f2b5c70a8b6283530fc40f8928f189248940d482971e8a2cfa14bc1f108f20dbc14983d5052e087422e90cf146b28d48eb8cc319490a5e15981f108f245541b7837b025647e467f8296835348940f8847906de0acc8058f3f1e8a07c41b7847908ba08748678c0b20160acc237865908f20dbc8fc8a3523ae1f148e58bd71a8e350c3d3876d0f1217b40d48bda9e7f3cfc7a2c7c516653cfe8aa91f919ff1f1432c846f160a4b7c4078f991212090c5ed81ab19fd385604291ed02563bf471e83e723423d145824c49a44a37e4599837b18921ecc70a4c499bf2282c50781f108f20dbc79f8b05043a117462490cf23953cfe6fc8bdf08de0acc5c58f3f25bd481e8d08e3ca40707c422a9056a3ff0bac07190aca3fb03446498553113e1ff497851f995ae47be3e28ae2a3db34748f38b8a9f3b0d1c1a482eb1f393fc625d8ff08f2307343c851e786ba2d8a8efc19704fb09f41db51d7941e1f1451c4a3594161f1451a51d584ba096c1a350d9819a436447d807f0a9e473630984f0a3970dbc3b287610911433e3d690ce8bf315c42fc91c98c7a12ec2d451c58a9e1ce28dfc1cd038e00aa674c7ab19d146ee025804d076d07c61f881f0a36f391c71d82ab1c7146ce0088122a35f0aec47251a9802602c28d2c0bd2391468680f8043003603ea8cfc7c5167d46563818ecc9e7311740cb8f38a2db0cbc0d5828907a506a62b581af035140a640f8d27896607ba43fcc0b08ba0874320916910fe31546938ca09f4b05c49684d6d88f640a2665c55b0a611c8623e929883e307c4390812b1996087422e87a909060dbc6b64da787621b041da4ccb892e0acc6838cca83e3125c1bd812b03e2369c8b687c508da0acc24b8d0717160b8c086865522f23e926d3c497201645b439082b3092e341c8aa87511b4e1d4417191330f8a11b4605875108ba2b5c5e88bd70c8204347c181710caa44fc7d288490eda22b4968826917b5422e228830521161ec282ac47b20a91bfe1b786fea3131e243cf516d892e45b28bcc76d0f3d341e68391791755369e39082b31bf22eac5c5917905c644cc6d348658aa621926a0c6530be235028c2c6551f4946060688709060507ae40f84b303d545fe49587b69f9331242158fc88e6b156c39a517b85c644ca8bcc35906a62e2a6c7cd8f06093e7e14483d49b8b17ec7cf4dbd80d602c2390c7210256125c1bd8dbd160a1f145874721892e371439050098666209e38e85a28e43125c159915522da45e41bd9009019a113c1bd92df08da0b8c1a9880f102a211c3fc884106660cbc0a0830505fe1c8402f82a90d6600cc13391eb104d45e624b810d22db37f45d55155971645263e28b9aa28f0b8c89fc46d021a4aca89dc813096607b2899c4511826422c519512f88ea3f227aac2c11ea943f640c90fca23b0dbc88590dba1b60f5a249c47709251eee39587baa00b1c9c80250c98c5a187c2d54f15901e11b47cc8cde9def432471f8ef7056e3c52850c553210b04340a2504b9f0a05227a3d22703e53cd680f80432109393e7278f4724de396a727ce4f056e0b0c79a5035888a3f2e0bb82289f7f01ac03783449ca704246cd4cb199622d8c1ab8baa9c9f393c1558e529c0b05dc968433588b609dc81a42b3856611e419a4d358c4a03840604c4188a620aa19ac2b308fa0acc69a83c108b60acc215833504d60ec42168fbf00960c6462087511a6a412c9128a0b141e3814582818501c200ac03782de866b34d4144904b244a2f7c5d582b308c62d8c1ab847b16660cd466f4d3587e2412c9128dc117562d8c1ab8efd1dea0ad478343738aee1dec3b08372856734d48258fcb1416283c159829d053e323c8504d418ad606a269ad04b1f960acc7e88a0b141e323c6a08c7d00b21d843d78d34a14342843d587ad0d45446630285e69f97100c7e582b2a2170dbc1e942b387e2)) (q (ReplayFast.packedGroup 6 0x35bc1458cf7233a385c369832905194676041929085171eb43d48065233a42c4363828b270a385a16bc2d705a610c421b83d305460b4c37888e51fd24e3c367939326fd4e3e151938911ba4e3c87f82d31a114e4e21b843105a60b5c1ea84a70f5a18c421e86270c3e096437084e10e964e1c6b584df0d7a1b046af8d671ae61abc6bd538fa71e020c1698d1f00d234229c8cd6700d2377a948c2d709c2129c3d687ab04b21b7494886a2a71f10dc21882d305ae0f529c6c6dd0e614e2e0fa9076a7130a8c47186f11a594e1e3d687ab04b2129436186a28d5f1abc2c3850709614e1619187309f133e246ad91f31b493e2625387ad0f5609647c486a30d8e1b7481390151ba54e0e71090f11b9d3e2635e86c127021b3c7c48d7aa70323bc89b8e22a6ff1b343678d62a6fb23746028d770a8a358a63dcd091a1e301463d537b9ad636446028c9aa05f1aac3548dd6864f0be4817406380c60ac4193809aa6f342e487c53778806415a9bac45904611dce2de86d50ee5448e31e91230b61026e367809a9dc746dc16182b71dc545fe32c846d1e161c94411917e879310cc1e4537388ee1ef29b8c0ef0a5d43b601782af21d922ee02f82af0111174645d85d0a0a71b6482946d18a1a00ec368536f8c5618742d4536d8c7a16a29b5c06f0541490e2299242a6d3229433753678c8e4b449b2d1050cdd4d462058fe0a66f004c00880a526a14bf655f90d104854ace62290d112114abe1318eeaa48f043c7fe50af88de091a7e4c3f1215d10062008fc8a34b10347f04dc187e2084a202c4051b8120e631f8838859b0fe41664521858614820cdc76703354106158904098ab087462a508d87f246926e4c459211910e60c18dc886f30de49594427887201643818427063908fe10b823e90af475442b515988de491a7b7c07322b12fde2278bf69ccf08849574e6188420f5a728c1811ca12cf6325864d0c8e2cf2264c6bf099138b623389089b5704246d540fb8036004407d4e2b8dca1a8a097d337025e38b409c8e668263149c09843a1874238ac716813f1d3139667308f6f1cb20b2c7b046c58eca09e4362518b86a62e328a8c05f21513bd6011801501fd393e2868e7882d305a40d0439b9c9e0e6c6ca8c0d1a1b0adc6ac42c5858a343205ec0bd087d06262ba81889ba338f478382b71de91bfe10f86fe858b374416282c91b613de66b48f829ccb1af438d4e518af23942730ce61058a0b1c7324e619cc20b247bc4f5b960e2f4c0678a929e9f3d3c56985f317a93d3e2fa85ef15a92d06227835b17ed2c5e5a08b169c23117470883b5076609646b44f3b8c8214aa075c0eb005506261b881888d3b1a3c34e871a9cab1af49084e5186e2462a3f9c6870fe538ae1d08133026e390a6a4d2fd0e35047e0098011023d337622d8cdc9a8b22b42c74cb38096352251ac10302b904d62358ba482631aec659412f826604bc715412d946a04c473c812d1c8504c609881351c5533b640d8242946b3a64733813b1c590e867498a351e050e6e1d0839a96f31ea41b7915094c7298c5bc82ab058639525bcce51056e3cea531cf4f1cca0aa47ad4a5394a6298a5a0cb411cf204e47214b41827a04fc7154b179e0633b471e4ab180e601d48854a5f86a62ea252aca5514bd29c67e28d45087d298e58c8b2306a6295a52fca5f14e2298c5a14a5f96f22d2c1ae8a7a94ab2d0452f485381de214a529ca55162e0d645294a5586a20d7c52a4a63869e0d4c5314a6d8c3605ba530c35906c22ac252fca5f14da0d6c5304b4186be0d641b08b40a6c7191c2e5522b8e1211449154a5f86a20d5452f4a7186ae0d3c53853618c7e303a9afc3fd01524d0a9aec01d0022069a70ac75f1c294d6e2348467167d4d6621087bca6af0c740289264a6ab068c75a53538fa24a6c84b852ea6a318347fa8210a69f070414e83d8a69b387c4e9534b8d721e7a9a4c45921c54d1e22c9064a68b063c11c534385360b729a0c3fb0526447c47a533f8d7a0a1a99ec3cd087d4816011837524094cee31f85aaa67303cc0c58230a35301ac8d48120a66f39c471e812d1d2546ce00991b2a66b004c0088120a667011c05853318046007408f532f8f060cbc1eb81ab048d4c3e32a810d261d48e62259238a65b098c5b1532b842a085c57353298ad61ffa993c10725d54c9635c876aa63319040c59318a34b06dc8d253218086081a697c45f1a5d337e2368cdea63f115c925529382ea4a4a0f5c1eb04854c6e1318ee4a63303d411953178882110c5c14a6f86ea29ba98ac77b0f0a4a123a5c6e10e95107e1b5841e9aaf18946ab531382f24b4293ec68724f94c4617184490f993d0e22c8f428c431c5c310530f8e4a49d2985c44d0f6142de34990b694df0fec5374f9f8026008c0d24385907a1f341c28300865f207441087cd10960dac7cf832ea61305d475b4f939f262e0297fc71d25794be6137831aa5ef09bc16c52f38046007409151758096067a7eec44b21fa3f748ba52e7901e3e6490152d586ee0f5295ec29308f23f42959c57b0e9d4abe3d58379087d4a7e011801501f902ce30480b2a5331c0c453529382f22c2a943c01109910e5e1cb8261063149fe12c825b05b149f63448730866310641b58330a4eb13dc2a9854aa4df09b407b831aa4cf010c07e526386ea0f5a930c475092b) (q (ReplayFast.packedGroup 6 0xb2465c44af8f36372c2748c151bae15940be87a90f5e373c282873318a636146e9813905921ed4535448b910e307a10dc6ab0d7a0f0c10d8c2d1c4635ec8698fd71265086e35587410dd223947f4938f096e12c43f58c24801f003c6944219992a2d92007cd2d0916003c27482c4801f1b5481388e30a9e127c0be87a918b6271c2ad85630c0218245b58b7716ea2dc425784f70c92170c266866f11a221b410c821b001d316e0be842908621ea42b1909d09223252245c76d02fa10a42188dcb1b8e369462f8c5b092236142458563192b1f0c5b14c5b9b96369462f817d18b61e7c8ed8cc098bf0b1c6c24c5b8f5213a43098c1503c62aea5f9c0471b8e1aac36a861f0c5a12642d48e0f0dd223944718fe91116307c4658ccd19e60e949c5498d80d236540be850518c622243f690ed09d23082477c0512361224e71291db19ad220e66991db1c4512e621d8429097119f60be86310c3e14b4282852a8973054418e43658a72329a16ac2590d8636846b7817d0fa2365415782d4851736846ac4275a3d6238a0bed16b0cfa0d9425c889321ae0a8c12c8da10d7a1b041378275051605f21e7c05d03ba471a145cd2d025600d4318861f051604e409983cf0a56316c8378c94879f137469b80350de223947f4902d219a13fc62f906f19350a2e6cf8d8d09ba1bc46c8888311c905f612c90d71b4209cc13a86c10cfa0d9425c889305a20a8c30f862d02fa36546c08d8d131a13742d488ee82fb096486b8da104e609d413786c100fa1b9433e836511260b4414582a302fa34b44c68ce700ba0f3c378498d8de223ac1ed898d19b505f60be9290917f3f5c60f417d8c3e18b426e85a911de00d46d88e191c0e22fc0be85e891df00d44778db91b5e45042f448efa3a222fe0eb907723f519f668c836586ca435c12c8e2a8973224c1b290d705a20a8c12c84b90d8236846d48de71b1204fc45f8dbf0cfa1bc245fc25921ae12e43608da106ca22fc6f58de711260a8c3d688ef09fe142438d831318ad23be3558035228240ca45fd0d704b212e43608da10a9e0a2c276889321ae0d9412c84b90d8236846c4813f1bce0b446d482a3270e1b1c477867d91d60f6c4c6808d19de075c0f481e31bc633142ce88be8973224c86b82d105160a8c12c867d17e645ac3728da1270e1a948f284b90dda23944758fe907b641e46d28d8519d604fc4c644b99b2a372c67b813f006a141c02e84b8a3cb01f437291e50a9e13ca948d1e509e545ae1b28d1ea0f300d48a94bf386ca435c12c8bf31c571b0c6d08d1e97e72fcc33e889321ae0b441518e2b0d7a09d41398db31b9e36647119381027e23944758fe907b64e3c60f898d011a15f4669929119f138ae5f9867d11260d9486b82a30f5a09646d08df31b7e44dc01a915711ca315c7f4902d09fe4e346f54da18f5a1eac2538e2a97e70d9486b87ad0f5609646f38e13094e1b946d0467d91260d9486b82d10f5a1eac12c86c7270e19f45f98de71c26129c6d0c6bd0d452fce15190d705a20d9444986c7270e0a2c12c867d0a9e1eb43d586cb17e604fc60186bd0d46129c2764c039b663cbc37888eb07b626341e88cf897e70d943d68631087a189c30f82591b1236846cc84a70d7a1d2a33ec2a30cfa36946e58d850d9604fc6ed86f111d60f6c4c683d119d519f6363867d006a141c81988891fd21fb447286f11b6236546f3813f00fa02340f481dd1c0e479467b48938516300a1b2c28b06ca300a3f5c70500061dda1b2cd2d21ae0d9414d938686cb018486b82d105462fcc1b28d811b4a36e4449827104d624341e7c03511ca23ac7f483db205a022427f812b027204cc627906f19110d965f986cd05460f3c01a862f0fd62fd41b281e320f11fae35580350546224c1d787eb0c5e00d436681e317e241e648688e511c63fa4445938f205a25dc2b5859309ee193c8cc48938d821eac3b5857d121a3f5c9c743cf97e6375c1e781d703d2078c0ee8dc7198233ac2d088be879f2fcc6eb8d850d9a01841518893079e25da449c89311221fb4475808b000e23bc0188c531b9e3304689c3af0d2d0f3e5f98dd721ae01841518d1319d60f446ed83cf1b8e41e462986f111d60f6c045803119820ebc8b55079a272001a689c5bf1196371c3ca8dda97e7346415190d705a241e43668061006a4e3c816858121d6238c475888b07b625dc8e38d1321ae0b440ee8bf309ee193c3a888c50fba45e47dd50798d5241e28e0c0512381435e684828b1806435c46e9388a71f1aac869538d86261c6a9c2c7ad0f524e328afc6ab0f560e9c360876b0afa12dc7eb91f48bb71bb42ed88baa1af0a8c69686cf00be43fa67ec88b194e31ac27184d7029a02dc7068def22be43e40398cfca0db35bc02f8d951c2e42c441a83db21da318c02688910da6096425284e309ae381c6f3854521f2327c67b90d700e600bc0188c6320da334286bcd6f00be365421d8431068e385c8588545106a327c1ed807321da022486b8c6285ab0bc49c3805f1b2a1b7470b84d71bf604fc16a529183ae41da8fdc1e903c633328cec02f006230e2865d16111c5309e367913690a3381c7f490cc86cb1aac8fd42d786ca214442a88dd11ce309c37586a91af50a2e16b90cb0516379a865c2d705464e2446e82d3219635ba145c2d305ae3654151938911ba) (ReplayFast.packedGroup 6 0x43bc6ce4363894e05f43d68631087a189c30f825906c6366428286bd189636843a5803b1ab213743ce915f0f490d8e4728fe902fa0d8c710850518d600ec26e8e0d222e17a444946b582fa38246129117071e220a1b1c6c9094e1eb431887ab087a189c30f825906c61b843a592850d82388c26f8c25071e19fe26e8e0886c7239c42a82f102fa10ec21887a90d6a0d1c33f8d7f06522d4c3e283628d6b129c0be843b0f5610a431384310c5a096433b86e500fa3684942827b1fde0c7442b84dd0396179233fc43b08620d1c0be8d090f520ca43da8b528ab31e6c40344af8f5a3992093c6ab183e1f5c7f4867f2289019e1638d8c801f2164257817d001e141c2848067118e384a033c88f095e003c284817d0ab2019c282888080cf223c257800f0a121dca007c88f02fa049c007850518c614ec2ac8c34801f049c4478067001e132c0be88851b2a318c29d8c9f22b635bc15782ad18421ad46d84885911e049c3b9c0670ab214ec3668ca3127e321c1638c89078a0f0c6558c77229e232a2acc067001e132c0be915b0ab21dcc6ac82c9058e302435a8d5a8ee7019c00784cb02fa0adc15882b5181a360435ac06b02961dcc999455998960ac46234127824e12bc29d803b111e05f435e88bf1b2a04f42ac8c9f22b635ba2acc4af00ce003c33e817d0c3e1ea431682af055a30846d8849911de1ad470c85b119a240cc2c6888517c622a43e18558927f327c64382b11901223e257817d0a72223c710850518d6385c45fc6cd2269223e381800f0e7112be2578dca8ee7081427544af801e370c033817d0a7214ec6e98c8d22b61dca033cd1900ce1c0c093c00f0e7d019e033800f02fa10a421887a9024e37ec366903f0b1216346fb8e010f3612ba446ce090a0a24fa093c12700ce003c33e8609111a223c45f8e13138f05f4463c50518c522fe0be850916ce163470c488f80ce223465d890d117e221a446c79b07d305f421484310f5212ba033c17d07d2476c316861f00ce18242d4488782fa388c2828c6e8d6b1aac35a8e1890cf1c147c8406780ce21660078d228ddf00ec42c44af8922183c10c406787d2019c43342038a723882100c53918d5019e2838509040605f48ed8051001e132c27584ed040212bc377902103423cfc4438c6f18c630f435a8067052214e44408c4722b631aa443c17d0a0a052c29d8ca28ddf1424283817d00a21bbc058806b1102141469848818a7630d2377c17d23b6014430f86ef0d1a303c14144af80a205f430f921f034606946078f3e840705f400784cb11de0e9435e921f18ce13ac2768203095e03b40d14867824e003c33e87a902fa2dac30787c316d11bbe214861f012a384406d82368c5f15ac8cc92d0824f003c093448b99a6141461c43e9801e33240be8cd1197630e4282873e824f132c275400f82fa1eac00785ed024e34b4366848b0d82476c864876b06f60e9c68c862f204e237c47188e9197a2ff44458867008e1b3487c8caf00da159405881d707d1122e69686cd024e003c2f684cb0c3e18b42d4902f110e375c37788e311ba222c87c8ceb1102162c660848b09dd22066eb85ed0c5a187c2d4817d085210dc27780470916330444688811b4922361e19171029e31ea443c00f0bda18b430f85a91a5a1b3409384cb02fa221c27780470972223487588e511c6237c7f4888b0bd243e401d8caf187205448b8488d8d9a2232443c887001d223646f8cd8910f17b43d34881876a0e345ab4127801e17b4265812709dd201e1d390c90ed50c8661282c91b31049e0be812723b612646968807064232f41638cb8900f049c24c88071a590c860078d2d0d9a0c82093c1271a59122e036804702fa10a430f81f5266640840a88236824f003c2f6862d0c3e16a4366902f024e375c44090f91a02122c1e18d7b0562367a245c127091522064468fe91876336425c848b891636e225cc17d11de0e9425786bd0972487a093d02f0d9a003c9bc81271102221c6ad82c71ab1221e15a82b11b0122064408ce105623392440c04702fa15948b847739abe0ac46c24127801e40bc366806f1102049c87c888f118e221c2c38ddb0e821dca443c04702fa271c2fb4127801e40bc440806f008e05f444383c31a0633ac2c38127138f075c4c6c5650161049e2de812702c1221e00785ed205e1e8c440c6cd001e0f141e8888121f2339c1638ce491031b3485c480798be36923f5c1e10bed003e69484e9001e0b14307800f0fd5086684e82188fd705f421484310f521b5684e849104311a96450930e89170b1c6cf400f801e34f43cc84cb1c0e1b346e38e070d5605f430f862d0aca13bc24c85a91c1e12bc2458ccc895f011c1d281ff04373cfc0d2400f8996003c10d8e0717e613ba10dc00f0daa127c0be879b09d212bc3528c21185a1aac37488e511c63fa44458c1f11962ff45ff88ef040647042be821a8d4b003c25786d502fa1fac47782030d4a34b437488e511c63fa444590d3119615f48e08cda8fd7003c257879b0ac61fac70c8cd1183e220444588cb19ee1ebc709898d078635ba3f5c03500c21e6c1ef86d50a9e05f435586e911ca238c4758fe911160f6c8699033119625dc27b85c70b861fac8e38089110e307c5f8886d100e07ba443cbf519b221b40bc88d10cde06a45ac47eb85921fac60f8d9e8fd7)))) (q (q (ReplayFast.packedGroup 6 0x402a0a7c703029e0caa1cdcc63188e4544627432b8a9e00149c3800f00fe153c278428b83d21b5a13ac8ef0b5906ce03f843b087a10c416282c90735053e00287030c123b348e9412792b6474a016c5391c2d003e36e8738800b00142a7814f00fe049c00786e500fa3fbc30084f2801f003c093814f000a00b435381b31b0a357c02f86d511f20c8c9c28dd283670014007814f005a41e47f488e512663422016cdcb1b2a35bc01a86b10a0e04fc0169032801f053c00281b31b9e384c01a86ab001e35cc6cc815f856e1b3c09f85da801f06cc12c87ab0f5a049c253800f1c421b7435186c11c46053c6e780351c2600140be915b02be3664651813f00b602243f383db1fd223ac86688311c123cbc3cc8c02801f003c0d9c1b3024e129c0a780050a9e19f40be87ab04b2141435e84af250a368436e82750a12318c6358c4b188e1aac1ff427584b2049c35e8da1029e372c13a8d851abe017c47041b3824e00142a7867d02fa10ec21882590366373c13a86bd0e3a36846c2815f068e357c1948b4c8367049c253814f000a153c33e87ab04b200d40d98e130d7a12bc94289c71b42365436386dd1ade385c19483628367053c01a807f024e00142a784f30d5640b44448fe90fda23940af81b321de0caa0d9c6ab02be06cc8fa8d728367057c093814f04b236843608e2310623cbc3cc83d1079e36ca0afc15f024e053c12c8d951b320adc35e828a82bf049c253814f000a153c33e87ab04b20b241578e131ade12bc3729284829f049c002817d04b2057c0d9814f184a305428286bd06562fe46d08c0d0d923194604414f829e09d4698832b894e00140be87ad0f56096428286bd1b421a8c36386dd18d636746328d7684eb129c3d687ab04b2373c6e986bd0dba1a8a0a7c0050a9e19f40be8259029e373c28286bd095e314c6d08d8505e2357c158813d0652410a0a7c6c9000a05f435584e10dd223947f48fc704ea445c0a7888723b6122a13ac17d0c62189c30f862d1119053e36480050d561ba44728fe91f8e01c402384a70a9e19f40be82590bd200040a785050d7a36846259131188d053e214861f18ce053c29e8ca28367057c25380050a9e19f40be87ad08761eac218861f0c5a09647098dcb1842141435e8c631b421a8c6ca85091ade1b7409e8e17068e0ca453e8b4d09c2134405582ad1c0e2ec45648db10be212e42d48bae81af035c357415f8e0600142a7873e829f052c05b9063016200ac0bf8f8281af3fa4472914a801f1c748e28005801e348c06b80050fae379a002c0d7001e379c06b814f1c2e372c01a8d23000a1ac4253817d087610c412c8d950da2318c0268275065619dc372807d1b420d2c42b8fef0d82053482d815f0b6a072c26e8e19047633dc703805d0366200c866432b9b62365470b8d6f0da60ca448384dd03d2381a13acd2301ae09d46ca814f1c2e372c25c832b1c3235bc02f90b11066137442842759b2a01fc16282af065635ba0a7c0d71a46001425387ad0f56096436e86a30d821ebc70c40d79a460014007817d0f5a10a421887a90d4e053c06b8dbf1ba6137c36e8c150e6236142b183230592086436a84910656357a06bc14f1a4609d406b438f80da218a06bc00f01ae347c0be87ad0f56096425384df18521b7435182c50d8213742b1838e81af05f425c80d709be303419585630cfe13741c7cc2d0c3e1ea431685a9183a161c3b940d7800a1a9c0078c1901ae3fa447286e90d964dfc1e28df484eb348c002800f04ea0e3c25c87af1be50e3e007807f1b520b2c1f484ee84eb053c69180050d4e156425c87ef1c4a0e3c6bb86cf056e017c13a8932871f0f1471486cb071e137470646d5856e1b523f7c7ad0f521b74398832306561fbc1648d0c8fdf342436ac05f01351566691807f058a05f421484310f52158c36a44b982fa1eac36091db0ab10cae313862d0dca01f41e183c51fde13742f2432186460ca433b8c08829f348c00287030e3a1cda093c00f1a3d035e0078dbf0c3e18b424c8df3183e331425c84e90b510016007817d064236fc6f586bd1b12379c0028c19008e0a141bd80d7058e36a424c83a51be6049c66240d782fa141462b8de71b121ccc6f780051832395417886bd008e0a1421484310f5243c4473885506563244035814f0162158c9548218800b05f42828c571bce36241648139000a43c43998dee805b411445d40058d5605f42828c57007623944758fe90fde0f6c01684b7000e0224178857d03ae001402e80d719de08940bb8d4719890c860be87ad0f56096425383211b96384c28286bd18c636843518d95007635bc36386dd1c2e0ca41b187d789be30821b1c2af0272017c8d388ba8643129c0be87ad0f56187c3d4862d04b20d8c36e86a30d7a1b046e78e2309ba137c2b18e090b52161c190877396e21f0c5b746b5a09a17a21b1c25906c61ad46d086bd09be0c8235acd0f0cff0ac468443638ee60d8c33f8e210ab612ba33fc6c921e223947f4802d0cfe00d426f8c248cff00b40be86b505061b0471185e90cfd0f3e1e78cf88d6b011c26e86b4805b05f495084af005a2e4a3b9c2591b9e374c6c286bd1b42357c470805f09be30521b1c4a702fa1eb4318843d0c4e187c12c83630ee64e0c87885050d7a31ac6d0874b007635dc7c48e2922be20c471247738d56) (q (ReplayFast.packedGroup 6 0x14f62c08d2510d912e62528c3f094e12e403f84ee897312bc4be8641140213dc1ff8a0f0c92155c31f8a050972050c3fa87f70ff221b444b88d70a2215fc33744b98c32041c086810b13c60b5c4cc44af87fe283c25384a509de13ac100807f0a9e15945008943019e310440a87f90286043408589e30f8626644ba8a14891713dc2a9915887ff158c33c43e98ed61e9a1e7c47523c50c9e3598326877b0be426743a788fe4b8a1cdc6191f050d9622b90e2865711542494325942a1e0450440c78cc2031a190c4a7094a184c05584ee85af11fc7d042d58a723cc2162c45526ed0ab62c1886c8517129c252856509d5031e25384ab018d09d625384a5015e13ba12bc4a7094a4c0a101c94f035227e2100c55b19c506ce1e083bc832b054480f417d82f205d4575416188b248f20a7c65f0ce904f635886ee827704ec76785c11e4504ee2df85bd1da9049e0938eb90b0e3b12093c58b0b123c7a033c53b1d4100b615e800f05823d7a007cf7705723db2004c055000a26f4986400584b21eac3d6817d000a12943e886c320164e1c1bd800f024e00246fb813d1b5a019c2be91d31b1a37ec01684a50f5a18c421e86270c3e359c09d84db0e96306c1458e028277359c1638ddf2722242c4708e030db637fa033c009001e37ec004800f027a36b40938df7000a4e1c0be806723b633240f3813b1bfe1b7436f86db1bbe4e440b08e02827700240be8067000a402c3e8871d0ece45748e940678012003c09e8dad000a4e1c3638e010276019c89b413b801e0024002938702fa402c1bd81271bee3804354813b1bfe239447f875d0e82380c37086e31bbe359c98e8d8c827b049c00780091bee05f4002900b06f64e1c36187d10c3e18b41d388ef1c0216b466491d30b1637ec354915d02771b7436f86db1bbe4e4409d8e02801305f4002900b00121d9c09e400982fa001409380090d8623bc30f862d0b5a04f2004c005001204f62ad91d28013049c002938702fa402c1bd857d09ca135c0048c111b6236bc6dc8da90d52018409d8dbb0db61b8c6db8d5b11c23602004c005270e04f437186db09ca0b14004906d1841002600284e5058a4e1c09e86e30db6135c0be900b085210dc1da8195029e1bc447188dd0012358c6f7870b1b11002621d8431068e343c00293870d8e238c03088eb07b62374093817d26fa00246bb90ed19f900263d490b11ad607a4004414f983230346148c0900d2238209ec00502fa402c8078127824e003c691412789c60012007c005024e139c00293870f0e04f4007832b000904f60078127000a1b0c0be861f0c5a126413a400f82fa00143e886c3094a1eb43d591d3001e00b68278d86801f00148e9817d0fa2361c00291d3024e139c007817d0fa200b438b8e08805b001409384db09ce4e1c36d91d3005a003c363817d0fa204f424c87a4827b04f438b8e22827b1aa4374871711c637ac6b98f2f111601a4861413b8e82430c82e875c805b049c007800502fa1b0c3e8861f0c5a139c709802d093223bc2d6871723a500b609380051b2a139c703848b1bce4e1c36184a50f5a1eac6d8813b1ade413c016413b855a242c29c8e1d0db6385a093c005024e04f4101813d02fa0014361814f11de402c1d38127270e1b1c0d98df3198a1aa4018813b1b120b240af86eb1ac623ac1ed8087078633ba0d9c259000a1b0c6d08d09000a05f4805813d04b21b0c6d081b30276003c02f82d7239d04f60be8005024e003c3e882f1270e1b0c12c8c25183214146d086dd17f230346108c09185204f415883212085053e09380050d8612943d68631087a189c218861f086e09641008c191b42053a100c127000a4e1c10086e51a3d080609380050402080e16a8de68403049c1008da922a2358a100c0050d8612943d68631087a189c218861f086e09640a7c74b07a9049e2a787ad000a12943d586c3024e413c39e4127800a053c265800f0a9e05f43e88e130e2e049a0a7c14f079e0014007817d201601840d991390276022401782010a0a080a09dc00f02fa04fc09d8d990a0a312a0a7c00f000a05f4805814f00c206cc1928d731ab2141409f8257239d0c960be8005201606cc030800f05ae343c09f913911750b5e00286c302fa00c412b850519a642a44778db284af0014361817d005e4674477839a829f00149c386db0e3a127c00786c702fa402c1bd87d105e21b0c6128bef181a3024618850504ae0ac40348bf9215204f460883a711de30b45fe874110621aa416b88e511c60c9447f877711161d7482985850b8e14dc37b88c2801f153c00293870e06053c1b2800f183200149c3814f06ca30843538c0d0d8e0fa460482b121961bb21f4c14f06ca001436184a50f5a1eac82783ce86cb05f400287d10e0610ec214831d270e122c1b286df07d20ffc6488de71b12358c353806287ff0d940be80050fa21c0c21d8429063a0fa49c386db0dbe1b1c29d8c811956327c49f80690d4e1bb447188dd1116139c861937a86cb05f400287d10e0610ec214831d07fe0d941f4c17d000a402c02a84a5086e18b412c83e887ff122c1ff8dee8917136c00243ff8e0605f400287d1087610a418e800509b605f48058055094a10dc31682590a7a32441f4c06b029602dc82d80b1201a3764659816e86cb14ec1b243cf8a7230a2195c17d201e) (ReplayFast.packedGroup 6 0x18242768a3112da28a403f8c23064a27f41ef8f948a5b153c010866d0f86269c25384a519c61804309860909da28c44b68a2900fe06bc56e8177227512a625484a50a591c1678d8e4f1e491bce22782fb04551566002843b08520c62296c6410a5914f61fd92b68937117c29e449388ee4aaa1dfc3591d250d267f6866e865714dc3ff43259f9605dc7a343219136235a010c7c900410bb6240832484eb1594055815a805317d433788a51f9500860108565005100b62418fde805300a41fb84970051003e016800e805337040144121878e3c2a014cce30bda27bc01083bf0c1228143ad912114120c844af817926cd008634a868d0042006401285590052126c09086f304ea262c1a482a113260d5c0868ea506560a1475182ab1d5909d601080250242042c1a48477092a438c74984590e0a0bb413a434988ee1cbc414832506920f1421284928e0b0d741ab89ce84eb09d44d546f389361924014855913320efc4da86f3251e278a379c10b06ae3c2c2358f991272234403f88ed0bda19ba13ac973135e033408683531cd100a62ac867b00520084012827512be353c4cc8121021644840ea8e8f035e282224dc025093519d647890830de518a608692748ab348844a144918cde229462243c7903619ba1dfc4a7094a153c1df8629078e156423b8fdf0aaa252c27586130c1212444a4919518450f1e01480210cea494c89083c703aa1bde23e83f70f061bbe913924a878f11f4332824f11e20f1c24b4675877e19d4314897d08fa168c7ef83210e5e353c504895f13c62664375c46b256518a63148dc113dd18a623e80290042494c890924b07ee353c3c1842316f515662aa89428923155449843bf8a9e1a3400c86eb08ee15442aa89450dde15644dc83bf13ae0a0c23b8feb12fe258401480190656067c4f8817504c63aca195c3eb06550efe23b854f0aaa25147f5897f0dde25843d4845724c212444ce86f713e231144078f991e16279495382e5105218a41df46f788ee115c94e46ef9fd6006401280ab092a28d2375c55114011b5e78584f7021e15447fe45a98c7e17ec2d446d5800a45da369c47b037a46aa34fc7670c1a331a29ec0ed1f85126e332853c88271194246438b84c60d6c7a04203a1fa08069358592818f031c24d894f071627144b48085004200640589221141e0d8410183e1088e0804209848d10ee12cc0f985ed11d9126e1c59221141e111c209869f018e25a436984b310ee123424d91d68da7080425384a50aca13b482384ea8d3f0e2c9108a0f018e40f224dc9c506aa4a3c4f4438b87161564101438ba442283c1c580c712d20f8c24d8d4f23ad126e4d19221141e104c223848d10e63e640638969121228b489091d688271194234846713d228e44ba89a287174884507838b0826253c1ac89e905ca475c4ba8481093518b63ad8ec48827031c1c5837b2442283c1008029003225a41f18413033e0fec75b44138052006422f862c8717488450789db07160d7c2ac894e87170dec00c868d050e080475a8ee507163bf42528eff0d6e129c78082a3005200642068f07235e42221c5c37b2442283c346869f07c60e2c4b48f0d08261daa365c87513a51ace1a8867f85c619f60878d328ceb12a425286410ac214b6077852c8c5b03b49b081a50461176e3ad8ef08827183420944ab8e0614ca13ac61304e9126e010802502420c96397834a84af115419242018402031c4b484ab0c7e28940bc8203094e12942b284ed04ae126a255c0c712d205c425585da8403261406382010c1218b224dc171018e25a4512817913f211743188a1b138a1a3400c8ca10462186406180ed0296276c141849b08a219d43a88c131226246c420889b258a4b044f482d7134519d61f883b6895705c430484aa8bb728940bc85da8c631904077823889571294255933a8c5b031c4b48171094a08040ba85af0ece27e22edcca113f1171e22a84b88b83120c97145858c824ac22c1c36f08fa25e22acc56504ad031e30980c68a7b25d42418cbe89730dbc1f583b489371c244ed432588ea4a72100ca2502ee25a2093c1070481031e2099253018e0ffc50784a7094a12ac012832109de08044a18a01024e20e42d5897d24ce07fc0fa80cf0f4a39ac3e18e771cf616fc1924127894e104c92984a509de126c1bd868d0d3e28143b5875b024e3f82257d2751142203a24dc41307fe126c3e1925313de370450a40d38e12034a209c3ff08260dec3e4849b8642080a209c41307fe1f244fc441387fe1a34253869f094a12ac20988390f921dac5128fe10eb613bc093c1ff024e3ca2209c27507fe129c25287c9130a271419084ef09d608044a7807f0a9e286c6208361019e412a156c47d1f910a2e2a78f3a818f0a2c1ff8a0f095e25f43208a011286155c31f8a05094a192427b8413097208bc063866f1d7a3c7469282ad11a1031e1ff80c7141d104e1ff8a0f095e25f431f8a050826031e2f78a09018e1f0c50a4413895e25f431f864114020ffc507864909ee2814497866f11a2234c44b88ad122a14f424d850d0f621f0c2098a1510da031c2b58a088937129c24d84a51efa143c2c78f7b0d9a1c1c382856d0f9d14f61ff8a0f095e25f4324866f11a6225c4688641140213dc31f8a05125e129c24d84a50eae1d4c29e8f7d0a1e3dec36688670dd1))) (q (ReplayFast.packedGroup 6 0x252a207c40f241928962288a3291db0fc44764a1f88da461250dd38723b928562389346941f0ff46f649c587ee3e5a47bc43b11ed1e2e330878b0f7926fe23b8fde937742f44e2913c8c430b9431049b181e23f0212fc25d04be1ea423b843e9353120421f44a988be12a24c6c555210925c61a9810d11f52566225882a8eb3009c0848dcc8eab0ff48f646858eb21d54342465d8ac61cfa17dc65d254d0be617d8e6d05f239c234ec3fb24fd0bde17b8c5885530d44246417d819a089a013c64d1b55005e2388016803f156c64e4017802e10a4924401782fa009c24b92530e06102439f8017003e2632013c17d2492125c22c84550812494c154802713510aa612d82590551009e0138017033e09644b889b112b205d475a82f91d651a3e08c834482fb01647e28a0108b2115434789a9136225c400b802704b2424c4e19253033e25640be81750c123ad47598ec11d7a0bdc34e85f31bf218f490a89be8d4315840ae468f881249fa316c56b040505f634786a10ed626ec4d8817d0c5928263848c2285533b8c8db8ef905523bba4d3c653035e269a502c46726990bf61fd8e9485f70bf417d8ee49403096412d90308f831cbc3e049fd91fe44f24fcc34b11c20d124b9c97309d527c61a591d511fd006e00d801101f927be3c493409397006c00889ca93d30dbc1f783b493cb11fc49644af895e20aa4f1cd53101d277e5c085551f69276e2b485b093af11fc08c824a939f11fc4d549cd89ee154c3fc889b0fbe050c288854900fe12b426584ee933b18444ce49cb8cbe244408a824c938f236c0a3448b842e122a4e2c111003126e67d090e9079526d62bc81c90bc91e3e011801d12911e2e3c7878b0d450e161c2930a935f17bc2b5866f220a164a128c65f04a126ae32f892d0032093a4d3c4672052090a100c1770401268e9238f0a933b18ec952420382f6080a4ccc1af1a81264e457881e93170c34188843e814b029404c802a93131e240e29118930b02dc025801892ff0b2c8dc497d9f4225e621082368d271a441f8836f0d261a1c24445d38df21c6a02dc05b0ba5022e0ec808a92e71be436e86a28b3340ac2cc876a92db183c3ce49698f06405a4b0c56b0c8e173221bc437085200141d8876a92bf1934676866e92b7013418783ad2591254e0a6906e803300647d1494f80324cda4a5c0191ef1252600c8e10928b006466e4943803229c249fc019196524e600c8d689263006470a492f803246fa488c0191bb1242e00c9314920f00648e5487f803221fa47fc0191a9523de00c8d168fb700643ed48ed8032401a3c6c0190f190f2e00c83ca8fd300643f448e7803228ea470c01911ed18ce00c86328127006404948cb80322732463c0192509122600c8488917f006463e48a980323262449c0191949223e00c92f4911b00647fa488980324c02443c0191fed221600c928291070064634488180323dba43bc01920b1219e00c904e8d470064351402b803200aa41bc6cf00be0afc87f86cf0d5a0afc41b47b98cc21e043dc486387e2230242cc13f23a107f603781fd01523d441eb408b8066017404542bb82ca07d402282ba90af01bc34382a090a31b348b14833827e2bca358c6b100820be4991483180320c7418c80b71ff1088e00c847905ca0dbc7db8da30446109c688802b15622bc2403c45301aa4a5a401c433084a0ec2181c263060503ae00c80df01d51fbe00c80e71e791fb63f687ef16de17cc5b647ef8bea17c45b947ed956a2ae42f78ab68f9f3d3c3e740e980321af447b40a7803203a405347d7802a429a3e7cbd717b617c456b4777972e17d456142af9ba21ddc72382af1df11dde16482b11c751dce1f791928e0b046497540c7915e226200cc01921261c14063475d823211fc7f9474b88fe48d234dc5391e4d14b6042814687d711c41f544a981da0c5a010c5650e79006698f869b018e00843ae874b24a614b43a080190a9e1f0c4c489df25be033440a87f925e219ec254475d8aca00623a9c44f1f950fae1f591aa857311bc48442ab88120b7a153c911054e0ae415e82a51eb10a9e15582a71ea91d2e3e189528e17116477446d18d621b4234dc5630033006439e46959aa20562346c65d0e410aae7a982ab1ec50ffe30883fe8033006484980c6894f046490e44a581524c1200cc7c30d2a1cfc01080190e15009665a8e2c803300842538a1f0aa2008425384a50032262450f802501aa4c7c4ef40198d361a3400c84591fd61c6c216849701da0c5c2048403050900962538019004a1d2c98f81028e971a5473c44a5894e1294382869b0d1a4c7c38d470580421c2a252c0210e1600842538a1f12a6155c34a8019094a00943a080fd0e091d0622c924a8e0f18243ce469580421c2c39984a70cf600843e18a1f0d1a006401284a92496115c22c845502060a0c4ef898913fa1c2406a82631d0d12a63e189ca894f156c25480210d1a129c00c84a50d2a1c1c671861309da17b4304852d00fe1cfc38b82831dd61f0c4c489cb1452114c00783df06491c1e010867b0e151a56010870b0d361a540b087308a5b1f0c4b643bb85f20eea16bc11905ad12a6766854f004214b438384a90f862622383c7c300421c1a385c7c30f922852383c55512a514b6381852d0cda153c01084a7094a1f0c3e48453142a11d467186010c26) (q (ReplayFast.packedGroup 6 0x3c642be87eb1da900e601780071df6022c03f80311e4e13c401c859f23a63bca017c0071df6022c791802f1e4e00e4779808100ea019a01cc0071df6022c79188331e1d00be01884e30a3e14747958e811e5e00bc77982c30072075c0ef80651da900be28d851f09c612f425d80071df601fc018805301020c9c00e8079041e23f40d0400780621b3c15b8007005e1f9c3f28fdb1116021c25d817309c6135c28f851d1e563c8c7408f2f21f2099476a8a331de505ce04384bb005e1f9446e84350646001c03f803100a605cc77983a517f63c3c7c79279180a069c9ae910f1d4105ce01783db11d60adc9004087805e0f6c47582b700620a3c6138f32805f00bc043406582ca014c25d851f0a3623f4810402f800e0adc01886c3074a3c3c51c8e81005e12ec28f8c6d1e4e075c905402f84b200c400383a50d2e3cbc3538f0f00c63a844c28ed51266238c44582b70d9e474c2cf8f2b15d643e435840079e1e3c64165807f0062001c740802f1df60b74367883714723bcc1ed91db04c100be017808b1e46018462e8ef3010201d403c8ea11daa0774152400780620194045800680cb01fc78c8efb05ba20dc779825923b63ccc354806500c63b544c28ea0800f3c8c78c82cb000e020403a80791d423b5409981dd050607e479540079e463c6412d80071e620b2c03f82df22b63a84099853b05063c9c2718f2a81033c3c164808b1e460184366825b00621b0c1938f1901023a04017813902e6022479783db11d644dc799828f0e2e29ca040cf230d9a01fc0408ed503ba07e479584f10a3e1fac2be91d283f30b24366803109c62ad47938f2f0712482a040c2c90062014c0b2898500563a8409982831e56167c0fc808123a50a0e79186cd00fe00c42f681e909e2023428f83db051e098647591371e65001e16486cd00620a0c79581e9202a238c475888b07b643e42a280071daa0984750432785a223ba141c4e30d3509864c28e80849307a40ef86d91e31022e04580bd85923c3a045c4d71e4e1364795808b1e323c3c42c81df0db1022e26b8f2709b23cac0f488591e1d021e0348ef281033154810403d8d8623ba018cf0f1e5a1adc750803d1de600c40408f23010e16d42728f27017a022c77d915b05a9022e158808a8277126478c40bd85460b4c77d808b9e96414a043c03109ce02047918031007a3bcc36180550d6e3a84796808723a602f415186f10116238a05ecf2d1e463cac3668ec7017a3b5409d90f903b62244475910d1e66126478c820b214902f614282831e5a01ac69d8d3d04c245c422d82590f461d841cf8d870e2e22fc6788123049202f2130cf2b0156098478c82c7156e1fb2130c0ab09320f0c77d82b112da1fb2043cf2d006202047918f2b0d9a00f477986c300aa021c24c8f330d521ba4471888b21f23b541e18efb05620da2043cf2d1e320b1c37888e3010e022e16991611df5021e80782848103136c018cec71c9a00c404080871e46135c7268efb00be3cb4164808a810f39340408efb00be3cb41648ec70062021c045cf27027e473a043cf2d0592021c76380311e5a138c5328f2a810f3cb435b8ea1007a3bcc763803101023bec0438f310d4e1ccc79740878d9e017c02a832911f20d8c3538e811e5e149c189895281033cb416491391e5a0b2476380811e4e135c2718f231e56018487d4081859204fc043808d1daa078c1e18f18807b1adc7508f2d1d8e00f401986ad057a3bec45d8e4d01163cbc35d826111ca3f6c4ea80811d020bc4027852712a6174c793890d1e61098679682bd10a200cc77d8f2d057a098441a86e500ea096c8ad83430df20b7c1e08fef0f161cc2045ce4d00663bec79682bd007a0984193882d1fb60f6c472916301161b2476a8b8f1e6122ee79682bd11763f6c47284db10a3214479148bb857a275404083271d020bc47978527215520d68e18f308db30f0c76a46b79d8e1adc01886d88d6f1adc36cce4d09b63c8c29d84e51e4d1ade7968ec702660a940f181d91e323b541e18efb180a20d41ed88ba854b0b2415286b19e46135c42c8f26854b04cc0b985450a762bca034cf0f006700cc72680691e460a9426d8f20854b0a943588f26854b1adc75080331c9a0a9461b8f2d22fa3a0235bd0411e591ac60198e4d00d2137c79140339e5a1b6479086b70066017c36786b111f2057c579cf2f1e621ccc79346d9806601a47918f2d0d5a135c0af8f2680d33cb436c8069054a47ac35690c095e323748d18c051d412436364825b027e14e48de86ed1e4601744758ed507b626140468ec703ca440c2ea8f2a91bf1b3448688df11c63b1c445838f21f23b52575c1e503be3b1c4c28ed495931df41bb83d6956f157c33c4979849a092c30c8978956b167c0984a45857a2912558c221110a109a53ec31b14e3402c297400f801e3baa535c72b0b4528ee3b38fe08f4318342d183fd0f061c9c39589310f410a462b0937080cb0194148490787e2241a4b8c55512e1007e31e801e886f1eac21b49618bde25824c5c00513150f2621583c89473017c8764a358c9a31c21c7c045071d26d633189b48f8312043e0478f802a1e3a2c1c3f10b0528ce0fb91c09463196485748f7885a23da516c25b1b4120ee388883a86631054198448988f21222514c22124090a4615a8290920f11e4483494b88ba) (ReplayFast.packedGroup 6 0x92600b8830847f005c3f740eb802e03aa00cc017003107fe00b894e83f7005c4a541f9802e24fa0fac0171271069e00b89308343005c4974195802e24420b9c017121505ae00b890682cb005c43f415f802e23fa0a8c0170fb5053600b88ec827b005c3c6413b802e0f2a091c0170fd1036600b88e681af005c46340bd802e122204dc017117d023e00b88a8811b005c449408b802e223a044c0171119021e00b88888103005c4434079802e2212034c0171195019e00b888080c7005c351402b802e00aa030c01f0c563fc202fc2310466108401fc619049d005e500869d04ba096484989c30f9226cc00b845706321c0c02c825f007d017622e885280b703546c98c3280a7446c11840418cb617fc338403f93861f0c4e4403d8cbe157c12a403b84de322a01ac1e103ba3912019c7d100a216ba018c73d0df21cfa017c11d023600ac4978a6e800f0b7402382d88007096401582eb10ee463c15040019e1e000c77d803d000239340038f21006a00bc47583db00b63a8403a80331e4e13b4279813f0dca00c2019c0031df600f40008e4d000e3c8401a802f11d60f6c02d8ea100ea3cb44728fe9205a13fc7ed825b1a7634f4019813d077a3a0477980b7029a416c026812308fe23fc83180ff0672117c21f816b02ce00e61cd824e8067153c0018efb007a000472680071e4200d401788eb07b6016c75080751e5a23947f4902d271e238c445825b0d5634e479785650e663cc436480331e46137479590cd18763ccc76386b9007204e4740905b130a17aa01cc02f11ca3fa40038f211e5a1aac61d8ec7007a0004726803511d60f6c02d8ea11fb6000c77d825b011a25fc5758f191d020c9c58d8ef2806700d403089770112150c29f856b027246d2018c08900ba3fbc2ea8ed4805f00f43788f2c8007001c790803d1e5a1aac8fa80011c9a001c79080351e5a1aac0af8f2700063c8c26e8f2b00663bcc12c805f007a238c47588dd07b630148e38a391d422bac7404003807a432c796803d0061000601e8f2d000e3c8478780031df600cc77980011e4e137c791802f21d6310c09d8f32805f000479384df1e463cb40018efb0d9e3c3c01e80071e42238c01f8af100763a02000c0011e5e3c3c0018efb00663bcc02382591e5a1b3c01e80071e42455c01c90411d023c8c750814b016e1a5c189807121564204294894a80033cb40018efb0d9e3c3c01e80071e421aac376806311ca238c7508fe900d604f474091a3029602dc79184df1e4e454c00090d50135000e787803d1e5a001c7908d3b00de000c36386cd1e46137c2708f271e5601a40178f2f0a0e0eec77982d30daa1b0479991410d5d00be79680030d9a3c8c26f8f2709c23cac3648f31007a001c79086f90de223947f48fdb1f8e3a040178ef3008230ac26785e909fe0bc479986b90e3500be16985048007000c01e80071e423cb435586ed1fb213fc01f8f270a0e455c7978e81005e1384791853b1d42459485583131de500be0038f21007a3cb400186ab0dda00fc79391571d023f642838f2f0a0223947f484b70afa3f6c27f8f0f1a763cac27586b50afe30ec7998ec7005e3bcc26782670576459417882f505e60dec76a8ea111b2023c09b8053015602bc0ff8a511e320df411f4053899e0bc435c8043222a3bd40b380ad0cee11e4867871a807f001c7908f2d0d5623947f484b70afa238c445803d09d2137c7958f230d6a30ec87c8f331d8e3b540fa82bb02ca20bc7794003807a3cb40038f21007601047408ef305a6141479780030a0e3c9c27484df02a23cac46f8f22800700f40038f211e5a1aac01d8e8100823bcc16985051e5e1bb44728fe9007e3b1c8ed8f33000612742588587090e3cac37a84e109d23cc47918f2722b6019a01ec053007a3932029c0bd1e5900f67968079007a3cbc0298efb05463cb469d8d3d008e3954787832d061a0b1c0d98f1880a7014c796403d85463cb40038f211e1e0b2415882bd058e393477d8ef31e3200f474080d90da23a848ad8f30807b1264799806f1e5a001c7908d3b1a7a301c1a08f310d92020479184df09c200f479340819e5a1b240038f210a723c9c27481951e56075c0fd85870bee3b5203ccef3057a3c3a034cf2d000e3c840218045008e3a047638ef30b120bda032c3752559014e1588f0e807b035c79540399e5a1b3c0038f210d564224471915715e23a02018c00723e63c82017c0071e4240cc61d85070a123b1c7978d131d01001e796802f1e4600e47798007112223ac35686cd0dd1001e01e80391de6001c72684e51e4e139c795802f1e461b3401890f90a763b54750838f0296014a01ec0391de6001c72684e51e4e139c795802f1e461b34018803d11c6222c87c853b1daa3a840348efb04b62614029cf0f148a3a0201ec2a300723bcc356802f21123c8a01cc0071c9a00c401c8f330b4e0a3c53983af23b63e3c05781a2807300bc79186cd000e39342738f2b00723b5487c889111d6443201cc0071c9a1394793802f1e4634ec03680391df60b4c50d86df05a900e60038e4d006205940fa80391e661aa40178f2306d20a8c15a803d1e3100e62d3882e805f001c26d8e4c800f3cb40038efb01163c8c01c84e31e5600bc77982490a4100be018802f0072138c79580071df6022c79186cd0d86020419391d300f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154c2884349a1263004511849d09462264457858f0ea21d6c2e389f6845f031c9ba8c01045e14041d285550c8e128c25084010692266a200d12b0c32127c25084b108ea115c7d043a58c8e4dd4061849d0946127c25085570a22225444c88b710da22bc4b082170b1e06ac3a8875b096210044ca422f8c8e030c24e84a3093e12844a38a170aae144444a88b710da173410b81ab0a0d031e24e84a3094205c40c7818d091215141d280c3045e031c32384b7142e155c288889510da085c7a1899e896f031c3238485096d031e8498a231432154c0634489831a063c849851d141a1f1451b84890a5114760c7818d02e2191c28e859f093a128c24f8591115622dc9b1876d090f1f243e1899711e2284a1d2c18f02e2424c2a284871432285c32383a5042e3d0c4cd4545a1262534280c4930a01121e22c818d031e05c4849849d0946151451189f70b221d6c457891918264c2c4ec8703090d151647986190946128432385570a8a16241a4c217069116263e185d48a8b11d412781f723e10ca626e84e3065230047fd8235258e108c21080e701b610e40619093093a128c2508545143226844ec82170ca61c2443688950a29151606184a30942191c2c482170a871f2443688950a0914d60db81c1047d10e621c853b032a092a194c4e309ba0ca429a817f031605c424e84a30942150c2c888ab116222dc44d85d3018603b42a2899b09ca263a2a2c0ed01b6030c849853b032a42cc2c485050a8a28622e9c17f0316424c2e9853f1341174e0bf818b093e25840d585d30f921f0c4cb85d5892626922e9c53b12f1150e29f899e8a6b424c29a8a23133e150c9ba859f8f92280a2a1c0e701b6150c2c44535a12614d450c89a10b3e039c06d85450a8628322cfd093093a128c951823113ee117c3ad89d90b1e40dc6094545a126127425080c301ce036c076819513b2275c38489e70a2a202c96745358a8a191c251849f0b124a8c2cf88b90b9a06ac02f85348b3f127425188ad0b1e1d6c3e489ec8b13039c06d8535032a42fc3e185878f92284a2a2c49d0946127c250912b26ea186406180e701b603b42a1898f13361c2428a8895116e4d8c3e1876d26e626922a1c19509610ca626e832909c50fae2a8866e8653194c10b9093093a128c2508329254626dc061886d07760da444a876d03560fac28287c913b2139450c4505893a12844e884e513fd0ca632982170652494c28e4329a126288c19489f689bb138c84986410a0a264444e80ef1f66161498c817f03761374294c9a10c9e288c4fb8217065113762948534837708dc210853b049625f40dd84dd032914fe975853b89ce044401545298c8e147610b87c90a511416271851d0c8e141429d82170942128c3ff88d30cde153c169453b8a0a300428e85270a6b1f244cb4527831e08d498c85268a0b147429a8505126a1f247a189408a0b147429a86410a76267c98c87c9140623cc0718195217e141229dc51d0c8e19048b487c9096f127424f853b096e0ca229dc49d094627b489581710b2215549b245358a3a085c32391690f921c2c294ca03065227b228ed0930a3a2532293d2c70846038c21c8195005610843068f110495148623f815f04951476849851d0ca2194c51b848913411476849870b141a1f1451b84891342085c0d489f706520a845114329893a128c250875b06510e9624e84a309420e92271c4e312aa424c4b387c90f8625749a4896a8593139c23d863f04963e840e38625047e0b2427044e7822a4b82271c4e309ce06bc28e896f1a9e1f0c4c3451f8c121e8a28ec4e309ce06bc3a087c90356265c85f851b8f86284a283c4b1133d14163e18a268a031f0c4a844e789c6191c24e849f096e0da2272c7090a29138e8498983099e28dc24489a1042e194c0d7836889c3020486e44dd8c4a0b22267d0930e8212f212ac45908ea095225ec7c5141912de6928d1b09b23452258c475007e44aa24cc8ad251112560d585828913041438e88f10eda128c24f84a10c9e172c45e87df1baa1532063c49d094612840634487a2e6125222bc1ab020e14d221ac4a3093e1284327854725ca172a1ddc4a3093e0eea1edd23d13d50f2e303865f0ce10f063288368818f14440638590873711ac1cd432d8946127c250810b0cae0cb21dec4f900c50da6251849f06d1097e22f8f8d01c23e0c079825e848b042c12243bb85aa47621d7c65910d90e968cc8590873f11141f1881118890e6e087824487130dbc6b6437d86de0fbc3c9436985aa22e42e6403d8c7200f2122c49f0942195c7ff824486c7085c25184a10c2e209412143418aea038c07a80710055022627d8088865b486c4614329a47e2312193c4a3093e06bc2e643138cc64972185c08507ca07ca17bc26f05bd03fe18580fe85eb0dbc1f68f3920aa00aa179c2e508460dd418c8fc3009a00aa16ac4a109461ffa169c4bb0c1618f40c78839224a15d407180a509e50b2e2ad84f2859308fc8a680c0858f05fc11f42c38cbe0af60d0824e85770d0c05b8d96856b0344171835310862892158c45f046d053e308814e805f052c80f4017802e00ba152c01715610a8600b87a08507005c4dd4267802e2612132c0171395029600b80a484c3005c4b9425f802e273a12ec0171355096e00b89fc84b3005c3494255802e26e2111c0170445) (ReplayFast.packedGroup 6 0x91405d8967065a4b1c194894c8177002c849822d130618fc8958a0d08ce02ea122c22d0016424c4c182450b0a2532122c00b2126260c12282d312cd09160059093045a260c69789d90c7e06a44fb825b141a1164122831304710916849824507360d8c4f34313845a424c0058983018e17b42a784bb1fe213cc1a084ea84b70f8c502422d8016424c4c180c7093a127c0c7896704b608b41898a37227a268410b8657065225340858e9709760cb610b90931432154c19643298186424c0058983093a128c25080ef01da0eec50c422d845a099c09d807700d63b3c0ef8e408627424c005898304b608b420e4199845a06641948267027601dc189441da1261f149258a0c84b7424c00589830c7e096c4798a0c86c7424c237928f146d096e849800b130606640c3836308d2119c2328a371342096c4f343c18cc6022c12940bba1261f1451b80bb1a9e268205dd093078228ac32980ba86c7002c8498363145610744d087c5086b0f0451b441d8016424c3e2802d146d0d8e00590931306063c4b3864f017626841a4cd4f05071f1451b40bb835e0d8a005c0c70176002c2f687c30f92261c4bd840b0f061e9211ac4bb059502ee00580c712aa17cc4c087c3130e26fc1a4400d81c603d4015400b818e1f0c00680bb001608d42fa85f3144e26fc510423592d6258c4df85ef12c9002e05d86830d0208d44b5895d12c617bc4b28781005a255c32680010ede201400542358bea167a05dc5ed0f9219b43a0895d142617cc50380bb0cc2265c953839b13c106c62418282801b031c3e181b1001a10743a88235144e124c2cf423589fe12742508ffb18024b1c061843508ae246c44d85150a221c242ab823488af1f2460989d0886b128c25082170c9a150a20ec00d09fe17b425184a1083a3fec600818f258e36d42d780c30f92281c2828a130c8e225443684c1042e05444cb441d92d2289a0d8c0c70f8615f43e4841d036210d49a88a128363031c3e1857d0f9210742f681b1086a284c205886e886b128c25086610b82124c3c08997042e19343ff881d0f823c2c4f041b18ea2003427f849d094612840b8828f0b2a3454455866b10d9003621a87c908ad002e006800b08ce06c222bc41d08ae1704243864d137e265a243c5c10cc2127425184a1137e280c4ff89970c8245a410b89ed10da1e043ad88ab0b2a05c49ac8f8288af10742f68a1d1426190498c8fe52256038c0bf80a508164ae4015441d883a124c51785ef144d10d660087c905a627fa11acffb046a4b1c49e8435131d10e611a92c7086b108c21080e701b610e2169c55b05a506ee2c280ef0c824c640bf81ba883b281c2f78a028807063472892a3047e070c048820880bf017c974818b02fe14ea0d8c1b106c502ee3318c0b0ae218fc10e84031b8a3e0c2d582330ec6108421484c30b32093c05d808a8807198c2b8818703320ca4630808b0056134c18943298cc615c431f821d049a3e844be808b086243d2063c0c70f860ca2200c45f24b5017e0df92e325d2017c2158421022a3e0c536823e8653031c267832887eb06ac51843db8536018a1ddc86d13b22254272422f8ae217ec97d40c78652031c849822f07760f6c51589bf14190f6e1ed9349140d0f6e251849f094219843c089bf254e1ee447889e10e3a265c324810f042e47dc2a643cf93420f0610b86612126127c25092a70f72279c38e8657021e0b54451854c87771f248499121145509561ac8c48845f031c1948a2f077628748498a37045e25442ab849d0946128412a80c30a22226445787c9142611641e08a270b22163c0b887510eb612e44fd4255a12628dc12a817126ea161a12ad093146e08bc4a88557093a128c25082550a1e2264457859107b6289a12ad093146e127425187030e12277422f82b11f8618fc4f58a270b2222ac7cc8027134a3d0c2c3422fa12628dc24e84a309420fd4509822f134a085c32688c3118a226c457825511e64dd431f81710b22289a12ac49d0942030c07685150e122772117d093146e1274251866308ea0f3c12a824f21d2041c51381c9047e154411793750932228a1ddc0c7145e424c51b83290776254444e858687770eec8498a3707b7161c1e0c4590782269433182548783424c51b84a30942085c3268617104a009c1ed43bb944e0eec3ad89fb07ea0f0450943f5a1261f2451b43c1a12628dc25184a1113a100c16289511b9227ac4d282170c9a444401343bb944e1274251858f115e24647c789dd08a246543d843698e561ee2194d09313060ca41a4c7c912f50ca60638981065226fc4c34329a1261f0c4c1422f893e12843248548818f031c117896f2126260c323849f0f86261c85f88f10356020c68d8368845f031c117897b2126260c32384e3042e0ca44c383c10776102c0d5876d08e21bba194c0c7045e25ec23b82172126260c32384e3065206ac1fa83bb0eda0f5c2118ee88653031c84989830c8e0da2117c0c721261f244c140c789c61374194822f018e0d243e4894086931f244ff85570692085c4cb87c3090e284c3b681050e3a10d21a4c64705aa444a063c22f018e424c24e84a30942253450c8a0d0692276438480d106be145444f889b108a289420e864f11850d2622f90931f0618643e28721146d08be0639093093a12849ba80c3045e253450c8349074b)) (q (ReplayFast.packedGroup 6 0xdbc37f880320aa42ec17381850055128623c92948927103424487a6852b0a5404b93048747424c2f485d506fe0e8c3498bdb1712130c24943a38942128c2ea837f098217dc22387c9161a2cec2338f9317ca1c5c3e283a317d913061bf868517b62ea45818b31021211ac22981250aaa3e4c74c855b179d128e2ea837f094613042fb869386be1f245cc44e5912e324a260c4a3094217541bf862109820d842728b7316762f94233865702162e0441087df25fe49d2272c7c9098317dc251c5d506fe1a1425084e506fe2f6c5d48b310c9a009c7cc88d1090e1554194866e894317541bf84a30d2625d426084a089471a14251403988fe0b9422f862b007214840af81951a6a3e8201cc1b502fe00e2349c4c117b51a161ac87c9176d19ae352880e8c97112c115401b8036416a2ead0930ba9064e0c9820a8bab19ac2ea864b251e1282341c1bd1f5a4c64340c5210c4605fc79b467d84b64c1a335c64b0cd60dfc59d8e53176d19ae32585d509ca35d4250464b8f921752315c45f2671175627292530ba9102e22c840b20ad181e414872f0efe1de42ffc0870e6d17562ea85f789862f6a2eac5d50bd3494c27245d586fe2ea42518e531661128e2518bda80af12fc02b45d39e2a31022e8d07b18fd171e06785008b831eac809425f8c76097a2d7c0d90f4916ae38b855f0e7d167e09188f08017002c342459980161f622c4c2e70341161e30787a68a8b1d6c985430585c60d4c18245438abe4242294cf85028514767858ba88a371c0c32e451586a60b8c512450b88fe087c38b845b05ca323c8c68ce90ab203dc04d8da313e1141e22d8ccf04d60674833450582ee4bf2280cf87185d1396849825489c713ac3708ca889bb12b42c7445788be115a267c07f096312ec30482ca84ab12c49108bdb04aa1f146a78bec896f1c5c6b0433585ca117c23f821f191e33a419a809b069627c408e811b096e368a261d28f090d13064ba8486897b03e47e044b78c3e07ea258d22104aa128e6a7848689130a4c907425586fe48842448bdb094609549478bb684ab2b840d48bc907c6111c59d846704a9128e5ed84a18f8a2fb2244d22109124a3c91084868913121c251837f096219343e48ba9004e3e64468848908a611345818bbf1f1e302c5e78f4f094112263e48ba9004e3e6446884990c9a12dc25e84891f1e2f3c2ab87590cde030c7a7863f056112f6013881d0ff631144158fcb04522efc5e78bd5097305c43b38512896f1f245d480271f32234440e87fb1042042424c864d06ae2d8425b84891f1e2f3c2ab866f0bda3d3c31f82b10186273225bcc45045620ac5df80c31faa2f3a258c37f0f922e245d4849305c6009c084846b1042212c80444a38f922cc2250c5570cdd127e084849d86b2366a24cc7c915a9124e1af8a5e89131f2458144878f861f245ee447586ba4c6a22bc63b242e3e0c025841c886b117490b863b1942065c20ec47b058602dc496440981ae0bca02dc70900b50f3e043873e86ff0dfc3468aa10f8a2a3c1e7931f14e90f3e3e28a8f079e292c20e8a5908de19642048a7f058a11cc9298a85147e05d462292fd101e06ac7cc892105660fdc9258107084610941eb9001069510761bf865f007a18dc12b8a95153248ec5424409879e292c22887c5151e1c94785917f0cfe20743b6834f0ff6245453386f3081248243d843cf8f8a1d0454743bb8c96154427b8f0b021e1c947fe437f953e1f0c3e48aa1151e0dfc1b28a7486ff2a7c3e18aa11a9e2a7c3e18aa10f922a3c3a08a4b14b24a3c53f846b14b2114c10a847706463c2c08782e30776049440e87cd14ce1fec48a906508122afc22a8a8506fe0e1c75386f30f610eee171834f104e19f21d7c63b029d0e6e38b873e86c71c5c766434185ca120439788291fa224ec3a686e301ae3f0a019c27f245e00ca0c3c1871fe10c9e1f881ab23550b56135928a81771d9c2fc400b80160fdc24b800b80160d0428d80ba80170d0400582150e42353c890864505aa22e419387210c8a18943c1909b0b46448423e872b0e4e0d8a193c0bb07fa0fdc4ae8a07132e17cc19343638016114c25084a3042a21b4407822b05aa22e448988d111560d243cf87510f620e6c031876106c6288487e89f287371c0c3a880c30176127425186bf0f4a14cc2f6866f0b1e142c50b43638946127c56481ab0b9a17b43d24349834e1e7a1a0c7c901750cb62038a3a86271dec031428385d6068205dd0932442283405d8282818f131c0cf40bba126031c24186650f7a1efc3b687810e3a02ec51540c7a1262684849800b042a128c25086570ffe2074785928f13cd02ee00582150946127c250864f118602ec3ef81ab1b16153205dc00b042a128c24f84a10ba1002e849800b018e02ec5118313145617c44b38341065a28da1a0d093001602ec51183131456031c2f88967065317b44b44313a126002c18989a10652259c21a832da126002c92984bc8653002c8498313134202ec511832913ee0cb451b87c5244a2832196d09300160c4c1e74329a126127425181790eb616544558435042e128c25083ae8627424c00583130016424c7a18982845b11d495540bba126002c4c1863f045a02ec4d0912b06270d2450642d388be03b411c425b8146423404b802a848b070400640bb842e002c84989830cae) (q (ReplayFast.packedGroup 6 0x3b424d814d09520da42e0823101ae01444d682848ee3044c08b802a8d47001405340d38e9e034a1b3c7c90d45034e3e48121069a1f041b38121069a1f0c06943678f920484178812b064616d43e1878900021dc42a8890310aa0d9c2b28f028f831f0c583422387e2088a3dfc55112bd040e0ac815b0086040a3dec7c3149d1e8e068835d190a1f8418144599fd610b491284588f4330cc06a8d8e860f11443848c3301aa203c40a8df910d221041834793869e4c6a090c1210e9f18043a7478d8e3a1b5a22cc67b08b11e2e2a893688f0b154424846d78c9a1b5a377c215102e4b7a238c4710f121bba3bdc80f21f9116622c80ed09524d5c9ba46ef87ee1bba3a7c7890e9d1da6381869a8e9f0fdc3d2474d8dbe35e213ec769033a09f213cc87704f1128e22f84a28b93191c4d743ab8aa2172218fc3ab063d17a623c85e88e3310347c042c388f60b0a380c08b074500be035802e84b30b9447a420588f2096205ac12b016907f610281fc8de717cc9b3422388b6088a090c7c902421544890852c89a305d497e41218f9204843e19121175904863e48120877719243374121a5de1bcc89092dd0d4614b409085f50bda3c2c08783bb0d4e13dc40e8821122a1f7c2a587110e3a132c3c490df0f3a1e9481d83c30ea21d7c3b184d11826018c5c682e90e1e1c02379caad15a21bcc1dd8ad88de7198455687810f191b1e5728c45164d1aae3e18bac81a7034c5c646a78f862f6234fc17717791a6e2b2873e8d0b01e40ac461d808a054a0cbc45d032e08c230bd18b1759179e7d0842d0c3a25f209cc1391c7d15de226909e814f0b94053442780b215dc213408ba63e022a268c4d10f0a1b9a2f1c725095d17263249256881321dc18b40a7853a1024053843e816b016405a85778e062702204c377053e10220eec1dd1dbd15b62bb867282673abc7af81331cbd01960e58064849321dc12443c18046005497983c082e71cfc0188173034e1e722a4cdbd162d141e03a806b05b9079e7898e331c7e079c722442f8f862c521f4c73d00621cc21e3c64d078e009a1c9cfb107d1047e998811f03490da618e86bd062d09ee73386c683a70a740e990e084f300ac26180c082d30b9c34d408b8116141c22d83730d260e4c3d4866106d21e047ef874d0ef61c5c7c7842b085a10bc38c82790eca350c13d874f02d1141e04585070d2619849538369005a1d3438c8f8f0f922a0c53d8a57151a29244f190fc8a0f022c1c9c6930cc24a9c01687810f922a2c53d8a570aa21e32193c55b0edd022e1b187c30a0e44843e4808b25ba14b459a810b07262c1c3c58453101e3e4c7cc846304821e24193450781161f24890852d07261f0c96e85570de63d6c59a880f102a1fec0858f9911421fe446982410d4e050c33781df15b10e4e3e191210f92022c29683930c7e17ec22f87c9046e41a406184c30a0e0b943c48479053a074c2f383448a0f2cd408592dd175a009c4e6882087271f2459a810b0aae2f645078b35042e13dc96e8ad90bea19bc46887891f3222844368001048215242b685c882bf0e4c985408b8f86178c04587c9224214b42ab8f5b160e1e2c32484f7042a203c40a87fb10da1fe444d88d3116631fc33784ad0e0617b42bf8bd90ece1a7c8c1850715b2057c5b2839d0331178e04587c922421f0c29685570de62c1c32484f70ff6206410a861711a615a433785ed25f514b63e18bd289ab103497b408b8712022a0ccc6b10a59022e0cc87c922421b142aa84d50f861a142aa8bd30c922f643ad844d09ee198c56c81790bea19bc46888d311ae228445689150b2e164c3d8850d0ad21c0c35587370c021c744e68547020e132c04585e28d8b1f0c5e144d5a2421f243e1866317b22f0c3248b6507723eb456c43b982f217d426a866e82d31b141dc840702d2146238cc1a70e311e3627b810f0fe11e2e5838f5b185d1dee1b4874d00c51de65ec8b0715ba2b623b9c12503911dbe0928e990eb3042c0868b228e9f116c7dc474d85d24012167c45b059d1b8637084f08e3317ec3c0879c8e23192427b85510a911bd626380f70a5d1bce5e98bc312b22c1a376c0f724de29f2374c5770d8d07260e480e500551b667858a7a8da31ea417289a88d9b117c01584c3031608e21c4c3f10711179e2f386c900ee130c15846c98c364642363c7190e22018a0e4c1c900551ade27d80808d6b13e429946b186c20d5c5d6439d821a2eb218fc005073909ee216831e839f09ec18d41c990ee42b2045c1cf039221dc0e4845f0116069407082390c3b187406045f78bee44240d243d386ea0f4a357c5770e9d1ab6011857924591aae079826d06351aa60e287728d4f042c27b85490996262234ec1c30d39130e07084c282bf198c23f8fa1049e07240af46a58c06395a351c7c31669143e27b92bb0a1d1a760dc802a8333117c31f85fb056206647c1469b81c2030430e82b08d271f243e18a92837f181431592e9037e44644da90a300ee186c01580b705611a1630281bf081a02bc107434788963e4a0d9c1b30b82026c1a345f7803a00440d2421b808a086a177c02302ce0bba26ac4d5061517a614983f925a903ee1af89de8113358400f806101f602222eac83b00c515d641e844108ca0b8c1c1c3832621130e079802a830f15d40c344c187e2464a251c3ed04d6) (ReplayFast.packedGroup 6 0x2bfa270c3c90006034c21b8dc10b461cbc2218135103a1fec62284598f922eea221c7c9165910de3e48bce880b0f94093c1271889065e85f84e7227a071c11f81970a7504d6716813512110fae3c185a30e4e1cac15543c98f92000c3f0437387c6110424642a99f36110c23282a880071f2400142c98f1630ca0d6c5a3055a1d342c1412782ea349a001c0031a9e000c94780d3024e48840018dc1035a0e8a09dc6091519049e0018dc101a6000c09d9349024e4a3c0d6c5f30c8e1e0c2d1871d0e4e1cac0d68b270aa219bc46988ad099a0aac59741ad8be6191c0d785510dae06b433788d1116e3eec5d382ab834e1c1a0d6c2170c8e13dc2a8866f11a222841b9413b8006034c6e0813a824f1e0c2d188290e3a049a09dc00b0c921e0c2d188290e3a049c2f983eb11a2234c7cc87fb0d8e24242358af7188a2e72093cb310dae2ea2005c3650555000e0698003035a049c7a192ed0ae2121c2f9813b000606b40938f430016302c35380d3090e15c422e836f07e2139c27b855105921d44609922b1232030c4578fa504610b2622e8a0b0f1e252411f853b046e18642f3413b880a1a4a005c0d3000606b40938f43090e17cc97686690ae21b14224813b0d26155c068866f11a6235c41e87f9190a086400b87c30e12002a09dc003035a049c7a1857101a6121c0408a090d4d020627382c9022204ec27080810846039c11f81a124e1049e0d6800301a61d040938571090e0d9c22e8c0b07e21a9c3e18551035e17cc59e866f12be2344469846308d622dc48a8bad1f76304c3b6875123562304940829d20f9049e0698003035a1d0424385f3167a15c41b386c5035e10dc3848c230d4e18fc22c83fb0aa219bc4af83c911a2234c231846b1f3222dc48a8bad1826049c14987510eda420c16e85cf17f6305c4ed43c9835e17cc337895f11a211ac7cc8bad0792313222cc1af0be62d94131860908b21f5c13f8eec88b33b8494d8ed6835b000c069922125da06b2202c55709ca19ba100c08d0f3d06b62b887c1090e30cc2f9878a80172eb430b92c280071014069926125da121c2f987c30402002c5e181ad0d26155c33788d50966000a005c5f308b21a4c2ab866f11a622b4266800b0d4d13363ad93128017029c22c86930be6155c33788d3122a2344450845f175a18a438e871f0e6e002c251c703261511669b086a70ed2308a100c7c301a61014930848725da1f0422c8bc301961f042f987510ece1a9c3bc856b0401029e23d845f043e029a065c45b043e11ec1f8836f2502282c1d98de91bca0c7c04680ca88b317cc3c244378be606bc23787be880b034c59e86690f86101421b931f06ce06bc2f985510cde257c468846b1f322eb492082850d2510de5ee845904a910163e18b3d080a17cc3e18437263e1f042a8849102422f0a21bc5f30f864c7c1b38bad035e11ac3df4405a63e2f721edc7671a7d0ec63a883df0f3d0db61f6928086831cac03142f386821b42155c3f7138a1e0c2d186f70dbe20a43eb8d790f3e4b2405682aa85071ea42408da305ca116c176927302260a9403c8801128509de27b87fe835b03b422f9061056208c4273861f030a21dc37f416385061bfa065c589196d031620c83908007117c10e836f07e211ec0018de91bca2d9425184050f560f6a005cbad0c7e17cc2ab866f11ae234445088d314220e741d587110e4613340058609139a030c06280cb047216640b8856f06da06b40b1401787f60a4c003801711ea0a0c90941ed881e4c420d2d07724c60692053c2e5014e170438a80d70136423a053c2e508f6117c10e8fc30632156407080a7087e0d1408e82f2800711ec1f8836f1bca116c10f8de9011a46ac0e381cd03562304151808503da05c494083b10ece10dc13b80030dfd1bce0bc86f285cf0c7418d843305ce09b40d083d68a8f17cc92a437386e6151a3f2c47b1f421f9412542d782320b5c4eb87e58c32139c16481c7047e23f40a980450465006622f80ed181e08c430c847b1f42093c0888019008a15940ae43738b8621b2111cce9013504860a6843d0445034e3e4812101a648843f241d38f1211e410e845d07e208141b783730982074c8678063039605ac6d391df00560ecc175831e8fcf21cc7cc8e1a8fcb0d3429647e1a44214b23edc7c3085d16a63e18a4289cb1394469427184e20b7a069d2ef01a512a62b2849b815a0572239c7c315b10f26083921281a704841a680d30f860f24217c7c915b10f2609084731fd62aa492f8ac301aa30cc40a889b15861c2462840fb86ba0c0a069c121069a03ec1b3812101f6034c04582c5079219ec24d8557085e1f0c2548b2a89371f0c52e43c98f862c7a07dc121069a034c3a783c90b52034404587c30fb6126c23380fa893703442ab864d0936042c3fb881d11a609040a181df0cdd1f6e3d192df102a1f6644d8c928f471f243e045a9811615c63e187c9171912a638487a28793034c3a78692824f0a4c95b83d50356049c1e4417388f24142069c121069a12a4069874f06ce1f24090864d07d617b42fa86a70c7e15c42b280210b521cb40b945a98aca1a6c0188d488b0315942b4c72d0e7912a6069874f06ce1f240908551050a234c3e1849b89ee193410b8915112e2e343848c130ffe49dc3a88569095a16042d486a6850b11e410e845f05ca)))) (q (q (ReplayFast.packedGroup 6 0x4ccc83f422388fe087c1728c8f08b6088c3ae45698ab615a40438ecc90df011c8f0486780de02c23e0c2eb21591e860fa82308a8f113c3d0432ba44a1f2419587c31b822b62156c7dd05590cae35081fd01921f2419545139212207c259881d115a151a195c867065611ac0d781350c8e1d9c3e0851325f91f066058dc10f810cae43385f308d606bc4af886f1212207c3ee881d035e085c323856b06562582437cdc10d4d151e4cc83b18eda151c1d892d090cf37041b346a1a44a1a823bbc0871efd1a862e586179b82121a041c613015647343d280830419172e30083f118e914de05b802a880703c420141fd90de07f43e485ca880702ac35041fd90de494c0fe42ad8a6e25820fec86f0192101c3e487c316462eb4196837d174e2ea424a84030c2e118c2ef836f0f060ab42d181ad0f4a07f43938cad10cd185e2b585ef0c9a085c121895f103a207c3ff87dd0a6e1732201c5ef1646193453d86170eed0606302840281ff060410840b99a2202e407f486f819221bc5908ac510fe1f0c5d189bf173e1d5c0058a788eaf17cc3ab487f90de1f245ce47578eae4902437d2251b8212d240dc4bb1ac24a64891477784821d5e40d83ba8c2f1d6453d45cba4a62e7225ec8a525bd03266a79221019212d63e486aa88e70a6c43141b18ac206c2180c7c90d8903266a780c884d70a9c8b78ef684ab0b64003933e81931f2406486c507ee03243e484970d8901d603a92e0840f10948d640c99a9e03241f78206845315044b0420784ae1f2406487c3097a081c54989711719081e12b87c1080e45a410386930a5a21c42b8419b9a8a22e2064c7c90452032412b8473079201743e040c984ae03220ccc555021a271c1dd40c98f9211cc1e487c904521a4c3e087c307120e8c2f9864108ba0e742aa83bb11ae1fe40cc8b6504d603240cd86a6819315ac2aa839d0be60eec46b87f90332234c456883d0ae2185c1718451028a030c064823902e217242c887af0eae12d48c3830084531f2412a825708e60f2422982570ac20854114866d09721a9c0bb8fcb101e204c45785cb0712121a2e5c8b70c9215ac96885e30ea214dc2e5876d07e21e7a25cc7670176182425d84e30f3908a63248229090e02ec01486a6845319242f9866f11a61fec56e822909721a9a12ac7c910fe095412b869284ab1f0c437810d0aaa25c43248669110219bc2f9870104aa02ec3bb488191a6235c3fd87f904ae2e340cc8c2f0e2e3f9c5b2487f8f860f24437c25715b121663b380ca836303bc2c281b1008a057242ac4610679152e2b280ab23990fbe23d836f25d60fbc0de88cd09ce152a0c4c1c703111c662b0873e83f33ecc95180e701b607e2369c1710e31144e0b8851289bb1d4426e44bd88b6101c10f847b06de1b4c6f28de9011909363be905e840f06349518ca101e6038430c8195049a3d14103426b84d612f2428c5f3077715541dd439b8ac20e6a30ec56101e21c5c53889b089074254025c04b0c3900962338024867b087c3d48483020a23c489e833d217d213e2b080ef02b1210e103817f031614fa177c01707f611ec10f80a91f5a06f49458627040e014429f82870d120bba41dc46b249d20e62b083fb106f1cfc06c879e906b1e0c2d1879f0e4e1cac0d348338ac203bc96648318aca33fa417c21114e61e9a416c565239917f62fe886e902f15849a94281850249f4402d29b0e6d20067a0916f24323bda198c847066114be0db9262870b113448a8384898b18341fe820c895713d425684aa857b11ec15e43bd8a5e404426283bc8fef210471347f1884644b219ec33d26791fbe75e8eb103be38ca3f6cd2109911bfe58e86ff16511fae00989368fd3028404a802a8fc31ae4965871a8db71b6c031442ba686018a0fcc1950c361864127824d0856045429d81f902dd1f5e2b2815a8f7f0ff4466438b87c20e2a3c7c375030649c23c5c13102ad1c7e2b0871e8f0b0d6c1a88b5082a70a4c08c84e713ae23d40e382eb0056027c0a9804d05b51c7e23d84e704961c7c0ac477987c60fec77e474da12e45bc0a9472381523eba363c3fd0d8d1c7e0e380ea8e0f162403146ff84c62c4a37bc52f0a62131c27d802a8daf196491945758ff615d411346d19fa6421a365c3e31f7a0dca2dec4f70bc5152e08880a90302081a284c4f7042a05ec2b585e30ffe203c4558925114648e43db854b0a9a14242de859085530aa478546c7838a18141074459888a1162314d329103914d630692c7031e14d4105419187c23bf2048c091005506060c081910055187e1fc92128bcf2e2c06a8b048bc7193c95f45cf821a114c32a85e2860f0b8c18345998136162623c829307f6023496a45878ea2161a2c1c1ab159115be38a873e8aa31d6c1014443a126110a181c30307c220f4365418588ba32840c2823f046d139627b810d0aa6193c4274459a1fa0f844084443a442110c94791f888872b6c2218ad71a9e47ba221caaf15ae2b2c8f782170b4644843c187210e561c9c570864509ee3c2c40e87ff0ad60aac56f4437954a2b4c0bd8acc826b034c0019221086e0f246a787211b82168c3c184430c46186422c872f0e561c9c09a881f0966207445684e50a8e05c40bc85510f922f322a8c1a70c1216b2272c3df07c60d242668bcc89c3488400184e50792353c27044e58f92) (q (ReplayFast.packedGroup 6 0x15fc09381fd08d64bf4785810f02e2207448a86090962206c0a58e9a824f06bc959812708c60f7c30185a30f061c9c1a4457f835e191c2bf81fd177a11ac282457f988a1bac4098ba7115e1332262cacd158e1314785881d0ff616b461740c7805211845528af715f63c2c40e88ad099a031c580412389c22a942bf866900522b342628ad1042e11ac1838123157913162da87cf0aa22b4a1d8c7c90312177c262832b0762169c2b0839b08c2031e30480c6867b0e6c19e45a78312177c2708d4f01d513164ba8205026a03aa1d8c5df0312169c19584c50762311440988af1a9e133459743b181920ec2262c5b50cd21f3c56984c50aa315ac2a845a7954a2b94270897506560e6c42a4581919e16dc38844c78aca02ac309882d004213cc2b792872285048e2b280210ade048a1d8c7c9164d0eae3ad919a83131f241d883ab098e22743ed85f30b0222740c4811306561b141cd85710fb603bc33484a90ae608641f282631dce3bb43cd85da8b0b098c10c44c787560f241d887410fb50ec692983ab0cd20ec44c88833022608642f7848087630eac2c085650156184c67f91cd098e494c334811323a617bc94583b104310eae1d585810b0a06c40c4856101de31540ac85a7025106262b080ef096212ec3049019031201c435b91268b0b0eac048c56101de4c6441988530b0a108c210842502fe17fc04846038efe1eea2ffc3fd0b461e0c80d43ab8f92177c6a79349026a03ac2c08ac715a2085c323810f09ee168c3c18a6b0e3a1c9c1d582ab11464ca456945df8c2625a227ec6470bde13f43374581a51e177c0b085b50fb602ac2b291cd0b0243cc13a45df8f92177c297c1610f8614bc5e145df879205842b0869b0b0200c438180d90556308c08945ad818606762d187210f0629ac3938e0b034e3d3404340c78c7a1ea423e85a30e4229ac3938a290c46069c0ce80c70b590a46310829307f60b6412a8bfb0521169e0778561109e01ac0ae457fa51e2b1a262c32b01922aaa091c0310e56048c15541cf8afe22ca041c0831fc106d61fe87830f3e020e0558831051e020a0a8c5a7098904560a8913d217e04540888715036a065403c81ce84d70a8c13545cd8c7a1bda2dfc4670919164632b89a28b131c4c76645738c3a205a2a0c68b0b110b5e38282d68973119c25c43ef8e0a0fba29fc64d0dad04d60eb81348a6b07f45d0452f83ae00a2195c37b06550f260eb83c8800713fc00144e183ae1382290c12b0edd06ce23c81b284430884356451397f6487c91789f4814b02947d3802a841302ac301856504ea057405b80e70d3a082416384d309e113f62f188d0890302ac24044fb81561b1a062c0c505fd131e1fe8534897b1c743594155a51e07f2048d0ad0122055225cc46f08d62eb2240c61307fa39620dbc1b70f1d10ce05784b083830ff40e0820c876319dc53142c587fa4d3c23c852f005502263058088856f3b6c7b585bf1ecd060e29081830415027638283fd013908d630680ab04690ab67d681bd07fa0ab430c818b264208ca156cfad037a1a02145c9750191027623d809c84fb4bbc1d1409d837a1c8c10788cd013a0dd429f427189fa35c212bc18d08ba08741b7847904e227a211ec23d0a821732102c5611a55074e0e983a28107159404141d38f121aa207fc11b023a03fa08bcf571cba0adc7b9402980520dec090832a8053370401440eb8f922ab2014c029026a0dec219832a80530dec19582c5005203ac3ed402986f60cac01485f5022e156c25c4117858a19a4089872f0f721f243e741138f921a9a014c1170f920dec1958029058a302c8b3817101d60d9c0e9864d042e1a9c243856b0a2611bc08988b90fba1ffc1f88205115a235427a879f0b2219bc06c84ad0515045e08b815787e20f6a08bc7c906f60cac08b8157058a095c6e081af0c9a1e8c2b886a702ee1d4c4078813116e12cc45783b11f75095e1bd832b058a185a0abc3f1040a462208bc02906f60cac162836701d7120439780ea8227117410e8bd907e2074c102847907662f7417581af03ea241414e876d10c503ae41485df0efe17fa06fc81d103e0ab43ff405781be1fa42ae8157022e015c01540df85d6044c27d80df018102ee411920280530dec1958029058a25d4285827c80530fc4014837b065625d405d82c50fb60f2408c876708fe03aa05dc37b065602ec12b4433858a1f6a05dc02906f60cac4ba82c50d261f6c2b880bb0c9215541d185f3085e302c3d1442f897a19ba014c37b06560b14014842e84fb04d43ed402986f60cac014856107e209f441b43b386de05cc00283b284fb1d943b0816581361cf2014c37b0656095c1bd832b04fa04740b2827d020e10cc6a787db0ae21a4c32485550f46114c47d802906be1a9a219c37b058a0caa12bc257085d09f61bd832b08fe488c13e842f826a1f0c4ba842e84fb0fc41bd832b08fe488c89e869306de005c3c882050eba156c1d04205840a1d943b0816b11ee021c04d91ac83e318248e4419d8c7a4db49b781f10a5503ae0ce80ea83e315cc04341898976157427540eb82320dbc0c4879101d600aa0cec63d098e067413e843303e216c42b989f883e3131c0ce91bb03e121fe8808ef68f830de42b4461b8c3649ea138d0cf02d503ae07587c0813f027c138443388661094505475d8162) (ReplayFast.packedGroup 6 0x188459e83670442058406180030d26155c10b810b09ee273441088d7048219bc2dd88c283ef1834013837b092603ac09a85710cd21834001869306f60864019847482c314b43e382c8826b009c0b080898f9203ac00180890e0207dc34987a3045604d43ed422b81d6000c34987010c8e009c172860d06c614b44ac80cf102a226c62889cd0e06041c085873706ce1ca4396847f034e0aac1a283c51fc107de92f80268113009c075800324421a4c3d1857125be1fec46980890fb60f2411581f7074508ae075800310a21a4a044c0eb24421e8c00186930ae24b7c40a889b108203343348089192614b2044c08909621c0c05780fb81f608620fbc5690ebe17e2013c0eb244212d401380eb244207dc3ed83c91f1e03ac00180270e02488411581350f4507de3e481f7244203ac00180270e02191c1158f8f0a5a155c7fd81130eb617bc2b5866f11a622b448a858f0a8a140c3ff86131a4907de334922101d6000c01387010c8e022c11587a303ee14b42ab8959101e1fec45088d30cde17b42f78113261e0b2c3588219081a02bc8d293050f4a3ec41e886e301ae054414c8737228613ba165c0cf073a14020fbc363004f488407580270969066632381f6804f4884075857105aa03ac91080270fb608ac1a982b502261d6c0bc85f501d60f2411580030aaa0eec0cc86f311a601fc1d188ad0c02165c25682ca856b0f240c3c55b096212ec304818709d601c400690190d6e4682148c0c30521009e3e487c304564884075802717a6155c51a82b5264e2cd2013d22101d60b8c115835305aa000c0138b350a4e044c2aa875b060e030c8ca908a860f190411b9129084205c497185c90745009e171822b06a6488407582170972009c0f9881d0e3a0e14381873485ab08ac07592210ae225c43d142c98f922f4a148c98d11b60eea118c3fd011a1e92115c0eb00061a4c3a080eb052208ac00186930f7a0b5400180eb0c920b24248854f07921a4c2da83f7060e118c11843078c1212ec27187a485930f242fa82c90c7a08c216ac74f07450b2600185ed0bea17cc11883a30ab617e425d84110ebe1ddc0d3429181d6000c92986928463000c3e18a9c8457000c2d442218c7e4d12104c81309660c2a09ac555026907de2f7842e83e7009c084846b0da1073e7c3864a83870b8c377413b80da075209ac5f30c8e1242075d2211a9e177c00187c901d628f452b9121251e0e8c0928a7b0db217cc087881d1d3622b4266813a81d74a3c3e480030bbe19a43ac81252242168c53583a30e4e155429087331d3a1ebc07587571d3e2b1c0d387cf078d03ae075855b026906e622083e106c212320cec6870ab6184c6a6418188820f842094127842e3c2c41088250fbe07ca069d097243e08ca001d2210005031e224826307ca0e62048c44f01aa08ac40a889b1032085406340038f9202440018301033a00a2063c2c9039e233a048c0910006031c243819d01a61584093873f0e7a00c43898598824f000c09387a3033a1f6c622881310be031c24380d3073615c40ba844d0cd208641f2826307321d443c486010f39049e0488003018e121c093852f060206043ed412786f6024400180c7090e06e406982910006031c24381b901a60dec1cd85710cd215cc10c812704c619b43008eec8373000c0638209090d02463e480030d56031c3508091033a034c1cd8561000606e41fd873f0e7a095436f83e883730674001809101a6031c350839b0ae20c0433485730432049c131866d037217ec77641b98cd2000c06386a101220674069839b0ae20c0410c82630fb60f949778367022605e4224875b0732354c42d419d941e0242077c215060d0246063848700074a3c06386a10372448404880c709321f2400186a1179e0e6c0778b0308c231144078f990a3a0cf459840ef8ac206c40778b310a3a207448a8721033a382c5ea87030a89024606386a1012206e689087c9177d02463e480911a9e031c8908b311606147440e87fb21fa0a845ea40918f9202443d481c30c0a19843c087b91fbe06e4364872708424464110823709a608fa0e1cd4f018e2cc45d48bcf0f1a168a0dccfdf084206e40e1823f046207dc041423d88a606bc10a856b02ee3f2c97e880f1f3222dc2f1823d189908d62118e6083e7191c0878580833709fc3f5874c818f48840634189886e048c34f40c7818e066c0148301046a031c0c487a303361f6c27085f30cd205d46228813096612c403f80ad03e60f9410c42358f92031c0c487a303361f6c089802909c20e6c2bb8fcb102622bc26686c483371f2411a84071476031c11a840705aa1584089856b0bde02ac3098fe1239a1e9467f875109961db4256819b26c508d616a80c7076208d408943b1818e1b140c484630f450b5606381890f4619a429683b1080e0cb408985ef090230cc2b882d5043202ac3098e5889031fec4698813115e191c2f7856b0cde153c0558fe109ba33fa1d8c0c703121e8c36283b108c6044c2b280ab004215bc8e680310dba023415544638bde15421d8c0c703121e8c33486470ae230cc3fd88d3076219b42b280ab19fe2fec94585851dd50ec6334866f0a9e02ac67f8bfb2516120410c41278ac208642b992ae824705d40bc8b00818f177c0c483b10f9200a4334864702461584102839b0aee031c26285f3035e))) (q (ReplayFast.packedGroup 6 0xa62108cfa804f009c1d780030052019c5d580271aea37f2033c22d004d00a6013847b037a4bac7d683fd15921864312806700521e1c08990730455044e1fe92eb037a0552014cfad0c320ff497581bd08f600a2033c003004e019c093818f02261f145f388711735063e7d6861925d64bcc1fe81bd0562130c0aac06b0c26083a093cd75004d044e0018067004e35d40b040678006009c1168a911aea2f7c23d81bd25d63eb41fe81070c324bcc0338b8b06a60b8c50f876d005300a41eb8075084641cc11b40678006117c7c78ffb05623e0c5e88bd7098605c4987856b0eb601ac451820f115a4b6a013d0930006009c03387c50bbe2cfa013d0930006009c0aa8067054237f2013c15500ce424c001860d031e18fc2338217089a064c08483590f8a049c3a183df07c22074410883d10960a8484e802717361e9c3d28515210e044c3b18be70e3a030c04685af040e08e20c9c003054205820aad0930006019c0aa85df1bf90556033849f2126000c0aa806702c31f1455141558006019c2338217089a267454d8a81021e055454b8f8f14ee0b8c1a883fd08fa1e0c1978f0a82ab15ac3298217119e20947854067a126494c0018b3315222eac10b8653021211ac0c98b8b06a60b8c1fe8067258e2f5c2b5875b22662f443209129046e05c4211842102c21d6c45683850ffe12ac2ca406780062ccc548819307fa06640338bd7031e18340db82450415019e00180e3263219040618bab152204240aa8bdf03262e2c1a983fd05c6194c226856b0eb6019c0b8817f001a44fc001883d115a0bfc2c982630bda3ea45b1406785c611ac10b8f83084610840338161903a21248b6824680cf1d6c45681610226164c74685ed00ce082a0ccc00301862eac5c582e315220d4c599846b0212085c2268bd11b061c2489991e90eb60e041c38bd7031e3a320c9c00302aa2f7c5d58f8f09162f420c1c56b0da61d6c45689150ffe16542818544804f117c110860d031e06dc01384c282ab000c5d5846b0212194c10b844d02aa2e2c1a982e303061f341b583fd08fa4cba0c1c46b109240220aac00302aa000c22f8653042e15ac7c78bd10f0625a484d85ed1f0613dc0b883aa82c30b8c226883d070505567fd8bd6824f0d642328cb50e85044e41e81ec81ff1e2473f40978c1a025a06fc421049d026625d84b10ab602648ae914309d5025e1fe81bd0326060a009d2bd1fa2025c49d829d053e004c48083690da902260c78221036e183404484c281930b9423c85c10136025e17284790b823f4414f86a301ae0c62048c63f031e088430680e108f206dc36680899f7e0702014c1bd220d009e04b81c08007049c91080ff02c2009c18080030052101c06f8367019211fc10f86930122116c38082e5191e0cd40f98ce90f46026c06780890e6d024691081270c92009c180802901fe0cb4089816101be0d9c06485710c260ad404887a281ff488401381270602000c014840701be0d9c064847f0d26142c34185710f46192496f80cd0aaa205421787f90bda07cc1d1901d020e436c07f40898e060222093c7c9251e083406f92210006295c2aa820d01be48840138b270d420cac1968b2f0bde191c001812702aa2cb4337832d165e234452b81250eb213dc2f18613192d055610680df2442009c593832b031a1174350832d165e17bc0fe800314ae3e3c3208a53052208e2093c20d01be48840138b270d420cac1968b2f0bde101c323800314ae2b9433784530332234c58c87fb10562afc59681710e2e0b3c0d640df81be155409340df81be48840138003060200a412081d30482037c910802706020554114424181be48840138301024e00a420381fd0d4207cc1e34229824215c20aad221004e037c1808029080e05540f9d221004e0c042f783db022505560939221004e037c18080290c9a10bc12b87a2824f037c91080030d25037e94780df0aaa009c0fe80df024e00a419483c6824f037c91080270006049c1d18701069a1ee40fe871d03e61f245bf412781be155401381550f92037c1149221004e2eec09383c68453037c947823b0f924884001832681bf009c0aa8229000609dc014837d07460cb4145856b092a193410b846b01be090a114c00304ee00a41be83a3065a0a2c2b585ef092a193410b866f11a23e6445b886d04520902145d22100061f245464277a442009c00187c9150507ce1a981f28457021c665420d804e0a2a100c3e310fa1f8c946837283ef0a6c3c383d881d70fec100408b820e2732044cc5106420eea013c0eb01124884089808b0fb60f2433480030d26009c2aa86490772086476685690e1a1502045c08906f6184c0fb840d015e4694045839283ef19a40759221043203ac91086130112044c0018693004e07dc3d182b506ce0834380857106ba08aa106d22101d6009c04481130c2607dc3d182b506ce085c32480030d2617bc2b5820d07760d7446985710c4209dc0b042b580061a4c2aa847f0d064b8c0b083a309ee17bc69284fc8457000c09a820d800603ac349810b0c9215542f783bb11a2235c7cc87f90482051c0d5807f07fa1d6c10681710b9107de324800301d61a4c2aa90fd0ff6234c33785ef026b283c1d1408b8d820b7a044c0eb011204d404582b50fb5022e07581350112009c001860d03ee022c380803908be) (q (ReplayFast.packedGroup 6 0x8b498f84b90bbe08aa25cc3fd0c260ffc0b48319055a113406785d306ce06f498788a30ff6291c10544b5815621fc416406980d21df42f444ab86ce10bc1c087c504524a3c1cd840b00060cf41ac839e894706f4909811b0cf9127e05687d689331aec39f4495884631e2249c2ad0f8a0a72248cf0b0459122e11689e3157d121e32981af0a09000e0018d5c8903000c949447580061e12221c0030885118e00185e688c3000c9ad444f800632c2217c003155d107e0018ac08827000c540441180062df2205c0031649100e0018aca87ff000c54843f780062a5a1fac0030f950f3e0018a9a8793000c59c43c780062b7a1ddc00317ad0ee60018bb48763000c5f543af80062e621d5c00316750e760018b0c8733000c5ed438780062fb21c2c00315cd0e0e0018b368703000c594436780062cca19ec00314b50cde0018ad6866b000c5e8432f80062e0a195c00317890ca60018a86864f000c567432580062f1a190c00317910c660018bc0861f000c5e5430980062b82183c00315c50c0e0018aa68603000c58e42ff80062e42177c00317150b560018b94859f000c55c42cd80062dca165c00316b10b260018b50858b000c5a342c380062c4a15ac00316c50ac60018af4855b000c582429d80062c3a14ac00316110a460018afc8517000c58542898006293213cc00316ed09de0018b6e84b7000c576425980062da212bc00314d1091e0018a40848b000c5d9424180062be2118c003176d08b60018baa8457000c5ef422980062cfa110c00317cd05f60018aa280f7000c5dc405380062e6a00ec44f02f90046008801d00a60ac2036c07b00da13b2106c5f10649052e08d82c2807700ec95e8479135a1ca4383804d8e2a4be201dc259016e013410e845f040e00ec064404d84b20a4c026830f01fb0b6c05b814b24cd013612c80b7257a0b9423c8207063200ec026809b01fa399c3b842078e061c5402c80c8840b1eac3d680628407111c1aa83e70b7d07ce2228811206904e677e81391ce506d62109172833717449874183825605a2041c5df03060ff41cd80828307000c0528b05022a000c5ed821500062eac5ef87251666043c1fe8b8b05c611ac3298bc1033602a494584a526be0a241f4882f066e1584306884917a2060c5eb419b80062eac3928b33021e2e2c171846b16c606a40cd834f1d463d248438a1f22b621343b6882307ea0f6208ac003014a2f6c0018bc1160a4bac6ba8fad0e0a041c5ef864517561c94236809d0c1a2f5c2848bd100062f04582844b042a100c23080030e0a2eac5c582e31aea2f7c236872525d6041c23d82ef16c61efc1a7841e814b496408a80a5036a000c59482a1000607cc5c1839b098d07ce94785a3097a14d20dac003014a496408a932b036a2c3457381f305422c2a0f9c00303e62c2427b85e312261da42a241f38006119c22382050ac20e6c57c8af5021e0d4417183fd0f0611f4535832f079e160c41d41b5822a029415081f309fe06d20f9c00324b207cc59d8be517d2081487e89e3176d07ce00181f316722f84102839b176a2e540ffc8270d6507ce3ad856b0652080a08ac0a5022a2152052c00303e6029492c87c517ce0ff40a741f3a4b202940f98613013907ce001932b0f8a2f2c5878bed17d613dc0f940a58c1a0ff40db80ab03fe159413a815d016e02920fec691046107ce2f1877a80ef01dc8a14029804e0e8c974802925c504d6013813483db000c8cf41d3800645220e2c6570df507060018b8b17a221c45d541bf800634720d4c00317164cb45e0418d831a06760018d068333000c37f419380064c5a09bc0031716479c5484133826604dc09f8e30831b000c5488a7706a22a020b4c027074605a4315860508be1e240e282c50d92038411b4169804e0e8c3c48027074606fc0928027074618ac0b4869d0c0a1b24184845f1f061a940c6418f80062eac599917f17bd06360c5817f04f100e614f86d4804f00e412b802682c3098c048403987fe00e2093c65f204500e6013803900064a3c3858bcb0f8a2f0201cc027081600e2048cc931016460201cc0030072009c15687c502be4a3c9ad8b3f01221884093909d0fce06e2048c003004e00e43e2815f055a4a3c9ad8be701222e6c1af870901a20c0c16682188123000c156928f167e194c10b809109ee386c3148bea82bf000c9478aa281230b9422f8090811310343d34039800600e45c58a9101122f440c38003152200e45c5808917a205561fe85b5029f184c0ce8392824f19041fe8295211a0a4c983800d05b2095412d8bfb23fe02fc299408987fa1f6448d8c130ea23f8201cc003004e0b9422f847900721d6c0448bd68073000c22f821d004e0b9423c85c100d218845e884f700722ccc1fe82170c563fec5eb85e3024e244c2518318824f465c7f04069a57a0a4c26a809a80cf113438491330832057a013c70b00ce4ad40138069173a26743e28ba280d3494c034814f024e019c01387c5256a18445bf8871156e2eea0a7c12700ce4ad401387c5150501a61fe80670c2201a47c6862b01c20074052412780ce267431d92b5004e2f0c0a78067133a009c95a8a89093e2caa05cc0030351019e3a08003004e019c05c81a90227000c0b08a90817311740c683fd06de3f8c10e8b79254645a405c406780062f043e285df1795) (ReplayFast.packedGroup 6 0x105c2a3404180820e8a1a4c3fb069115562f8817722763f2a297c5bd101d149e18783b102f60a72282c1a3078e110c75b84c7898e0f9c1f28318898f0ad41f182ca878f1204181832702f60f1a240c481098e0a42275c7ed195111c63c3872d053e1b9a235c471251e11ac1af836103a642741b1803a88d713ac233846a89d702e428284718476121409580b9024a042c23884d31d2511c6233846b021608ec242812b024a0f8c74a83fb089d11ae70f837287ef49a40b443cf8c9e233a058c0b100e213aa1bec4f710d6304a072c17501c90cb63e285268227044c144c17d244214ba089cd4f0226494c2354113822611c41fb846b0512155419e82150cae13dc785881d0ff61ffc2ab832906fa0cb41bf856b079d1556947841288e311c42aa860708251556144847108d60cf42aa83291e1620743fd8557a1fa0a841e7455588e211ac20382128a6743f47e7854488e311ac929811288d70cf4144824708d614cc0be84710a5f1f141ff44718a5e196426892b3035611c41d14533848e0cf429984131e1620743fd8c451b820ca2299c7b302bd14be912832888d70cf4235846f02be104a146c32305460a4c73e8e6f0d9e0a3446e88e322c6409c7368bfb1ce90a0e15683850a5e0a4414182411aaa080a297c3850a6614bc1ce453388960ab41f3802506aa090494784928a5f4484249446388c60cd2296c44708a20bba293cd4f02f911162258319088a0a42225c44108960ab2289c32b00660cba284ce1b0585055603d815500a513fe085810d0815035609580d4820304ac08080d51ce513962568cfe89c31c7417184e482cb15bc0b241bf821a08b209bc1bf026d130e0808e7101ab130c06a82fe89731c7439e43d386023d0c07b4155842a11040aa439383420f4c01540e59c7a039475a4155819a15d2016c0b912b20c62008c3ff01720c64016863f077604d43ad8641066a18640aa839925de00441b382ef1826142448941558c321c8411580b9063218fc1dd83370c820cd426688ab116a3e64450880d0572089c1b384b9056900b61ff861901720c64156802d0732283c19b8c45101e3e64270402d8c321c84115802d07f60ffc05c82ad08a605541dd863d066a20ac4078f9911420e4c19b82b906ce12e600b930f04590e4e22983ff1056206448f80cf07f6184c0448fb10ea21d8c6fc8c130e060bbc04784b882ab16d418c82ad0afa1d6c321862d0bda1f3c8d2855b015e0e4c35f84f2805b0ffc30c80b906320ab415a802d066a18f41dd90fd101e204c7cc84b309c20e641138155066d13861ff84ff09c100b630c82ad08a60ffc415880f1f3200b427f8366805b0ad41ff80b906320ab4016847b0a260cdc0ba83e5010a093c0d590c68a2711ec22983ff1056205406781bd0c26022c129402d8c9e19541cc802d045514267cc84fe874b13dc1d244ffa4061244953822a89c34bbc1b3444993ae0f44347439184fe425c023815c871b1abc1bc81d4844f05e42f8830a80cf183404c4033871a04ac09a803305960c641488b4108ce11a42328381061e25d429a403380ce04ac09a838d044e138412d826306be46040958135071a089c270825b04c6112441f883d0066217c43a828b09fe0e4420a89d289ff096c13184ff05e204ac08080d10a11019e0958135071a089c270825b04c60d7c0334033825604d41c6822709c2096c131835f09fe0bc408080d10c1a00cc74145098b1a162c3098e850fa23a22270c35f1e2e2fdc40a841710822892113c2f1025604d41c680d1035204dc15680c502f60eec289812b026a034417881a9026e13fc0808e82818b11240628226871b0344178812b017204d4284844909c206a409b82ad071a089c40a884123010e361c687f72301138628483e109c21476947909c8a13138405c83190a0b4a3c27ec7c5061d138627f82f1025604d408080d1089e39c226ec2c90a6a0f8411640d589ba0fdc06a828889bb0344066829483131be43f98730824706240918afa89ab0b6c1e282de88db1354116846d04551356234846500f5134e29a83590631132e19a83590489131e0bb83248987033c06880f689571f1403d449b979a033c5804257889e0ffc209835504ad11ce12d80cf04b110062ae849a86d30c9c1f082ce83cb3b7472f81df1ee9076676981d91d85076e3f781db03b2079476841db9c8a076c71a40bd87f602f21a5c1a124c600aa0fac1f508010b1e3e2822084cb014c3e282ee81970fb41b7847b043e116c0658de91bca1d8404684731289062e132865f0c760b1c0c5853b12f90ac62f882b0841305d41048abe862f197c31b42b187c605e44d340f7a1260ac2062c8151026210442f80c481cb3cfc86c403988d60424368874280234c7c97780b906324484115836708de196400f83350256480c1a3810b10420ab43ef821d08be4c3c93a822d0e3a0b9423c803b12760d2c7e8831706d2004499a8038803f4c7c19b812b01720c6426180f9055a31144078f99003e0e8c89092ef0456480c1b3401fa63e0cdc05c8319098603e41568c45101e3e6425580f701ca1c5c920836708f606841278625003d130e98f84b70956130a262c47b243a0f042fb44c39f1e0ab2255d31f01720c6419b8c45102622bc4078f9902560eec26683a322424bbc25584bda40608aa0a7c57d029d12e698f83ff0172))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc2fe820b04220e8c0d580a319aa20743fd8f170ee6132a0fec11b0c2602ec0fe83590f8a25a403d41fd826a0d9c24582ac817702ec1af8361251e1f14034c05300d209e205dc12b02be046c1b383fd0c2607f4947822b06fe04dc32c846f1f621e9406b876d0e6e1c743db80bb12550dfe1fe8069091202221bed2e721f90dc604d84a086d3009c1d1434b95d20d5c57b428982560bec52a40478086011c24a418382560a241ac8361169d046e92692531a9e046c0958257017210341a583590456060c219814f8776283c0a741838256046c0c6818306b20ab4265866b00590d2e08d84ab0459046e926811a823b08ac1b0827881170cd415680cf0256057c222882b102a085401a901d0c0a022a08dc3fd074e11fc929817d026e0b941338613037a4bac238820f04162b2408e811b008a035c0fd915b0e6d0d165de836116ad0d0e228826307ca05e43ad926d09990cfe327862e85b7208441188250fbe24ac16d87b6867b03340624339a09235840d142d18f4e1e94168873c865b424c1e4432989220d9a18fc45308a203da189c2b5059e0bf6166802505850bce205802504610b9e1d887c5077507ce3e2830707ce07ca16dc4f7119e170c2a642d18e8a1b6a0dac42d23fa06d2144cba7151a0d5c5af4287882a3f7213dce1b070907f634381fc840311041004267a0060a220fdc47b072500b678b802c83d311ec1a5403986a600e207fc47901fd079e23392fc8247048c21b4137825604da0c5c45d0f4105fe0bf818a814b1214052414b829627920c0c3550301079697587e4826b04ac09a41e38d3215020f0c55b1035077e23d82e683bb11043654167854620020b1c97505e504fe99f82da82670c9c20f838b059d04a63b890e6817f11d42088355058901f6085810d162101562b5837c806b0ab419a8399077614bc617402b86ce30bc004d0d109210016002803509ae136c015815b0225001626b80090686001439c402b8d86015403e84d70dca3fbc83592d2800b1b94879813323a6148c0048339067e00d40028055137a1b0c37281dd0056188c05f8129050e0c4413d412986e20c7c956402b800a058a004c13323a600d400482d1000a01544de86e50d8600ac09f81290a2e43dc2eb81670cc632dc31a86e9050d059e0998129024a04c4004840123a504a63618009006a04cc8e9802b027e135c26c86e521e61b94094861b1c1614c42f284f9062504a603e80b70bd604a209fc6390a4a04fa015c6e50056072c879402b80aa26f409991d3006a001426b80090dca01f401580b702ce42d487981dd8bb2177433941678c7204fe2008112826707742cd8133000a01544de803509ae1b0c0ef8343067e0ce418f828702ce02fe4de807d00561dc405f8113027e18d20b3c16713161ce20efc6e500fa001402a89bd026607742cd8fef006a135c00482d109b6077c015812906ea35b20efc0b7017e18d409f815d0225077600482d109b6136425d81e0826712ec26c800905a2136c2d281e0806b135c26d8b17006a04ac02a89bd0dca01f43618005026602dc01581dd03be34140f185190fa63fba0f1c5790af601dc2ea41df80aa00d409981dd0a4a01f405b80f903f62fea0eec12b088641bc0c19062827f1b9403e865b1fdd04ce26d84d7074100d626b84d900120b4426d82fd006a04fc0ee81331df904fe01a84d709b2002416884db03ca0ca409f8f6103be3b620eec26703cd00d617e84d709b2136c19681dd074200d413381e903c63b2a196c4d709b60e8426c8035027e07a47824035806a0bf626b84db162d00d626c800905a2136c0f3803505f90ca600482d109b638fa17ec2671c690bae19a835f05fd0b5e16b8b4506be2d7216bc35d06c22e120f0c21103ce110a0ecc1d91c9101e603c840883bb07840f481dc83c3398c0f08e36851344048798344848f11e4247422585ca1c54103811b13f1075e123931f03ae19ec12341d781720cbc066822503ae04ac165835d010a481c738424781720c64123846b0701091e05c8d4f061e02e4111c7c50631048e0eb812282c715b404341538f8a074c1f3822106b61c2420b4119866e1f141834103898e0da419b404ba442046497592370512088c0818119227a11fc7d086450c32188c25389d705ae054c38f844302c61f441758399055a0cd417784630096085427b8709048e153c91591b50ea215ac2d883ba82c748dc08c871f0886054c1448223020644f40b182eb84320f9c77e835b03a5058e144810305d6012e91b81190e3e0cd4144822305de0b5c156847f13ae040c7d0862702e2012c810880702c61d4421284490a3d0bae40183b70e961ca40b542898206275c91b81190e0a0b5c0a981cd038e1c7c2418443098e0a2418c82ad02ea0bac3a681a91d910bae2b28684851348dc0a9870502321c7c22184c713ae0b5c2418103227a1f1418793090539040e23f811913ae0b5c38f83c30d1e0b9417585650205091e23f8119048e10943a583450e520fc40b583d10f3d091e08c847f1f42056c0ac86270086058a0bec3f90945057e05c81138226370414441138ad2044c1ff8135065a0cf4194824707c611043e2817d2242057c1bf8413024a009408782fd04ad0cb62b4832d07fd031e48c817910be031a2b4c741022515760678c7e8aaf4a7c8ba45478e1e1c9c39d441797ee) (ReplayFast.packedGroup 6 0x1bc41fa88c911d100ee009855b0ac6159405b845f007602d409780c1009a09bc09c82bb01f903062b285630026156c05b803b016a04bc22d845f0846041485b849307f635b409b9055011a450c37e811d0ed61e5406092f3236604fc05781bd019504fe0898443033e48a40eb411da34a1e9c221860909024d52060c3fb0842030412540cb82a213ba060c42320aa109484183d112b609b406081fa816f02dc097855b0076047409c83fb019504e6343868904de19d439840cb816e04bc399811d0ab600ec2b281050ab211ec21390b7019604dc0468de9079a092a09bc79f0f4a18243b5412f88f6156c2b284270e6e1c3c38a83fb01d602343d284e90c120b7c3a4898a823b156c05b803b08f6159421392f32366047439b870f0e2a0fec04685070f4a21dc27485c1085504768d992f30e66047412441058e4e167a05bc55b0aca004c2b1803b016b044c00ec12509fe3a4a009c5650ac6044c2ad80b50296004c39b801d257a1c3c38a83fb011a1e94274877505be10ac34b830d0622170423d8125025d00760a580130e6e1c0c2b285630226156c00e82ff026e041402980b7142a089c06a819b082104de39b867b031a057c23c829325b23e7499a813e803b004c0a5855b0aca158c089801d0cf60bac0c6815f01a2128496c82970519007639b87030226007405bc017031900761a982a30176110c9128227016e082c122817503920072009c5650ac6044c0099221026d046e10482c48027052c2ad85650ac6004c98f82568027044c05a811b014e004a08dc15f05ca11e47f98fd1022602ec221925f0082131c49d93352072219c0cf8139078a0f0c2d1800103b21ed408d422787e60a4c12341df863a0ba41fd808d03bd004e23c845f05ca004a112c49303ae311440a889b044a1f142ae8220844b157419a414ba442052a10fc2cb06ba0cba105cf43047609041a983d28413324c12c414b8e3a156c2b285630226153c0a5872f04120cd411584f7041a082c1b3420d802e0102105c65502163ff4901420982260d7c1b082190076074a0a5c5650ac6156c08980bb0886052c0a1811306b2060e6a7814d88d6102a0a5c5650ac6044c2ad854f031a095c265871d045a13dc2c8836708f6052c39386650b3e35f4026414b8ac608b42b2815f0e3a044c85b846d04564c3c32a87df12521edc3b683fb0f4a1e7c274860905ee1daa08ec3fb0a0d046e08e803b0235050e1ac84aa823708ac1af8052816f075c1658a150521006e09580b7266a006c2a440b7825633d479a83a08083060c0fe820900820d841ae80b70235048e97783a3044e2024266411b8a3604ac08d8b7f086a03dc18f8add10320fc448f85870f61046e611827c816f0824020836103fa060c2be80b70236087c12f814b05f6050c5838fb70caa2bec09183e5089a1d6c32e87030e2e151457f89131232246c2a984b310be226c18583950836143a0a5c0b7043e0534104818315ba206448f8815113601041b0814b0e061c5c2a2855d1775052e32e81fc808308240fe8183016e0834020825f15d205dc56e881310be052c112845b04162d52112c2e508f6087c0a1843e8297114c172847b06d6108c1b7837716aa1d6c11283968083060c1068b4302962ba496f8813115e08240fe812b00822d541c483f10746161c702404183064b7c40988af041207f4095923b099a010416b414b841a2d0c10481fd030602dc09584350c762d5497782510296034c1d1801518461c2417c800d05ad08360fe835f041a0a243e28b48841b02dc10f814d03fa02dc0c1825f05f608343e28aee841b0bec10587c516b5082e28d8532841307f405b811b05f6082455987c5157508260fe80b70236110c2af836106ba2af438b850b0dda052a0fec11b03fa0b3c1b0833683fb04ac0af8137030602dc26381fd056a353c3e2811c83fb04ac0af8361010a0c64053844b055a4bbc10683a2830702dc08d812b03060d840fe813702be0cdc05384c7063202146a782ad02ea4bbc08e8215218e2afc10483a30caa20642dd801f119e0cd20fec18306c202dc23d811b043e197c105825f062e2b4c5808143010a3edc1a2812307ca082486385ed0356094c0838671179a154c0fe414388f610a43d581428417197c0c1835d06c218dc5c341c9a46215720c1c0b70306147415a41838cbe18dc3468b5f0f8a2dc20a1c2250ab102de05b8361089e0d6432f87210f8a2d4a05bc0b7089e04ac52a84570696197c3908b65028616ac5ae41438b9e2d2a05bc44f0256295422b834b0236082c32f8357010a02dc5d280cf188220543fc81430746072431b81828393114c23d855503560dfc1294143a43a041c2a98142816f113c095804102562954227845706960d5c229811b0416021432f847b016e094c1bf81c903050dfe22985f1041a15441ef911d173907261e5844e816f04ac52a8717089e157c08d820b035607340e3855503061bd42e681a1016e0722108c6e121e613c2105ca6115660d5c56341fd9602126c2298529105506de07b835d04b502ee92980a38256057c05d84d30416046c309818d089e07f40b88135055a05ec1dd822d025604d415683671f560fe40db85fd04220e8c0518743103a1fec01687730669082e0fe8171023604ac0af81350176113c269818d0c260d640018241081605ec1dc8fab07f2)) (q (ReplayFast.packedGroup 6 0x159a09cc04b017e0a0477281378f8a014c13c8263061d04be08981350886190420f82cf01a64c6c193411d9e86012c08b84e703ca061408886190316039c15e4117856a0bbc116834f063206a477280d3245e45bc90c863f022e1d6c1dd411ba04a00bc970410d803205a2065c0cb014901de39e807709d9042e3c4879c81ef02fc11682ef069e0ad205ac5df00134a3c00483df042600243d98039098e0a8c3c1912107be02946a787210c8a20d43d283c7034617b475f80b507c60e04192823d064100263d980911a9e02946e080090006111489080f7188a0e7c40788131f3222bc535810b08160eac1aa85a30f061334161872706920cb2085d2b31e1608c207bc0030a6a0e041908025090e0d54192812f0595002619b83670632002462240cb82ea075a052c0a51b82042a052c29101960e1408d810d01ee488415680a50606042c141825b023a0e74158828b025f0fec41a411da242042a052d221055a046c05284fb0235032e91080ca8237042c6a7838502264a3c120810924421274156410d823609040859221055a07fc086411ba51e042a086cd4f0709042e9108492820b1c0c304833900c10016278800509e50406010827500ee152a07ec01307d10396131834f02cd03561a78ee481a3075c14840c18f66024601d803921ca110a01cc0910076448421783090182107c947840301a2044c413803881a3448406884772446002a068c337080607fc21740c18076024494784430736100c092931f085e044c08483bf066d02466a7803b860e150c22140338aa60cd2016c5530441006e009801b005a00cc089402d82be044c06780bb0886075c0ba85531d76155c73c401b82260cd400d84cb251e0b1a00dc15f06560cd400d802d0ef2110a016c3350c2625a4163401b805a006c3098969043200b4089801b0176057c1fe80910076154c0c88334812300b4089801b0176004c0af809107fa1114060833506560f847af40c1822602ec27b80cf105620543fc889b0292144403f84e48123004c016801b02be044c05d82ad04b60a54148855307c2024205bc113017602461fe8f5e80fb0ad423582c2803700b422181130026006c6a782250e061cfa016d253005900ee2a9832a8067154c781402da63e004c0af873f0062110c08980c10fe61c6c0db821f093205d462288151026226c259874f02360c2c2f68ca8802748842b285630ab6004c01d802d006608740898135088601f4048845f02c6029c089846b03d902462b1855b0aca044c009803b005a00cc0af81350886131c03e80d1016e21e42a78090816f064c05b40d182be110c3978193098e20141a689751dca0e8c0128198816f123484e81d308d208840b0830e8123110c08987f91136046c042814903a60344163407d8ac615940898013003a156c01685650ac6044c0af81350886004c01d80330a9e01f412c824501fa02140868ddc80fb00ec2b1856502be156c0168113026a110c2638013006601f404282cb05921104232848d10e622849878d4f04f101f601d85630aca057c2ad802d022604d422184c7002600cc2a7807d1a9e11b40488107028e1fe443c84470919024608980911c5d01f601d85630aca156c0168113026a004c019854f09d2137c862807d012304346a784aa80fb044c0a38c831d563aa43fe921d0746193c2db88ce8067044c2a782b5066a04d42218085006606fc11681470fea3e644508491261e0d9c6a7822a80670ad4089808502be04d40198367021638f48d48e928067044c05382ef03520242016c07d07fa15942b181130ab600b40198335019e0ab2019c5630ab61594089803b005a11cc0af80130066064419540338ac6156c2b28113007600b4239815f088a004c067829107c200cc1c2827b08ce32d2019c5630ab61594089803b005a057c0098473019e0a441f080d50186124c478813d1eca0c6c286900b1eb900b603e85630aca057c01d81130ab600b407280b704b200cc16240e585de00cc19a40b78ac615940af855b007601f4089802d0a260f84080402d8ac615940af803b0026044c2ad854f016e039401682ad052a0a4412090a110f60602016c15f022600b418c81bf039d00b60af8445022604143fc8145020e13fc08e812f10ea1fec016810d048904be07e848d2142137208ed13d08d9041640a8879005a03f61958181048903962b285630ab6004c01d80b702be044c2a780e5028a1fd43fc8f9910f21404156829104f606e46a784690539039617285630ab6041c17680fd01ca0b1c19a40fd85ca041c176849281cb153c2b285630226004c0af8445105620543fc814900fe226c172807d08f20e943098a0f095a099c27740b782be1114089854f04b20b2c15a825b1056203c0e78f99020e142489e821880fb00ec2b185650ab6110c009811300fa02dc156846b070a032e6a78492816f110c0898473010a057c07281d680fb110c089854f1ce23cd47e6825904b608642e3928f1a9e01f201dc5650ac6156c05b803b002603062618112816f158c2ad8565022600ec33d8013016e0bbc19a81c11926227c3fe884510ca289408382e111e902de2ad85630aca044c01d81350886004c23580b70182353c18040c1a2420e8c089844308d6353c2d1928f0306000c2708382816f11ac3e281d303da0884438801700f500ee33d803a816b) (q (ReplayFast.packedGroup 6 0x442c8d586e3007d00661f6847b0032442c14d8001009600fe00580fc8033000400c8111093d00661f6809f0341005623d80291e8600040f284e7022200540c282f5038e00fa00ac02907f63d0c00084e7005200540e3823f095100567a1800109ce11ec12786230c3200541198f37047d00567a18001005202b4014802f1e86000400c92ef08f6014416e80152202069426a8bfb002613b2028cf43000211ec127861909ce0794014823f0a7608dc02884d5046900be23d81bd25c60154017802906d202a41fc884280ab0fbc8978000805f488408a8000804f009c2f8817908f60f8c26688b5101a049c0f74027890a17c431680a5005216d42be805f0003057c0008319001613f2000c02702be000423d802f002201ac01483fb002e01541d181d1243a1e2487083c1098a46cc11a82990a6e08e201ec029002e08b4089801f0079015601783bb004e0cdc0bc875b25a222ac4508847000201ac0148017045a002c1158113261e0cd400f805480d70eec05292ef07461f3c2a84055845a044c01ec2ef031a451a017c00b005e1f141d8402f804e0004089800b0f8a0c1c0178123213900be005802700021f1418381790eb6044c00b83fb08da050c017820106d622d46b684cd074500be0a187c5076202443ad817903b9009e0af800b05ce00e40058113026a0294013802f21fa204c457817b0eb6283c1d1856b0b2a12b40098c72805f43f440988af101e05ec2368215022602ec3aa8219074611642b5822b002219443ad853310da165438184f5095a140c009852b0669009e0af8113026a029405d8001001605f4013802f061e0ec413c845907c20a1a017c7c5004f000423d815f022604d4005822b0caa0ff40a7808a8003057c089800b004e0e8c000802f03da0d9a017c00b05ce002c017803984460c3a017c00b005e11ac3e28a0f007500be05290fd101e3e6400584bc800300bc1dd8319022604d419b817906ce009c1d180110eb600047c18ec50466108c210845f12b63acc0d4878907f60f5407f8299045a41c40848e8a800300bc000822d022604d47cf831907761d6c19b802707461e2401c807d0436021472591db1c7206a422f82e5040e37c201cc47907f60a4c00381a48003044c09a802f06320eec3ad844d00160cdc0bc822b06ce11bc01383a30646042466f811f103a208442e884b00020f7c3c4826880033a7c1918e95072a1e5c20c80010f6a0fec12b8332805f044c09a803c804f00bc0138039007b002c0f68113001611ac02a403980160c641dd836704560cdc15c881d115a1332017c11300160294017831907760d9c1be822a805f002c27e800b08c2029408987c50452149c1d8846b0ca600ec0f3855101760ff40d585ed08b2083c057909c801748840018d4f0016057c009811322421ecc01c8d2b024a13fc0598e9306b20532005c0130006044c6a780bb1a560072001cdc12242040401e800b269214b48908d4f0f6611f401c8783251e168c38e80b300060cb416a832507720f8c1544003800600bc18083ab0702102c1a885f107c605e4266875b06860b8c17e88ab0c2a0fec198402f805e0f8c158806b05520eba017c32f0a6a00bc33f40b386ce0eec1cc8319045a06bc3ad9313132620ea03ac3bb07320c641778343056901ae11883b90562102a005c0b5224201ac6a7800a80d70ff424b80b4808b0b0c10b804480bf1a6c00984a9015a056c098807680bb151c1a0873c807b1c841b28619181e02d201ac463006900be29a8351065d00a6014802f007a01740af403d805e00a401e8f8f023a06c409c404180820b3a02ac7c5007501061938263083d00f6009803d00523e3c7a1802f02260104097403d805200bc01e805508f6017c32080b318aa01ac8948f8301ea108c0d082bd03b6188c3cc816f07ba01d4006406b805200bc01e805508f6017c059811300d6092c09680f520ed01ae014802f007a015423d805f01663154977806b097e1f540d0837525e6034c27882110bd60f72069c7990f361f02035c029005e00f402a847b00be4bbc03b405f805e044c01480f3225204fc03585b280ab00a43208f8f01a63d0c0178113008200f477e8ee5098e04cc0d4403d837604d4089402f807a00a6017805507ee197c31d802902fe245c7c180e701b6065406f4055805e043409a80550296044a02ac02f026a044c025811d087207e402f8d0b008a015478480e105fe0b541978411075e15ac0c0887d079d0386384832b048a0f841fe80e480ab4a6c7728d75026d0116165825904ee0b14166864f0eb60152017c443008a03840af8019023a052c0178efd07ce065c84e402f808a03840af84e7030a186408d813d055e0794088802f031504f61e185e082370384022815f1e86065c10c40e1886a011684984431e86131c09e80411dfa011409e812b08f603cc7a180410886038471e8085056903ce017804322e2092a070cf43088604f4020812b008a051c22f80f301c20af4332811b1c7a021410c41479e8604f40208045212e3b946a78136827b01140a380ed029204f20a5c04b017e04720a4c0e70839051e8498112828b004c7814045a126011209fcfa104961864119838f025901167a18045022601046a780131e0600b43e28032808b011400c813d823a353c09c40458cbe18ec90b891712fa1084088825d008a) (ReplayFast.packedGroup 6 0x12ac32b802d101e3e6412181ab0c3e086400083fd022600fe50784b4807b484472a9074806f03b4441815c800b004c05484a52516184c002403387e21df43b0879e805f0a4c12a40218002044c00982a302b6056403f8043002200ec00b8715006e037418a80c8803b4c943ce401b8ece0eea00cc04900410046932873e8003488400c801b003200fc115846f025602e418c844d00022e0440e87fb122a004409a80a5068e2afc617833502e2030c0f040118256006401f822b08de2e0440e87fb01720c6400e82b5002200040178103010a31140528041002600cc01e8e4280830064095803f045611bc5c0881d0ff602e418c8c45014a061c000403f825608ec00c800100264a3c2d1872114d614843938623034e07c4019403d88de19643048187007a05c42d9838f03d601c40d790df074500f61198f8308be426200cc03d017213f4006803d03da007400c803d1c363e6443981b9043100f609583eb00010066016846708ca4a3c00c402d801a118200ec00d025600740af802f000209341fd8835007a1e9c3d287630eda1e1c01688f706e100b6095812509fe063c74a846b005900f609586090001007609580010c1a02243a88767026a0294222801d0e061ec448e8f8b0da62afa00ec12b00021834206915502560004306840d1f62023c051800d003900be06083070f8a488419b402d87c600341c040299c5a0ae411540278f5a10ec21e842907e205ac1d94021809e057200fc03105a1006e006836680330034205401784ca0d6c772826300710056174808d223d00366a792210036003400b801504ca0d442554015802e0064006801b002a007c0898081014a09943e2807b00b6088200fc00d017213f400680270032110c00b846d00360dcc43a883d04ca1f1403d85150441005e01380190886003400d8017005208640a980a48033006c01380190096005c089815f005207f408180a504ca033408c821901a2032c13180c48033006c132801f022611b4006802702be00644e98875031a00543e28021030e029200fc01b002a09342b0801f04321cf439f83fb10721c4c4708767241d007e00d800d054602fc00a8081088e02942368027003e0f7c1f884fd091a15cc43a8ee50ff63114020401f802a006c126847b0ac21cf439f80d90e262384431826a801b0054006801f02ae0c62006c01500360bbc040802902260fec00b819d045a003419a917b0ea234fa006c029002e11b411580270052005c1168015010208bc1cc8651001a1db401e884b12522182006c02907f618fc126879f0f4a1d8c2ce85a1005e108c1ba823901ea003407181cd005900be014847b20aa0f541eb829b038e018c043800d0d69007e1bd801b0a5a08ac00a822f073219441778027066e093423d80a5042a311440788151242210400f802f08da08b4171886906d600fc39287b70eda01342b982b503520352026c5610e7a20e439f8633248900fe11680a506f614b41778113019a0414182402f866e05d41bd82ef0096005c089810303fa06a419e401f804e0cdc0528c45102a210400d82ef08c60cd4384801f0096005c07d8112803f11b4077822c8037009c00a824d045e216400d81130096020423680a5042a007c221803b0e061c3c06b8715005e0e641158319045a0cd43288c45101e2064490891f26161d4439288cf01d61edc2dc85c5080a0ad2017c08d014a11b427e83e302ea00bc55f83fb08560a6c409807f07b212cc491403b80261cfa017c175157e1fec43a8373213a0d54255402da5ae07a200fc859049a158431e871701e2187437a90b5077a0fec0d081f68037009c00d80130256007c38b801510b208bc23d86f50c1212c425d80611aca02c427190950a7a355a00fc7170052117c07c804d03bd006e00f801510b2009c009801b0052029c1fd8143005a00647af402d8f8a00b200cc7c50031006e095801b0149007e013802f045a11b400f8335002a216418c844d045e04ac1d1822b0ca2004c0df930f0e4a228c3ef84af122a24a405287b700521db41fd873f0f3e1c0c3a8930a805f007c10680330289009e00a822f08f606f4306809d02260e8c05d8027005e0b94133803b0132044c0198013056d00ee08982f102be1f14187806907c2019c009802d016d00be01380150c1a02741178369014a044c01780c3019e00ec25b82c6807712dc19a402f804e0054306809d045e0da40528113017630bc40a87f9005e08b40df90a10282133c19a402f802a08bc306809d06d2029461788150ff2044c05d87c500f60d8c8508220804f009c00a860d013a057c1178369088a0294089802f019a0992017c0bb185e203c423802f0f8a08b48a382ee805f30bc3fd8875102a2104236830f045601ec029848d081e070a013c097002900860aa830e803300ec1f1830e802b4884017801500320f1c01083bb06321d6c19b8001014a08549778399067e308c27b87030e320cd2010c0010096006400a80a5005e002c3e2805100760ec418783fb07c61d6c7ee802706d635b41c34019802a0294017800b08f64894000801900964bbc27383f1007e06ac02883f1001611b400083bb04560cdc11687cf073219540bb872500aa1edc3b688c1121e008202ac56b124a249c45687dd0b263eec3a8917880a311b43e2821900f60ec41aa81f2807f4894000804b08f6)))) (q (q (ReplayFast.packedGroup 5 0x1d6c063401987e20ff4003829f251e488400280130e7a00c48ad801b2202006412680d700c603a424c84ed1d2201040d44019800e000408980130e7a006c002915b07e20ff4910928f0e060064142884f0886010403a401b800e000408980130e7a0cec002915b00620f0c1f883c5053e4a3c910870300b218043ce90df0d72069c51681b30032117c42787e08033008400f4007805a0004089800700121be400d872d07e211e4009860105561e7400e837707ba072c00c84f3014204a43f4401987e20ff40008113000a004c3ea81312016015c00c84c8805b4884947800700121be400d872d07e20ff423c870300b2004c0068667055600b4031820506ee0f7401787470f3613ac3398ca8805f0034000811306f20e3409d80730f1601b2016c005002600342b785890d7a110c022801700e9006e00987890f32023424c84e28013004c39e400788f2002400980070e7900263be92d4800f4884947800501361af41538218800b001c24280090002044c002804080130fec0008113106a000a003c03b0e0600040898005001a0fec00380a5003619ec1b38337001208ac18c801f08de4acc1cc87890bf61e9200fc0a5077614cc18c401b80660dbc1fd801f005a378400d402d87f600ec00f82d90536021c06b8293000e029400684550059007e009827300360eb401880ea80370dbc00380a50002044c01d870300b20014006924b066e007c00d8abf101e3e64194401b82e205dc00d836c803f11e486780bc800f0fec01d870300b2001c1b7845d003e11e40f18293219e330c05e401f8002044c00383fb0126370422e803b00261cf41f48189053620e43188a7305b1001e1fd80010226285401d87030632001419b80070732308c1dd88350c7e09340098031005e1a1c14d801f01d6483c2d082d2805f0fa406b802e800f000408983fb0076004c8908789000e1cf43cf87a50bf642dc99240078f120fec07f829326820dd4003877080831f14014402d88c600aa014c307005201ec009802d05260fec0f1873f05b21cf435e809a805b00040898013060e00a403d800d0452195c223802d04f20f9c020805306b600942df838710e61e247cc81c50486041c0d584c1002e21bc0084041860e00040898013005201ec006822902ca0a14090824d014a00841e3810724860712014c00d0452111c785881d1f322454439820304f200a402980130e7e15bc381870f114e03aa014cf0b1042212c009810f005a0d4425c9086804300340f680a50002044c34a8657005a203c7cc82430356010402187c5060e00a41c3878913de1304010909c8087203c7cc8f0b095501064078f991e16) (q (ReplayFast.packedGroup 4 0x8c3b381f504e1006600380fc802f00040898095000e0014009890f0e79003e00f8017000e00641f880050026003c00e803d1ded00763e8867709da215c908400f803e005c910800707e2001407b80131dca007416082bf004219dc72d800f1ed24dac36f85391ee1008600f801707e20a9a00fd2210032001410c401d802e488400383f1000a03dc77e4019802e001400381ac802f0014910800701ee00040898013001a007c00b87b32242006408180910042111c179801d17f609fc8b7807710dd0076223800d1dca0664012801c8033005c001c00102260a840014017803e001491080070002044c00980190eaa020c08b8391002d006600c8021803e48840038005002608b417783190f264a6c39f401f800a488410c800524420004296800701ee044c001912105424884002800d02060c4a00ec3af0f260c8200dc007216d00669108040800f0004089869b000e0064000811324424a3c002803f0431001e00c9221251e004c00d873d00820f6c006922106ce085c003829f003600cc04380270032007438180590676026c0b9934b08ba1e2401a401ba51e488400c801d04ca001410c8703002600e494d838b0036093439e809b0c12455200ec00102264884002801302420594142861d049a141200dc2b5066e0bbc18c83bb0a8a) (ReplayFast.packedGroup 3 0xac05240118fe206d41ee80470022125200fc005001e000408980150c3a48840098009002e010400683670cae001c01c801d08861cf42b7846d09a2029422f86010142025401d82610216004403c828f00c90076002800f0002044c00a861d0886004c004873d0e3a001c910801708da00340208367045608b41cc8335042e14fc0d7810f05b620ea00dc00f2442001c000811300260062005c06f121d00260058008803300dc041400b849a002c00d40178ade017200ac001022637042e580ab012a005c00c8dc1001a199c0008113001e116c1f8836f1bca005492882a50d221e1c1ec886320fa07540b68431076a))) (q (ReplayFast.packedGroup 2 0x5740058007000a19dc8ad84ed09e20ea439c400b801200043eb811280070004089800b003648840018407000a12d410c400b800e00143aa4009801e488400380050002044c009801500121d5400c4009803a1e240028007001e0004089801300121cf40058017002a48840068041003e06ac00880c301da) (q (ReplayFast.packedGroup 1 0x2400382ae8003000c00780010226004c004815d2442003407680a50186002c0838005056a0b0c617880f1f320acc05a8028800f000408980130012) (ReplayFast.packedGroup 0 0x4c00186790001000e30780018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35763 : (runProg 6 (evenMask 217) (s35763,get4 s35763 0) p35763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [12] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  intro h16 h39 h46 h62 h64 h80 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35763 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z606,Z4520,Z606,Z606⟩,⟨Z1451,(R (R Z5970 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6620,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩⟩,⟨⟨Z146,Z3632,Z146,Z146⟩,⟨Z931,Z4821,Z931,Z931⟩,⟨(R u93 Z1594 93),Z6120,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2497 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z297,Z3848,Z297,Z297⟩,⟨Z1117,Z5141,Z1117,Z1117⟩,⟨Z1925,Z6284,Z1925,Z1925⟩,⟨Z2731,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z488,Z4167,Z488,Z488⟩,⟨Z1311,Z5434,Z1311,Z1311⟩,⟨Z2144,(R Z6452 u88 88),Z2144,Z2144⟩,(R u124 Z3031 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3464,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4651,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R Z6008 u116 116),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z6676,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u100 Z180 100),Z3680,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z985,Z4893,Z985,Z985⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6150,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3880,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1147 u88 88),Z5222,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1966,(R (R Z6318 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2805,(R (R Z7451 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z507,Z4235,Z507,Z507⟩,⟨Z1344,Z5516,Z1344,Z1344⟩,⟨Z2178,(R Z6488 u88 88),Z2178,Z2178⟩,(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z746 u16 16),Z4746,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z244,Z3729,Z244,Z244⟩,⟨Z1004,Z4961,Z1004,Z1004⟩,⟨(R u100 Z1752 100),Z6196,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2557 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4007,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1192,Z5313,Z1192,Z1192⟩,⟨(R u39 Z1990 39),(R Z6354 u88 88),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u49 Z2895 49),(R Z7501 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u91 Z546 91),Z4292,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1391 91),Z5603,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2199,Z6538,Z2199,Z2199⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3569,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z883,Z4785,Z883,Z883⟩,⟨(R Z1552 u126 126),(R Z6078 u116 116),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2420 109),Z6832,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z281,Z3774,Z281,Z281⟩,⟨Z1042,Z5042,Z1042,Z1042⟩,⟨(R u100 Z1853 100),Z6244,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2615 113),Z7378,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4088,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1218,Z5367,Z1218,Z1218⟩,⟨(R u120 Z2072 120),Z6414,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z2976 124),(R Z7636 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z575,Z4379,Z575,Z575⟩,⟨Z1424,Z5797,Z1424,Z1424⟩,⟨Z2236,Z6574,Z2236,Z2236⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3433,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z613 u80 80),Z4532,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u124 Z1457 124),Z5980,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6636,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩⟩,⟨⟨(R Z164 u36 36),Z3641,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z936,Z4837,Z936,Z936⟩,⟨(R u64 Z1615 64),Z6128,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u113 Z2507 113),Z6994,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z308,Z3856,Z308,Z308⟩,⟨Z1121,Z5160,Z1121,Z1121⟩,⟨Z1937,(R (R Z6300 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u62 Z2754 62),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z495,Z4188,Z495,Z495⟩,⟨Z1321,Z5458,Z1321,Z1321⟩,⟨Z2151,(R Z6460 u88 88),Z2151,Z2151⟩,(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4672,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1488 93),Z6016,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z6696,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z184,Z3691,Z184,Z184⟩,⟨Z992,Z4920,Z992,Z992⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6162,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7109 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3884,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1155,Z5242,Z1155,Z1155⟩,⟨Z1970,(R (R Z6324 u16 16) u80 80),Z1970,Z1970⟩,⟨(R u120 Z2817 120),(R (R Z7471 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z511,Z4254,Z511,Z511⟩,⟨Z1349,Z5536,Z1349,Z1349⟩,⟨Z2183,Z6500,Z2183,Z2183⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3538,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z767,Z4757,Z767,Z767⟩,⟨(R u29 Z1505 29),(R Z6054 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6789 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z259,Z3738,Z259,Z259⟩,⟨Z1008,Z4970,Z1008,Z1008⟩,⟨Z1763,Z6204,Z1763,Z1763⟩,⟨(R u49 Z2576 49),Z7204,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4024,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1197 u88 88),Z5326,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1999 39),Z6368,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2928 113),(R Z7508 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z551,Z4310,Z551,Z551⟩,⟨(R u91 Z1400 91),Z5638,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2209,(R Z6546 u116 116),Z2209,Z2209⟩,(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z908,Z4794,Z908,Z908⟩,⟨(R u29 Z1557 29),Z6086,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,(R Z6889 u88 88),Z2435,Z2435⟩⟩,⟨⟨Z285,Z3797,Z285,Z285⟩,⟨(R u93 Z1077 93),Z5077,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1862 100),Z6254,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R Z7402 u16 16) u80 80),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4104,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1226 u56 56),Z5385,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨Z2992,(R (R Z7654 u88 88) u116 116),Z2992,Z2992⟩⟩,⟨⟨Z585,Z4404,Z585,Z585⟩,⟨(R (R Z1437 u27 27) u60 60),Z5838,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨Z2240,Z6582,Z2240,Z2240⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z617 u80 80),Z4549,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1470 29),Z5988,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2287 124),(R Z6654 u116 116),(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z172,Z3649,Z172,Z172⟩,⟨(R Z960 u27 27),Z4854,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6136,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2511 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z328,Z3868,Z328,Z328⟩,⟨Z1139,Z5194,Z1139,Z1139⟩,⟨(R Z1946 u46 46),(R (R Z6306 u16 16) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2770,(R (R Z7434 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z499,Z4196,Z499,Z499⟩,⟨Z1328,Z5476,Z1328,Z1328⟩,⟨(R Z2158 u46 46),(R Z6468 u88 88),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u91 Z3043 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z718 u80 80),Z4692,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1492 93),Z6024,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z6737,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z188,Z3712,Z188,Z188⟩,⟨Z996,Z4938,Z996,Z996⟩,⟨(R Z1733 u36 36),(R (R Z6174 u16 16) u80 80),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2528 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z357,Z3976,Z357,Z357⟩,⟨Z1170,Z5262,Z1170,Z1170⟩,⟨Z1974,(R (R Z6332 u16 16) u80 80),Z1974,Z1974⟩,⟨(R Z2839 u103 103),(R (R Z7484 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z536 u27 27),Z4262,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1354,Z5553,Z1354,Z1354⟩,⟨Z2187,(R Z6512 u116 116),Z2187,Z2187⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z774 u80 80),Z4768,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6062,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2394 45),Z6799,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z263,Z3758,Z263,Z263⟩,⟨Z1017,Z5003,Z1017,Z1017⟩,⟨(R u100 Z1799 100),(R Z6212 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2587 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z392,Z4047,Z392,Z392⟩,⟨Z1203,Z5335,Z1203,Z1203⟩,⟨(R u39 Z2032 39),Z6386,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2946,(R Z7553 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z557 91),Z4327,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1406 91),Z5720,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2215,Z6554,Z2215,Z2215⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z923,Z4802,Z923,Z923⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6094,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R Z2482 u128 128),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z289,Z3811,Z289,Z289⟩,⟨Z1095,Z5089,Z1095,Z1095⟩,⟨(R (R u100 Z1869 100) u116 116),Z6262,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R Z7408 u16 16) u80 80),(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,⟨(R u93 Z1286 93),Z5402,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),Z6430,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3022 u27 27) u60 60),(R (R Z7674 u88 88) u116 116),(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩,⟨⟨(R Z590 u16 16),Z4436,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 (R u91 Z1443 91) 124),Z5886,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨Z2246,Z6590,Z2246,Z2246⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4603,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1477 29),Z5996,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),(R Z6664 u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u100 Z176 100),Z3674,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u91 Z970 91),Z4883,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6142,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2515 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,⟨(R Z1143 u88 88),Z5211,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1957,(R (R Z6312 u16 16) u80 80),Z1957,Z1957⟩,⟨Z2779,(R (R Z7442 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z503,Z4212,Z503,Z503⟩,⟨Z1333,Z5494,Z1333,Z1333⟩,⟨Z2170,(R Z6476 u88 88),Z2170,Z2170⟩,(R u124 Z3088 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3512,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z722,Z4708,Z722,Z722⟩,⟨(R u93 Z1496 93),Z6036,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3718,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1000,Z4947,Z1000,Z1000⟩,⟨Z1737,(R Z6188 u88 88),Z1737,Z1737⟩,⟨(R u113 Z2553 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z365,Z3988,Z365,Z365⟩,⟨Z1186,Z5293,Z1186,Z1186⟩,⟨(R u39 Z1983 39),(R (R Z6341 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),Z7492,(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨Z542,Z4280,Z542,Z542⟩,⟨Z1358,Z5580,Z1358,Z1358⟩,⟨Z2192,Z6524,Z2192,Z2192⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z88,Z3551,Z88,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),Z4778,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),Z6070,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),(R Z6822 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z270,Z3763,Z270,Z270⟩,⟨(R (R Z1037 u88 88) u116 116),Z5011,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u100 Z1846 100),Z6224,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2591 49),(R Z7332 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4058,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1209,Z5347,Z1209,Z1209⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z6404 u88 88),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u62 Z2964 62),(R Z7582 u116 116),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z567,Z4351,Z567,Z567⟩,⟨(R u91 Z1410 91),Z5737,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2230,Z6562,Z2230,Z2230⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z927,Z4813,Z927,Z927⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z6110 u16 16) u80 80),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z6938 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z293,Z3823,Z293,Z293⟩,⟨Z1108,Z5110,Z1108,Z1108⟩,⟨(R u109 Z1905 109),Z6276,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),(R (R (R Z7417 u16 16) u80 80) u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z475,Z4136,Z475,Z475⟩,⟨(R u93 Z1299 93),Z5420,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),Z6438,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3026 124),(R Z7712 u116 116),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z595,Z4452,Z595,Z595⟩,⟨(R u91 Z1447 91),Z5956,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u100 Z2270 100),(R Z6606 u116 116),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3422,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z607,Z4527,Z607,Z607⟩,⟨(R u124 Z1452 124),(R (R Z5972 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u100 Z2277 100),Z6624,(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨Z147,Z3633,Z147,Z147⟩,⟨Z932,Z4827,Z932,Z932⟩,⟨(R u93 Z1595 93),(R Z6121 u88 88),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2502 49),(R Z6947 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z298,Z3853,Z298,Z298⟩,⟨Z1118,Z5142,Z1118,Z1118⟩,⟨Z1930,Z6288,Z1930,Z1930⟩,⟨Z2734,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z489,Z4171,Z489,Z489⟩,⟨Z1315,Z5438,Z1315,Z1315⟩,⟨Z2145,(R Z6454 u88 88),Z2145,Z2145⟩,(R u124 (R u91 Z3032 91) 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3465,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4655,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),Z6010,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6680,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z181,Z3682,Z181,Z181⟩,⟨Z989,Z4897,Z989,Z989⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6152,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),(R Z7083 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3881,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1148,Z5224,Z1148,Z1148⟩,⟨Z1967,(R (R Z6320 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u39 Z2806 39),(R (R Z7459 u16 16) u80 80),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z508,Z4236,Z508,Z508⟩,⟨Z1346,Z5520,Z1346,Z1346⟩,⟨Z2179,Z6494,Z2179,Z2179⟩,(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3533,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z747 u16 16),Z4750,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),Z6046,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2381 u126 126),(R (R Z6785 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨Z1005,Z4965,Z1005,Z1005⟩,⟨(R u100 Z1753 100),Z6198,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2558 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4008,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1193,Z5316,Z1193,Z1193⟩,⟨(R u39 Z1994 39),Z6358,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R Z2916 u61 61),(R Z7502 u88 88),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z547,Z4294,Z547,Z547⟩,⟨(R u91 Z1394 91),Z5607,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2203,Z6540,Z2203,Z2203⟩,(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3570,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z894,Z4788,Z894,Z894⟩,⟨Z1553,(R Z6080 u116 116),Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6856,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z282,Z3793,Z282,Z282⟩,⟨(R u29 Z1044 29),Z5050,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1855 100),(R Z6246 u88 88),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2616 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z429,Z4095,Z429,Z429⟩,⟨(R Z1223 u56 56),Z5368,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6416,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u124 Z2986 124),(R (R Z7637 u88 88) u116 116),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z579,Z4380,Z579,Z579⟩,⟨Z1425,Z5801,Z1425,Z1425⟩,⟨Z2237,Z6576,Z2237,Z2237⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3434,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z614 u80 80),Z4534,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u124 Z1458 124),(R Z5982 u88 88),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u100 Z2283 100),Z6638,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨(R Z165 u36 36),Z3642,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z957 u27 27),Z4850,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u64 Z1624 64),Z6130,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2508 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3857,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1127,Z5173,Z1127,Z1127⟩,⟨Z1940,(R (R (R Z6301 u16 16) u80 80) u88 88),Z1940,Z1940⟩,⟨(R Z2757 u56 56),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z496,Z4192,Z496,Z496⟩,⟨Z1322,Z5459,Z1322,Z1322⟩,⟨Z2152,(R Z6462 u88 88),Z2152,Z2152⟩,Z3037⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4675,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1489 93),Z6018,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u100 Z185 100),Z3707,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z993,Z4924,Z993,Z993⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6164,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7111 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z353,Z3885,Z353,Z353⟩,⟨Z1158,Z5246,Z1158,Z1158⟩,⟨Z1971,(R (R (R Z6326 u16 16) u80 80) u116 116),Z1971,Z1971⟩,⟨(R u120 Z2818 120),(R (R Z7472 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z512,Z4256,Z512,Z512⟩,⟨Z1350,Z5537,Z1350,Z1350⟩,⟨Z2184,Z6502,Z2184,Z2184⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z771 u80 80),Z4762,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1506 29),(R Z6056 u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z260,Z3739,Z260,Z260⟩,⟨Z1009,Z4974,Z1009,Z1009⟩,⟨Z1765,Z6206,Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z7265,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z380,Z4028,Z380,Z380⟩,⟨(R Z1198 u88 88),Z5329,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2001 39),Z6374,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2933 113),(R Z7516 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u91 Z554 91),Z4312,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1401 91),Z5646,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2210,(R Z6548 u116 116),Z2210,Z2210⟩,(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z920,Z4798,Z920,Z920⟩,⟨(R u29 Z1567 29),Z6088,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u64 Z2441 64),(R (R Z6917 u16 16) u80 80),(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z286,Z3799,Z286,Z286⟩,⟨(R u93 Z1082 93),Z5081,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u100 Z1865 100) u116 116),Z6256,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7403 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4119,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1254,Z5389,Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z6424,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2997 u126 126),(R Z7660 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4419,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1440 91),Z5846,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2241,Z6584,Z2241,Z2241⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z618,Z4551,Z618,Z618⟩,⟨(R u29 Z1471 29),Z5990,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 (R u100 Z2288 100) 124),(R Z6656 u116 116),(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩⟩,⟨⟨Z173,Z3651,Z173,Z173⟩,⟨(R u91 Z967 91),Z4858,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6138,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z329,Z3873,Z329,Z329⟩,⟨Z1140,Z5203,Z1140,Z1140⟩,⟨(R Z1948 u46 46),(R (R Z6308 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2772 120),(R (R Z7437 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z500,Z4200,Z500,Z500⟩,⟨Z1329,Z5480,Z1329,Z1329⟩,⟨(R Z2159 u46 46),(R (R Z6470 u88 88) u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u91 Z3044 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z719 u80 80),Z4705,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),Z6030,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3713,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z997,Z4941,Z997,Z997⟩,⟨(R Z1734 u36 36),Z6178,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2529 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z359,Z3980,Z359,Z359⟩,⟨Z1172,Z5263,Z1172,Z1172⟩,⟨Z1975,(R (R Z6334 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u120 Z2869 120),(R (R Z7486 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z538 u27 27),Z4270,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨Z1355,Z5554,Z1355,Z1355⟩,⟨Z2188,Z6516,Z2188,Z2188⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z776,Z4769,Z776,Z776⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6064,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2395 45),(R Z6806 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z265,Z3759,Z265,Z265⟩,⟨Z1018,Z5005,Z1018,Z1018⟩,⟨(R u100 Z1800 100),Z6216,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2588 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4048,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1204,Z5339,Z1204,Z1204⟩,⟨(R u39 Z2034 39),Z6390,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u62 Z2952 62),(R Z7567 u88 88),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u91 Z558 91),Z4328,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1407 91),Z5724,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2223,Z6556,Z2223,Z2223⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z924,Z4804,Z924,Z924⟩,⟨(R u93 Z1581 93),Z6102,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2483 u80 80),(R (R Z6935 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z290,Z3813,Z290,Z290⟩,⟨Z1096,Z5093,Z1096,Z1096⟩,⟨(R (R u100 Z1870 100) u116 116),Z6268,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R Z7409 u16 16) u80 80),(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z2654 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z460,Z4128,Z460,Z460⟩,⟨(R u93 Z1287 93),Z5403,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z6432,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R Z7675 u88 88) u116 116),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4447,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u91 Z1444 91),(R (R Z5894 u16 16) u80 80),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2249,Z6592,Z2249,Z2249⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4604,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1478 29),Z6000,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2314 109),(R Z6666 u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u100 Z177 100),Z3675,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u91 Z971 91),Z4884,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1659,Z6144,Z1659,Z1659⟩,⟨(R u113 Z2516 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z340,Z3877,Z340,Z340⟩,⟨(R Z1144 u88 88),Z5213,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1961,(R (R Z6313 u16 16) u80 80),Z1961,Z1961⟩,⟨(R Z2785 u126 126),(R (R Z7445 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z504,Z4219,Z504,Z504⟩,⟨Z1335,Z5502,Z1335,Z1335⟩,⟨Z2171,(R Z6478 u88 88),Z2171,Z2171⟩,(R u124 Z3094 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z724,Z4735,Z724,Z724⟩,⟨(R u93 Z1497 93),Z6038,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1001,Z4951,Z1001,Z1001⟩,⟨(R u100 Z1749 100),Z6190,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2554 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z366,Z3990,Z366,Z366⟩,⟨Z1187,Z5298,Z1187,Z1187⟩,⟨(R u39 Z1984 39),(R (R Z6342 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7494,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z543,Z4286,Z543,Z543⟩,⟨Z1359,Z5599,Z1359,Z1359⟩,⟨Z2193,Z6528,Z2193,Z2193⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3563,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4779,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z6072,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R (R Z6823 u88 88) u116 116),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z275,Z3764,Z275,Z275⟩,⟨(R (R Z1038 u88 88) u116 116),Z5024,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u100 Z1848 100),(R (R Z6236 u16 16) u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2612 113),(R Z7335 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4060,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1212,Z5351,Z1212,Z1212⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6408,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u62 Z2965 62),(R Z7612 u116 116),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z569,Z4352,Z569,Z569⟩,⟨(R u91 Z1411 91),Z5738,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2232,Z6564,Z2232,Z2232⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z928,Z4815,Z928,Z928⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z6112 u16 16) u80 80),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z6939 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z294,Z3830,Z294,Z294⟩,⟨Z1111,Z5116,Z1111,Z1111⟩,⟨(R u109 Z1906 109),Z6278,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,Z4147,Z478,Z478⟩,⟨Z1307,Z5422,Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z6440,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3028 124),Z7734,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z599,Z4467,Z599,Z599⟩,⟨(R u124 (R u91 Z1448 91) 124),Z5962,(R u124 (R u91 Z1448 91) 124),(R u124 (R u91 Z1448 91) 124)⟩,⟨(R u124 Z2271 124),(R Z6608 u116 116),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3430,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z611,Z4528,Z611,Z611⟩,⟨(R u124 Z1454 124),Z5974,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 Z2278 124),(R Z6630 u116 116),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z158,Z3635,Z158,Z158⟩,⟨Z933,Z4832,Z933,Z933⟩,⟨Z1606,(R Z6122 u88 88),Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6952,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z299,Z3854,Z299,Z299⟩,⟨Z1119,Z5143,Z1119,Z1119⟩,⟨Z1931,(R (R Z6294 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u62 Z2742 62),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z491,Z4172,Z491,Z491⟩,⟨Z1316,Z5455,Z1316,Z1316⟩,⟨Z2146,(R Z6456 u88 88),Z2146,Z2146⟩,(R u124 Z3033 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z671,Z4656,Z671,Z671⟩,⟨(R u93 Z1486 93),Z6012,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6692,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u100 Z182 100),Z3684,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z990,Z4910,Z990,Z990⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6154,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,(R Z7095 u88 88),Z2522,Z2522⟩⟩,⟨⟨(R Z350 u103 103),Z3882,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1149,Z5230,Z1149,Z1149⟩,⟨Z1968,(R (R Z6321 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u39 Z2807 39),(R (R Z7463 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z509,Z4251,Z509,Z509⟩,⟨Z1347,Z5533,Z1347,Z1347⟩,⟨Z2180,Z6496,Z2180,Z2180⟩,(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3534,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z748 u16 16),Z4752,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),Z6050,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R (R Z6786 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z251,Z3735,Z251,Z251⟩,⟨Z1006,Z4966,Z1006,Z1006⟩,⟨Z1755,Z6200,Z1755,Z1755⟩,⟨(R Z2574 u116 116),(R (R Z7199 u16 16) u80 80),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R Z377 u16 16),Z4016,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1195 u88 88),Z5318,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1996 39),Z6362,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2921 113),(R Z7503 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u91 Z548 91),Z4296,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1395 91),Z5620,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2205,Z6542,Z2205,Z2205⟩,(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3581,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z906,Z4790,Z906,Z906⟩,⟨(R u29 Z1555 29),Z6082,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2424 109),(R Z6863 u116 116),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z283,Z3794,Z283,Z283⟩,⟨(R u93 Z1070 93),Z5062,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1857 100),(R Z6248 u88 88),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2617 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4099,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1224 u56 56),Z5372,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6418,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u124 Z2987 124),(R Z7638 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z580,Z4388,Z580,Z580⟩,⟨Z1427,Z5802,Z1427,Z1427⟩,⟨Z2238,(R Z6578 u116 116),Z2238,Z2238⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3439,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z615,Z4535,Z615,Z615⟩,⟨(R u124 Z1459 124),(R Z5984 u88 88),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 Z2284 124),Z6640,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R Z166 u36 36),Z3644,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z958 u27 27),Z4852,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R Z1627 u16 16),Z6132,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2509 113),Z7042,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3861,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1128,Z5178,Z1128,Z1128⟩,⟨Z1943,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1943,Z1943⟩,⟨(R u120 Z2763 120),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z497,Z4194,Z497,Z497⟩,⟨Z1323,Z5463,Z1323,Z1323⟩,⟨Z2156,(R Z6464 u88 88),Z2156,Z2156⟩,(R u91 Z3038 91)⟩⟩,⟨⟨⟨Z35,Z3495,Z35,Z35⟩,⟨Z714,Z4676,Z714,Z714⟩,⟨(R u93 Z1490 93),Z6020,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u100 Z186 100),Z3708,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z994,Z4926,Z994,Z994⟩,⟨Z1712,Z6170,Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R (R Z7112 u88 88) u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z354,Z3890,Z354,Z354⟩,⟨Z1167,Z5259,Z1167,Z1167⟩,⟨Z1972,(R (R (R Z6328 u16 16) u80 80) u116 116),Z1972,Z1972⟩,⟨(R u120 Z2820 120),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z516,Z4258,Z516,Z516⟩,⟨Z1351,Z5541,Z1351,Z1351⟩,⟨Z2185,Z6504,Z2185,Z2185⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3542,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z772 u80 80),Z4763,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6058,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2386 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z261,Z3741,Z261,Z261⟩,⟨Z1010,Z4980,Z1010,Z1010⟩,⟨(R u39 Z1783 39),Z6208,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2578 49),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z383,Z4031,Z383,Z383⟩,⟨(R Z1199 u88 88),Z5331,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2003 39),(R Z6378 u116 116),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2934 113),(R Z7533 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u91 Z555 91),Z4314,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1402 91),Z5718,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨Z2211,Z6550,Z2211,Z2211⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3594,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z921,Z4799,Z921,Z921⟩,⟨(R u29 Z1568 29),Z6090,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u64 Z2452 64),(R (R Z6932 u16 16) u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z287,Z3800,Z287,Z287⟩,⟨(R u93 Z1083 93),Z5083,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6258,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R Z2651 u36 36) u56 56),(R (R Z7404 u16 16) u80 80),(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4120,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1260 29),Z5397,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2089 45),(R Z6426 u116 116),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2999,(R (R Z7661 u88 88) u116 116),Z2999,Z2999⟩⟩,⟨⟨(R Z587 u16 16),Z4427,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1441 91),Z5856,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨Z2242,Z6586,Z2242,Z2242⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4552,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),Z5992,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2308 45),(R Z6658 u116 116),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u100 Z174 100),Z3671,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z968,Z4870,Z968,Z968⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6140,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2513 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z331,Z3874,Z331,Z331⟩,⟨Z1141,Z5207,Z1141,Z1141⟩,⟨(R Z1949 u46 46),(R (R Z6309 u16 16) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2773 120),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z501,Z4203,Z501,Z501⟩,⟨Z1330,Z5489,Z1330,Z1330⟩,⟨(R Z2161 u46 46),(R (R Z6472 u88 88) u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u124 Z3081 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z720 u80 80),Z4706,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1494 93),Z6032,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3715,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z998,Z4945,Z998,Z998⟩,⟨(R Z1735 u36 36),Z6182,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2530 49),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z360,Z3983,Z360,Z360⟩,⟨Z1173,Z5267,Z1173,Z1173⟩,⟨Z1976,(R (R Z6338 u16 16) u80 80),Z1976,Z1976⟩,⟨(R (R u120 (R Z2887 u116 116) 120) u128 128),(R Z7489 u88 88),(R (R u120 (R Z2887 u116 116) 120) u128 128),(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩⟩,⟨⟨Z539,Z4272,Z539,Z539⟩,⟨Z1356,Z5567,Z1356,Z1356⟩,⟨Z2189,Z6518,Z2189,Z2189⟩,(R u64 Z3216 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3547,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4770,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z6066,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6811,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z267,Z3760,Z267,Z267⟩,⟨Z1023,Z5006,Z1023,Z1023⟩,⟨(R Z1817 u103 103),Z6218,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4051,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1206,Z5341,Z1206,Z1206⟩,⟨(R u39 Z2039 39),Z6394,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u62 Z2953 62),(R (R Z7572 u88 88) u116 116),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z560,Z4334,Z560,Z560⟩,⟨(R u91 Z1408 91),Z5732,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2224,Z6558,Z2224,Z2224⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z925,Z4807,Z925,Z925⟩,⟨(R u93 Z1582 93),Z6106,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z6936 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z291,Z3816,Z291,Z291⟩,⟨Z1106,Z5097,Z1106,Z1106⟩,⟨Z1871,(R Z6270 u116 116),Z1871,Z1871⟩,⟨(R u49 Z2682 49),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z471,Z4130,Z471,Z471⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5407,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u109 Z2116 109),Z6434,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3024 u27 27) u60 60),Z7705,(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨Z593,Z4450,Z593,Z593⟩,⟨(R u91 Z1445 91),Z5942,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2255,Z6596,Z2255,Z2255⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4619,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1480 29),Z6004,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2315 109),(R Z6668 u116 116),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z178,Z3677,Z178,Z178⟩,⟨(R u91 Z979 91),Z4888,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6146 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z343,Z3878,Z343,Z343⟩,⟨(R Z1145 u88 88),Z5217,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1962,(R (R Z6314 u16 16) u80 80),Z1962,Z1962⟩,⟨Z2787,(R (R Z7446 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z505,Z4220,Z505,Z505⟩,⟨Z1341,Z5510,Z1341,Z1341⟩,⟨Z2176,(R Z6480 u88 88),Z2176,Z2176⟩,(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z741,Z4740,Z741,Z741⟩,⟨(R u93 Z1498 93),Z6040,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3721,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1002,Z4955,Z1002,Z1002⟩,⟨(R u100 Z1750 100),Z6192,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2555 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z369,Z3991,Z369,Z369⟩,⟨Z1190,Z5302,Z1190,Z1190⟩,⟨(R u39 Z1987 39),(R (R Z6344 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128),(R Z7495 u116 116),(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u91 Z544 91),Z4288,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),Z5601,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2197,Z6534,Z2197,Z2197⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4783,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),Z6074,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),(R Z6826 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z276,Z3765,Z276,Z276⟩,⟨(R (R Z1040 u88 88) u116 116),Z5036,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u100 Z1849 100),Z6238,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2613 113),Z7345,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4079,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1213,Z5364,Z1213,Z1213⟩,⟨(R u100 Z2069 100),Z6410,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z2970 u60 60),(R Z7633 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z573,Z4367,Z573,Z573⟩,⟨(R u91 Z1412 91),Z5742,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2233,Z6570,Z2233,Z2233⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z929,Z4817,Z929,Z929⟩,⟨(R u93 (R u91 Z1592 91) 93),Z6114,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z295,Z3835,Z295,Z295⟩,⟨Z1114,Z5122,Z1114,Z1114⟩,⟨(R Z1920 u103 103),Z6280,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z481,Z4148,Z481,Z481⟩,⟨Z1309,Z5426,Z1309,Z1309⟩,⟨Z2136,Z6442,Z2136,Z2136⟩,⟨(R u124 (R u91 Z3029 91) 124),(R Z7748 u116 116),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z600,Z4468,Z600,Z600⟩,⟨(R u124 (R u91 Z1449 91) 124),Z5964,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨Z2272,Z6614,Z2272,Z2272⟩,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3432,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z612 u80 80),Z4531,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1455 124),Z5978,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2280 124),(R Z6632 u116 116),(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z162,Z3639,Z162,Z162⟩,⟨Z934,Z4833,Z934,Z934⟩,⟨(R u64 Z1613 64),(R Z6124 u88 88),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u113 Z2506 113),Z6954,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,Z3855,Z300,Z300⟩,⟨Z1120,Z5147,Z1120,Z1120⟩,⟨Z1936,(R (R Z6298 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u62 Z2751 62),(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z492,Z4187,Z492,Z492⟩,⟨Z1317,Z5457,Z1317,Z1317⟩,⟨Z2150,(R Z6458 u88 88),Z2150,Z2150⟩,(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z692 u16 16),Z4671,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1487 93),Z6014,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z6694,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u100 Z183 100),Z3688,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z991,Z4916,Z991,Z991⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6156,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7107 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3883,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1154,Z5236,Z1154,Z1154⟩,⟨Z1969,(R (R Z6322 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u120 Z2815 120),(R (R Z7466 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z510,Z4252,Z510,Z510⟩,⟨Z1348,Z5535,Z1348,Z1348⟩,⟨Z2182,Z6498,Z2182,Z2182⟩,(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z750,Z4753,Z750,Z750⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6052,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2383 45),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z256,Z3737,Z256,Z256⟩,⟨Z1007,Z4968,Z1007,Z1007⟩,⟨Z1756,Z6202,Z1756,Z1756⟩,⟨Z2575,(R (R Z7200 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z378 u16 16),Z4023,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1196 u88 88),Z5322,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1998 39),Z6366,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2927 113),(R (R Z7506 u88 88) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u91 Z550 91),Z4309,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1396 91),Z5633,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2206,Z6544,Z2206,Z2206⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3585,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z907,Z4793,Z907,Z907⟩,⟨(R u29 Z1556 29),Z6084,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2433 u103 103),(R (R Z6886 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z284,Z3795,Z284,Z284⟩,⟨(R u93 Z1076 93),Z5068,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1859 100),Z6252,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2626 u116 116),(R (R Z7400 u16 16) u80 80),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z4103,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1225 u56 56),Z5383,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u120 Z2076 120),Z6420,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z2988 124),(R Z7652 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z581,Z4403,Z581,Z581⟩,⟨Z1430,Z5810,Z1430,Z1430⟩,⟨Z2239,(R Z6580 u116 116),Z2239,Z2239⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z616 u80 80),Z4536,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1469 29),Z5986,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6644,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩⟩,⟨⟨(R Z167 u36 36),Z3647,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z959,Z4853,Z959,Z959⟩,⟨(R (R Z1653 u80 80) u88 88),Z6134,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3866,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1138,Z5186,Z1138,Z1138⟩,⟨(R Z1945 u46 46),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2764 120),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z498,Z4195,Z498,Z498⟩,⟨Z1327,Z5474,Z1327,Z1327⟩,⟨(R Z2157 u46 46),(R Z6466 u88 88),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3042⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z715,Z4691,Z715,Z715⟩,⟨(R u93 Z1491 93),Z6022,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),(R Z6736 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u100 Z187 100),Z3710,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z995,Z4932,Z995,Z995⟩,⟨Z1730,Z6172,Z1730,Z1730⟩,⟨(R u49 Z2527 49),Z7120,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z356,Z3930,Z356,Z356⟩,⟨Z1169,Z5261,Z1169,Z1169⟩,⟨Z1973,(R (R Z6330 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u120 Z2822 120),(R (R Z7481 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z519,Z4260,Z519,Z519⟩,⟨Z1353,Z5552,Z1353,Z1353⟩,⟨Z2186,Z6508,Z2186,Z2186⟩,(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3543,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z773 u80 80),Z4767,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1508 29),Z6060,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6794 u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z262,Z3756,Z262,Z262⟩,⟨Z1015,Z4986,Z1015,Z1015⟩,⟨(R Z1789 u36 36),(R Z6210 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2579 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z386,Z4032,Z386,Z386⟩,⟨Z1202,Z5333,Z1202,Z1202⟩,⟨Z2030,Z6382,Z2030,Z2030⟩,⟨Z2942,(R Z7546 u116 116),Z2942,Z2942⟩⟩,⟨⟨Z556,Z4316,Z556,Z556⟩,⟨(R u91 Z1404 91),Z5719,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2212,Z6552,Z2212,Z2212⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z922,Z4800,Z922,Z922⟩,⟨(R u29 Z1569 29),Z6092,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z6933 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z288,Z3806,Z288,Z288⟩,⟨Z1091,Z5087,Z1091,Z1091⟩,⟨(R (R u100 Z1868 100) u116 116),Z6260,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R Z2652 u36 36) u60 60),(R (R (R Z7405 u16 16) u80 80) u116 116),(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z455,Z4123,Z455,Z455⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5398,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u45 Z2096 45),(R Z6428 u116 116),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z3020 u60 60),(R (R Z7667 u88 88) u116 116),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4428,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1442 91),Z5874,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2243,Z6588,Z2243,Z2243⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4595,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1474 29),Z5994,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6660 u116 116),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩⟩,⟨⟨Z175,Z3672,Z175,Z175⟩,⟨Z969,Z4871,Z969,Z969⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6141,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2514 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z332,Z3875,Z332,Z332⟩,⟨(R Z1142 u88 88),Z5208,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1956,(R (R Z6310 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u120 Z2776 120),(R (R Z7439 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z502,Z4211,Z502,Z502⟩,⟨Z1332,Z5493,Z1332,Z1332⟩,⟨(R Z2162 u46 46),(R Z6474 u88 88),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u124 Z3082 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z721 u80 80),Z4707,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1495 93),Z6034,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6771,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z999,Z4946,Z999,Z999⟩,⟨(R Z1736 u36 36),(R Z6186 u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2532 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z363,Z3986,Z363,Z363⟩,⟨Z1174,Z5280,Z1174,Z1174⟩,⟨(R u39 Z1978 39),(R (R Z6340 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128),Z7490,(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u91 Z541 91),Z4278,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1357,Z5572,Z1357,Z1357⟩,⟨Z2191,Z6520,Z2191,Z2191⟩,(R Z3237 u61 61)⟩⟩,⟨⟨⟨Z87,Z3550,Z87,Z87⟩,⟨(R u49 (R u1 Z846 1) 49),Z4773,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z6068,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6818 u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z268,Z3761,Z268,Z268⟩,⟨Z1029,Z5007,Z1029,Z1029⟩,⟨(R u100 Z1845 100),Z6220,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2590 49),Z7313,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z402 u88 88),Z4055,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1207,Z5345,Z1207,Z1207⟩,⟨Z2045,(R Z6402 u88 88),Z2045,Z2045⟩,⟨(R u62 Z2963 62),(R Z7575 u88 88),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z565,Z4336,Z565,Z565⟩,⟨(R u91 Z1409 91),Z5733,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2229,Z6560,Z2229,Z2229⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z926,Z4808,Z926,Z926⟩,⟨(R u93 Z1583 93),Z6108,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6937 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z292,Z3817,Z292,Z292⟩,⟨Z1107,Z5104,Z1107,Z1107⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6272 u116 116),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2705 u61 61),(R (R Z7412 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z472,Z4132,Z472,Z472⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5411,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u109 Z2121 109),Z6436,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3025 u27 27),(R Z7706 u116 116),(R Z3025 u27 27),(R Z3025 u27 27)⟩⟩,⟨⟨Z594,Z4451,Z594,Z594⟩,⟨(R u124 (R u91 Z1446 91) 124),Z5954,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R (R Z2266 u36 36) u60 60),Z6604,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4620,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6006 u116 116),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2316 109),Z6674,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z179,Z3679,Z179,Z179⟩,⟨(R u91 Z980 91),Z4889,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6148 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z347,Z3879,Z347,Z347⟩,⟨Z1146,Z5221,Z1146,Z1146⟩,⟨Z1963,(R (R Z6316 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u39 Z2803 39),(R (R Z7450 u16 16) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z506,Z4227,Z506,Z506⟩,⟨Z1342,Z5515,Z1342,Z1342⟩,⟨Z2177,(R Z6484 u88 88),Z2177,Z2177⟩,(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3530,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z742,Z4745,Z742,Z742⟩,⟨(R u93 Z1499 93),(R (R Z6041 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3726,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1003,Z4957,Z1003,Z1003⟩,⟨(R u100 Z1751 100),Z6194,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2556 113),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z372,Z3992,Z372,Z372⟩,⟨Z1191,Z5306,Z1191,Z1191⟩,⟨(R u39 Z1989 39),Z6350,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128),Z7497,(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨Z545,Z4290,Z545,Z545⟩,⟨(R u91 Z1390 91),Z5602,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2198,Z6536,Z2198,Z2198⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4784,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z6076,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),Z6831,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z277,Z3767,Z277,Z277⟩,⟨(R (R Z1041 u88 88) u116 116),Z5037,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u100 Z1851 100),Z6242,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2614 113),Z7370,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z4080,Z406,Z406⟩,⟨Z1215,Z5366,Z1215,Z1215⟩,⟨(R u120 Z2070 120),Z6412,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 Z2975 124),(R Z7635 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z574,Z4368,Z574,Z574⟩,⟨Z1413,Z5746,Z1413,Z1413⟩,⟨Z2235,Z6572,Z2235,Z2235⟩,Z3335⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,⟨Z930,Z4820,Z930,Z930⟩,⟨(R u93 Z1593 93),Z6118,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2496 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z296,Z3843,Z296,Z296⟩,⟨Z1116,Z5139,Z1116,Z1116⟩,⟨Z1924,Z6282,Z1924,Z1924⟩,⟨(R u113 Z2720 113),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z486,Z4156,Z486,Z486⟩,⟨Z1310,Z5432,Z1310,Z1310⟩,⟨Z2138,Z6444,Z2138,Z2138⟩,(R u124 Z3030 124)⟩,⟨⟨Z605,Z4519,Z605,Z605⟩,⟨Z1450,Z5968,Z1450,Z1450⟩,⟨(R u124 Z2274 124),Z6616,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3403⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35763 ok35763)
