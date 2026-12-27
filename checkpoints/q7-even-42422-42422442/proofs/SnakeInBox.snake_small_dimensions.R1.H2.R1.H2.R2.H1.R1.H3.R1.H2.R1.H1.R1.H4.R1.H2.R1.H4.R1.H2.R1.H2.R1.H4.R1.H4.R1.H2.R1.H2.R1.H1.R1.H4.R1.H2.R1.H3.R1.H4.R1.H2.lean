import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s18334 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 963875879145439256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93694038668630720082395158) (lf 792724804284579878) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056395) (lf 7305793459875714990136) (lf 2056395) (lf 2056395)) (lf 3359023)) (node (node (lf 98966516703378) (lf 7084360459103108497438) (lf 98966516703378) (lf 98966516703378)) (node (lf 8389107741) (lf 138004547862616) (lf 8389107741) (lf 8389107741)) (lf 1925315) (lf 3375457)) (node (node (lf 53328528793629) (lf 1135002771931070510) (lf 53328528793629) (lf 53328528793629)) (node (lf 44535120453701) (lf 8781478922788425629716) (lf 44535120453701) (lf 44535120453701)) (lf 909419) (lf 85766739353628)) (node (node (lf 130304007577771) (lf 963886876946251860) (lf 130304007577771) (lf 130304007577771)) (node (lf 16309215443) (lf 7674593222366639472676) (lf 16309215443) (lf 16309215443)) (lf 2056435) (lf 954870336271843392))) (node (node (node (lf 1006739467) (lf 7084261378811794538524) (lf 1006739467) (lf 1006739467)) (node (lf 35737953558581) (lf 1130517867491098672) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 8781541999571487998020) (lf 16980386013) (lf 16980386013)) (lf 3277113)) (node (node (lf 117658348609682) (lf 1008893184392626206) (lf 117658348609682) (lf 117658348609682)) (node (lf 4228309039) (lf 6789140486433576091660) (lf 4228309039) (lf 4228309039)) (lf 15638241477) (lf 3342711)) (node (node (lf 1351717) (lf 7896161325630509187124) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 1107967979624333334) (lf 1679437) (lf 1679437)) (lf 7449944113) (lf 864777994370547742)) (node (node (lf 97318524510351) (lf 137998105247756) (lf 97318524510351) (lf 97318524510351)) (node (lf 990909030104334484) (lf 8560172045895129923620) (lf 990909030104334484) (lf 990909030104334484)) (lf 1040449) (lf 138546787188803))) (node (node (node (lf 112711552966797) (lf 810733703289798684) (lf 112711552966797) (lf 112711552966797)) (node (lf 516157) (lf 1130534360702631992) (lf 516157) (lf 516157)) (node (lf 1040479) (lf 8781713137456840015942) (lf 1040479) (lf 1040479)) (lf 3375433)) (node (node (lf 10330573028832560988180) (lf 819749698637578284) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362477601) (lf 78071231414286) (lf 4362477601) (lf 4362477601)) (lf 15638257863) (lf 107212852920344)) (node (node (lf 1368229) (lf 1135007170112225334) (lf 1368229) (lf 1368229)) (node (lf 130305886822541) (lf 1107976775717404704) (lf 130305886822541) (lf 130305886822541)) (lf 68727329169461) (lf 878307491996762156)) (node (node (lf 1450159) (lf 1130534357884059662) (lf 1450159) (lf 1450159)) (node (lf 1108007568553951430) (lf 8707691956389057855526) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3424537) (lf 1135030262339436640))) (node (node (node (lf 1204243) (lf 918820094346887196) (lf 1204243) (lf 1204243)) (node (lf 2056383) (lf 138001997561926) (lf 2056383) (lf 2056383)) (lf 15101313232) (lf 3490133)) (node (node (lf 990878240020267148) (lf 8265105209906579554348) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 1062927584633487374) (lf 1613893) (lf 1613893)) (lf 8389501005) (lf 117653516083224)) (node (node (lf 11745468587) (lf 9298122889031309770816) (lf 11745468587) (lf 11745468587)) (node (lf 5436448841) (lf 1062957271447273504) (lf 5436448841) (lf 5436448841)) (lf 16577781975) (lf 878307492533633076)) (node (node (lf 31339638464533) (lf 5905842203) (lf 31339638464533) (lf 31339638464533)) (node (lf 761939) (lf 891809489148756016) (lf 761939) (lf 761939)) (lf 3195173) (lf 94562832187416)))) (node (node (node (node (lf 106663500726410) (lf 116553870278680) (lf 106663500726410) (lf 106663500726410)) (node (lf 100617327796375) (lf 137999850078246) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 8781532985775163473976) (lf 6510321749) (lf 6510321749)) (lf 3211569)) (node (node (lf 116560313417877) (lf 819741998432305182) (lf 116560313417877) (lf 116560313417877)) (node (lf 16980123837) (lf 1071984265065775208) (lf 16980123837) (lf 16980123837)) (lf 8929278100447367282850) (lf 3309923)) (node (node (lf 35736342732825) (lf 1008901982499110958) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729796874311) (lf 891794095985967124) (lf 57729796874311) (lf 57729796874311)) (lf 8523735087) (lf 954848888547205148)) (node (node (lf 130304812884133) (lf 1135030259856408672) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327403610181) (lf 7305703376888051138596) (lf 64327403610181) (lf 64327403610181)) (lf 114852565098911132447113276) (lf 1008911876090257472))) (node (node (node (lf 11476787339) (lf 8264852999531353325596) (lf 11476787339) (lf 11476787339)) (node (lf 11511056563710617616408) (lf 1130531061630828592) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14832803997) (lf 1071964470836396100) (lf 14832803997) (lf 14832803997)) (lf 3522875)) (node (node (lf 31337759301653) (lf 918821193858514974) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341871) (lf 792710506137124876) (lf 8523341871) (lf 8523341871)) (lf 16443547845) (lf 3416479)) (node (node (lf 10773348927598900822020) (lf 864791188845625398) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 100344827939109294114947140) (lf 8781532967083465801750) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315726385) (lf 918841536971112478)) (node (node (lf 8781505959783715651726) (lf 1071941932861472780) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 936838888352776228) (lf 1761367) (lf 1761367)) (lf 8389402689) (lf 963882476215304259))) (node (node (node (lf 3154370575) (lf 7527136358968959959068) (lf 3154370575) (lf 3154370575)) (node (lf 1007679) (lf 936856485035114564) (lf 1007679) (lf 1007679)) (node (lf 15101321375) (lf 1071971067906162768) (lf 15101321375) (lf 15101321375)) (lf 3457357)) (node (node (lf 1286299) (lf 9298023798844391161900) (lf 1286299) (lf 1286299)) (node (lf 106115624304824) (lf 8781388847497343172622) (lf 106115624304824) (lf 106115624304824)) (lf 16577781959) (lf 94568939094040)) (node (node (lf 1908903) (lf 1008911876090298432) (lf 1908903) (lf 1908903)) (node (lf 8707854107422429315212) (lf 1044931877552914464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16980549861) (lf 918841537910636588)) (node (node (lf 12953460909) (lf 1130500273559961622) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568553853078) (lf 1044926379995103270) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3440925) (lf 138549404876924))) (node (node (node (lf 14161191059) (lf 1008892086894460956) (lf 14161191059) (lf 14161191059)) (node (lf 1400987) (lf 1130533262130511942) (lf 1400987) (lf 1400987)) (lf 827459) (lf 3424599)) (node (node (lf 1302559) (lf 810743595270570030) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 675621313871790100) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139104127639757) (lf 10939777048)) (node (node (lf 8633859947400709554314) (lf 1135012667670364224) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 663625) (lf 1044943972181000224) (lf 663625) (lf 663625)) (lf 16577896681) (lf 1008905279020490804)) (node (node (lf 93091568025198314593337364) (lf 138004279394336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608356753915930) (lf 936845485422542896) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162407) (lf 864786790262095896)))) (node (node (node (node (lf 2483200005) (lf 112158642372632) (lf 2483200005) (lf 2483200005)) (node (lf 135801968320663) (lf 1071947981182058534) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 8781541992974418231352) (lf 6241820749) (lf 6241820749)) (lf 3424565)) (node (node (lf 47832447000599) (lf 7822284265248361283614) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992669) (lf 1071986464089030764) (lf 12684992669) (lf 12684992669)) (lf 7047258181) (lf 3309929)) (node (node (lf 10625756967207516225560) (lf 7822284277342989189172) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 57730333745221) (lf 1044916484390453268) (lf 57730333745221) (lf 57730333745221)) (lf 16040935598) (lf 1134992876326379548)) (node (node (lf 8707709976289488437388) (lf 738675560435449868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762089264516544363790356) (lf 8707655926492527198244) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1139548160517701820) (lf 1135014321366990912))) (node (node (node (lf 9887652997285959254020) (lf 8264916049926136627228) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12416639157) (lf 1130534360165761072) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 8781713136357328388164) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 48932092846103) (lf 1134993975972691998) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953575583) (lf 882782498684698636) (lf 12953575583) (lf 12953575583)) (lf 7047274567) (lf 3359103)) (node (node (lf 1368103) (lf 963870381587365942) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 792723697592205344) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 663601) (lf 963857187447791646)) (node (node (lf 35737416622125) (lf 792718756098211854) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426780905495) (lf 9002947946860493013028) (lf 65426780905495) (lf 65426780905495)) (lf 3449251) (lf 963886874261880899))) (node (node (node (lf 95668115988618) (lf 9298023790048298139676) (lf 95668115988618) (lf 95668115988618)) (node (lf 1564861) (lf 1044942876092203076) (lf 1564861) (lf 1564861)) (node (lf 53332287299617) (lf 1071986461069115480) (lf 53332287299617) (lf 53332287299617)) (lf 3408207)) (node (node (lf 1286173) (lf 1135001672419442732) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 828740402667782158) (lf 565315) (lf 565315)) (lf 1908967) (lf 107215269134360)) (node (node (lf 1908901) (lf 8265060184905422045248) (lf 1908901) (lf 1908901)) (node (lf 7449747471) (lf 882806686598234144) (lf 7449747471) (lf 7449747471)) (lf 139104664461493) (lf 95668450951214)) (node (node (lf 12282405043) (lf 91269867290656) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348761) (lf 7305739412282139934768) (lf 53332287348761) (lf 53332287348761)) (lf 3359007) (lf 85766739034136))) (node (node (node (lf 1220629) (lf 7527046288075924013086) (lf 1220629) (lf 1220629)) (node (lf 4362575925) (lf 114359611883600) (lf 4362575925) (lf 4362575925)) (lf 1990885) (lf 3178841)) (node (node (lf 86441664369572614550798350) (lf 8264961095818015064110) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125358554259650) (lf 891794094777696276) (lf 125358554259650) (lf 125358554259650)) (lf 139104127590573) (lf 774708756574732316)) (node (node (lf 59926672416805) (lf 117656200593480) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510223433) (lf 1107999865461932064) (lf 6510223433) (lf 6510223433)) (lf 135256306679992) (lf 1008906378532118582)) (node (node (lf 9002857885867424759972) (lf 792723704772952100) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056413) (lf 1098975073886994480) (lf 2056413) (lf 2056413)) (lf 3309863) (lf 864790088797028376)))) (node (node (node (node (lf 4764852231) (lf 1135030259721961496) (lf 4764852231) (lf 4764852231)) (node (lf 9076626847213796245654) (lf 1130511270421233712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 1071957873766629432) (lf 6241755165) (lf 6241755165)) (lf 3424567)) (node (node (lf 118208171532435) (lf 864777998329970718) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592311) (lf 792710503452639244) (lf 4362592311) (lf 4362592311)) (lf 7852564549) (lf 3211639)) (node (node (lf 1351843) (lf 954862082686779444) (lf 1351843) (lf 1351843)) (node (lf 7181279307) (lf 828744798566613014) (lf 7181279307) (lf 7181279307)) (lf 909421) (lf 878297595452440606)) (node (node (lf 61026184060943) (lf 891797947766325260) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726248130400518164) (lf 8707691955289546227748) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1040509) (lf 112163272884296))) (node (node (node (lf 11610988683) (lf 7084360458003596869660) (lf 11610988683) (lf 11610988683)) (node (lf 12953526453) (lf 882806692436803640) (lf 12953526453) (lf 12953526453)) (node (lf 6510338079) (lf 1062958370959065158) (lf 6510338079) (lf 6510338079)) (lf 3293509)) (node (node (lf 48932092911641) (lf 7822230229749414133804) (lf 48932092911641) (lf 48932092911641)) (node (lf 1581121) (lf 1071933684510818316) (lf 1581121) (lf 1581121)) (lf 7986798663) (lf 3473791)) (node (node (lf 10847144912192639614982) (lf 918834387998048310) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306155323589) (lf 1071946878649925664) (lf 130306155323589) (lf 130306155323589)) (lf 16443662515) (lf 89620801896478)) (node (node (lf 1369129474381430828) (lf 1044920335231418382) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 103367511432038389123694614) (lf 1071946878650351652) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3178765) (lf 116556688949315))) (node (node (node (lf 1712271) (lf 1008892084880998428) (lf 1712271) (lf 1712271)) (node (lf 2056381) (lf 1130534361507938372) (lf 2056381) (lf 2056381)) (node (lf 123709958095056) (lf 9076861061328427384936) (lf 123709958095056) (lf 123709958095056)) (lf 3375445)) (node (node (lf 85837127663781805736280084) (lf 8265060173910305767468) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 8560172033800502018062) (lf 1614019) (lf 1614019)) (lf 16040960235) (lf 112155286855704)) (node (node (lf 1044936280432230564) (lf 8265096213702441074752) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12322848423588385046542) (lf 1107986671322202144) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 13798732086116386390102) (lf 1008913530592428078)) (node (node (lf 16308953267) (lf 107762541953056) (lf 16308953267) (lf 16308953267)) (node (lf 53332287234073) (lf 882802289893998640) (lf 53332287234073) (lf 53332287234073)) (lf 3490079) (lf 86866250678296))) (node (node (node (lf 46732801187861) (lf 7084333437505344225310) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 1062963871671484496) (lf 4094074909) (lf 4094074909)) (lf 1990887) (lf 3473755)) (node (node (lf 999903581552459918) (lf 9298023799943902789678) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 98531217821732469624815622) (lf 7674584206371291693076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1067481769849749676) (lf 819740898585133084)) (node (node (lf 90673421184014633310388236) (lf 954875279644983372) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5839167571) (lf 1071984262045827104) (lf 5839167571) (lf 5839167571)) (lf 1024123) (lf 107215269199936)) (node (node (lf 1499191) (lf 936838892849070116) (lf 1499191) (lf 1499191)) (node (lf 2056415) (lf 9003056039848619868208) (lf 2056415) (lf 2056415)) (lf 3440941) (lf 100064014286872))))) (node (node (node (node (node (lf 1204363) (lf 1008911876090232856) (lf 1204363) (lf 1204363)) (node (lf 93696104730989123407855638) (lf 1130500274633703462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1663131) (lf 882806687940509752) (lf 1663131) (lf 1663131)) (lf 3457327)) (node (node (lf 116558702747794) (lf 810734799177547806) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953559221) (lf 138004682096728) (lf 12953559221) (lf 12953559221)) (lf 1925283) (lf 3408225)) (node (node (lf 35736342749209) (lf 95665967923246) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933166964805) (lf 7305793440084505690132) (lf 48933166964805) (lf 48933166964805)) (lf 1040495) (lf 918820090991370268)) (node (node (lf 130303739125925) (lf 1008922873220038740) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134419) (lf 747687704002871332) (lf 14430134419) (lf 14430134419)) (lf 2056427) (lf 963875879145463872))) (node (node (node (lf 9597722763) (lf 711654507863588892) (lf 9597722763) (lf 9597722763)) (node (lf 31339772813337) (lf 96767425839152) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101304989) (lf 936856480538820676) (lf 15101304989) (lf 15101304989)) (lf 3359035)) (node (node (lf 117659959222418) (lf 1134993975838048286) (lf 117659959222418) (lf 117659959222418)) (node (lf 4228309023) (lf 7674584201973245181964) (lf 4228309023) (lf 4228309023)) (lf 16443613413) (lf 3449251)) (node (node (lf 29140078338053) (lf 954862085505450036) (lf 29140078338053) (lf 29140078338053)) (node (lf 42336231399437) (lf 7674584207470803320854) (lf 42336231399437) (lf 42336231399437)) (lf 909361) (lf 878307491057238046)) (node (node (lf 7010555477762724118670) (lf 1044920335097200652) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098999269653364884) (lf 7674737337554715590692) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8523620417) (lf 8456306755))) (node (node (node (lf 1171471) (lf 8264961085922410414108) (lf 1171471) (lf 1171471)) (node (lf 499755) (lf 1130538758749208632) (lf 499755) (lf 499755)) (node (lf 778271) (lf 9076861042636729712710) (lf 778271) (lf 778271)) (lf 3375437)) (node (node (lf 1269787) (lf 864785691287486508) (lf 1269787) (lf 1269787)) (node (lf 96716463925156082222497824) (lf 1107963581577822222) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 16577847527) (lf 89620801110040)) (node (node (lf 15637733541) (lf 918839882200711232) (lf 15637733541) (lf 15637733541)) (node (lf 8117504253868195217548) (lf 882802288551657504) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16980549875) (lf 94568939323436)) (node (node (lf 12953460911) (lf 792718756500865044) (lf 12953460911) (lf 12953460911)) (node (lf 999917328870719638) (lf 882796792335859750) (lf 999917328870719638) (lf 999917328870719638)) (lf 3522841) (lf 1135030259721961539))) (node (node (node (lf 1543675923) (lf 7896161312436369653788) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 1044943975603830854) (lf 1466539) (lf 1466539)) (lf 15101296848) (lf 3539285)) (node (node (lf 990895282651873428) (lf 9298122878036193493036) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 46734412161093) (lf 1071934784022446094) (lf 46734412161093) (lf 46734412161093)) (lf 8389500973) (lf 117660831105048)) (node (node (lf 11611234443) (lf 963875881829974080) (lf 11611234443) (lf 11611234443)) (node (lf 6510223437) (lf 1071964470836232224) (lf 6510223437) (lf 6510223437)) (lf 16577781943) (lf 107214463893556)) (node (node (lf 64325255864357) (lf 8255111200) (lf 64325255864357) (lf 64325255864357)) (node (lf 761931) (lf 8560181059691454447664) (lf 761931) (lf 761931)) (lf 3227941) (lf 918828887084204056)))) (node (node (node (node (lf 1409392645) (lf 123151745351704) (lf 1409392645) (lf 1409392645)) (node (lf 135801968418967) (lf 1044926383417786406) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321741) (lf 891813887195267128) (lf 6510321741) (lf 6510321741)) (lf 3244337)) (node (node (lf 1237015) (lf 8264961087021922041886) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 1130534363923857512) (lf 12685058221) (lf 12685058221)) (lf 1876069) (lf 3342691)) (node (node (lf 53328528777241) (lf 1135002772065714222) (lf 53328528777241) (lf 53328528777241)) (node (lf 57730333745223) (lf 8560181044298291658772) (lf 57730333745223) (lf 57730333745223)) (lf 16040935654) (lf 963859940924637212)) (node (node (lf 6936768500368374268044) (lf 129752774959212) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933972254741) (lf 7674638258362913259556) (lf 48933972254741) (lf 48933972254741)) (lf 1139548161054703836) (lf 1008913531800387648))) (node (node (node (lf 7453250302387237781643) (lf 711654511487467548) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1405158271937331224) (lf 1062946279485440048) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16980353229) (lf 1098986069003272260) (lf 16980353229) (lf 16980353229)) (lf 3350935)) (node (node (lf 48929945346069) (lf 954849990877544478) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341855) (lf 8560081960708442816524) (lf 8523341855) (lf 8523341855)) (lf 16443547813) (lf 3441021)) (node (node (lf 12148121765) (lf 8265006136212335362102) (lf 12148121765) (lf 12148121765)) (node (lf 100344237589254090412032012) (lf 1071939182068957206) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 892977) (lf 954852741804097566)) (node (node (lf 8781505959783715618958) (lf 85221680873486) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426915254343) (lf 8560226089090658467876) (lf 65426915254343) (lf 65426915254343)) (lf 794689) (lf 1008918473160097859))) (node (node (node (lf 10671480971) (lf 7822284264148849655836) (lf 10671480971) (lf 10671480971)) (node (lf 417835) (lf 107758045659163) (lf 417835) (lf 417835)) (node (lf 14967038111) (lf 9076861048134287851600) (lf 14967038111) (lf 14967038111)) (lf 3490125)) (node (node (lf 1302683) (lf 864785694911365164) (lf 1302683) (lf 1302683)) (node (lf 106115624304816) (lf 747675609374965774) (lf 106115624304816) (lf 106115624304816)) (lf 15503777959) (lf 107213926793240)) (node (node (lf 1450149) (lf 1135012667535720512) (lf 1450149) (lf 1450149)) (node (lf 8707854109071898083468) (lf 1062946276330831904) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16980549845) (lf 1008900880973979692)) (node (node (lf 1581233) (lf 1130512368188047382) (lf 1581233) (lf 1581233)) (node (lf 53332287348821) (lf 1062940778773020710) (lf 53332287348821) (lf 53332287348821)) (lf 3473693) (lf 138546921832515))) (node (node (node (lf 12013723795) (lf 1134992876461064220) (lf 12013723795) (lf 12013723795)) (node (lf 2056363) (lf 1071965573368102982) (lf 2056363) (lf 2056363)) (lf 106994141370981130044981282) (lf 3473751)) (node (node (lf 18144022421519) (lf 8264952088618760306734) (lf 18144022421519) (lf 18144022421519)) (node (lf 1026937276964839618) (lf 792714901499150356) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 139104127639725) (lf 8456265752)) (node (node (lf 1417261) (lf 954875276826345544) (lf 1417261) (lf 1417261)) (node (lf 794705) (lf 1062958370958917664) (lf 794705) (lf 794705)) (lf 16577896633) (lf 1135006070465912884)) (node (node (lf 134702322573461) (lf 129752774836256) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827037) (lf 1044931877553242160) (lf 1827037) (lf 1827037)) (lf 3211559) (lf 95662343831576)))) (node (node (node (node (lf 4630683653) (lf 1008922871206674456) (lf 4630683653) (lf 4630683653)) (node (lf 7010591510958326464662) (lf 828759098861748272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369941) (lf 936849883469054008) (lf 8389369941) (lf 8389369941)) (lf 3473717)) (node (node (lf 47832447049751) (lf 7896071241543333707806) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 1130538762373087342) (lf 16980091053) (lf 16980091053)) (lf 7047258149) (lf 3506539)) (node (node (lf 10625756967207516209176) (lf 8265006135112823734324) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 57730333810761) (lf 1071938082557329428) (lf 57730333810761) (lf 57730333810761)) (lf 16040902830) (lf 85770363232284)) (node (node (lf 1433647) (lf 747682759690207244) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 8781442902787499622436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9335178535360133824700) (lf 105564056043584))) (node (node (node (lf 9887797112474035109892) (lf 774704906270769180) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12953526455) (lf 1130537658700693552) (lf 12953526455) (lf 12953526455)) (node (lf 6510338135) (lf 9076861041537218084932) (lf 6510338135) (lf 6510338135)) (lf 3178821)) (node (node (lf 31338296188949) (lf 7084333445201925619756) (lf 31338296188949) (lf 31338296188949)) (node (lf 12819292335) (lf 891789697939456012) (lf 12819292335) (lf 12819292335)) (lf 7047274535) (lf 3383707)) (node (node (lf 10846928735012479320070) (lf 1008906378532159542) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939109294114897932) (lf 936838887815544864) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7986913395) (lf 963877533244899358)) (node (node (lf 3288719405) (lf 1130500273023090702) (lf 3288719405) (lf 3288719405)) (node (lf 103367511432038939215151174) (lf 9076734923155465437220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3482023) (lf 1008922871206674499))) (node (node (node (lf 1171597) (lf 864776898818342940) (lf 1171597) (lf 1171597)) (node (lf 1548467) (lf 1130531062973005892) (lf 1548467) (lf 1548467)) (node (lf 6510288929) (lf 1099008059235991640) (lf 6510288929) (lf 6510288929)) (lf 3440975)) (node (node (lf 18143888187405) (lf 94566456295468) (lf 18143888187405) (lf 18143888187405)) (node (lf 581699) (lf 8707691943194918322190) (lf 581699) (lf 581699)) (lf 1908965) (lf 10939334680)) (node (node (lf 1515697) (lf 9298077853035035983936) (lf 1515697) (lf 1515697)) (node (lf 7449698375) (lf 891813885987192864) (lf 7449698375) (lf 7449698375)) (lf 139104664330421) (lf 107214061240366)) (node (node (lf 12148170899) (lf 96767425511456) (lf 12148170899) (lf 12148170899)) (node (lf 48934106505241) (lf 828759094365454384) (lf 48934106505241) (lf 48934106505241)) (lf 3408159) (lf 1008892084880637976))) (node (node (node (lf 29139004497941) (lf 8264916051025648255006) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362575917) (lf 138002668650576) (lf 4362575917) (lf 4362575917)) (lf 1876163) (lf 3359067)) (node (node (lf 855771350710796430) (lf 819750798149206062) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026937276964839618) (lf 81369766297620) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 139104127393965) (lf 878296495806578716)) (node (node (lf 59926672416781) (lf 1135030259721961544) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101206733) (lf 127550328864800) (lf 15101206733) (lf 15101206733)) (lf 16510779576) (lf 1135007169977540662)) (node (node (lf 9002857885867424759956) (lf 882795697320525860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810587) (lf 1107982273275953200) (lf 1810587) (lf 1810587)) (lf 3326247) (lf 98960878764056)))) (node (node (node (node (lf 2617434119) (lf 123153758814232) (lf 2617434119) (lf 2617434119)) (node (lf 9076653869361651826838) (lf 891809493645049904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 9076861034940148318264) (lf 8389369885) (lf 8389369885)) (lf 3506487)) (node (node (lf 118209782145171) (lf 918821190503039006) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592303) (lf 1062926485121400844) (lf 4362592303) (lf 4362592303)) (lf 7852564517) (lf 3252619)) (node (node (lf 1368227) (lf 98964502806580) (lf 1368227) (lf 1368227)) (node (lf 15772262603) (lf 891795194289324054) (lf 15772262603) (lf 15772262603)) (lf 7449976881) (lf 810737553727979550)) (node (node (lf 61026049777679) (lf 1130512367516958732) (lf 61026049777679) (lf 61026049777679)) (node (lf 117112149942421) (lf 7305793448880598712356) (lf 117112149942421) (lf 117112149942421)) (lf 8523849825) (lf 116553870278723))) (node (node (node (lf 95118293049483) (lf 810733699665920028) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953526453) (lf 1130512370469748792) (lf 12953526453) (lf 12953526453)) (node (lf 778327) (lf 1071965570348023878) (lf 778327) (lf 778327)) (lf 3342661)) (node (node (lf 10330428900450345598996) (lf 8264952087519248678956) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953509409) (lf 9076861010750892507148) (lf 35737953509409) (lf 35737953509409)) (lf 7986798631) (lf 3506559)) (node (node (lf 12282355879) (lf 954863185017077814) (lf 12282355879) (lf 12282355879)) (node (lf 114912724033677) (lf 1107975676205760544) (lf 114912724033677) (lf 114912724033677)) (lf 16577880275) (lf 86869874860062)) (node (node (lf 106114751783085) (lf 1130531059349127182) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804653068487) (lf 9076861023945032040484) (lf 135804653068487) (lf 135804653068487)) (lf 3244301) (lf 1008923970718318659))) (node (node (node (lf 1450125) (lf 1134992876326420508) (lf 1450125) (lf 1450125)) (node (lf 1564851) (lf 936857584546742342) (lf 1564851) (lf 1564851)) (node (lf 123709958095056) (lf 9076870070726705397868) (lf 123709958095056) (lf 123709958095056)) (lf 3391829)) (node (node (lf 85837127663781805736280076) (lf 918828890439909420) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 891790797451083790) (lf 1630403) (lf 1630403)) (lf 15906726091) (lf 112163272884248)) (node (node (lf 1400875) (lf 9298113881832055013440) (lf 1400875) (lf 1400875)) (node (lf 12322920488879407054862) (lf 891820483057057824) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 13798700558169410289718) (lf 95665967882286)) (node (node (lf 8929043885775664726162) (lf 108862053597216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12691792317210438467608) (lf 8560172052492199690288) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3522847) (lf 1008893184392282136))) (node (node (node (lf 99516339626131) (lf 783713201413275678) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107765) (lf 1130534362313244752) (lf 8389107765) (lf 8389107765)) (lf 1892547) (lf 3490139)) (node (node (lf 8191210140077751713934) (lf 864786794422992942) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14362927298) (lf 792714904183635988) (lf 14362927298) (lf 14362927298)) (lf 1135037413930401964) (lf 864776894858919964)) (node (node (lf 90673421238059478307651596) (lf 963882478899740748) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 1108013059601661984) (lf 14430150867) (lf 14430150867)) (lf 1040507) (lf 918839882200670272)) (node (node (lf 31339772698647) (lf 1130517866685792292) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826971) (lf 9076843016143592292400) (lf 1826971) (lf 1826971)) (lf 3457325) (lf 105557948629016))))) (node (node (node (node (node (lf 1335443) (lf 1135012667535654936) (lf 1335443) (lf 1335443)) (node (lf 101717107957911) (lf 882796796832153638) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956932425629850) (lf 8560172056890246201400) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3506479)) (node (node (lf 116560313360530) (lf 8264952079822667284510) (lf 116560313360530) (lf 116560313360530)) (node (lf 12953559213) (lf 1062977065811017832) (lf 12953559213) (lf 12953559213)) (lf 1990851) (lf 3514795)) (node (node (lf 53328528793625) (lf 8265096203806836424750) (lf 53328528793625) (lf 53328528793625)) (node (lf 57729259987013) (lf 882786896731209748) (lf 57729259987013) (lf 57729259987013)) (lf 8523735087) (lf 918841536836894748)) (node (node (lf 130303739125901) (lf 1008923972731666518) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 6789194542823244169252) (lf 1744981) (lf 1744981)) (lf 2072701) (lf 963877535526600768))) (node (node (node (lf 11476770955) (lf 7526983236581629083676) (lf 11476770955) (lf 11476770955)) (node (lf 35737953558553) (lf 138000521166896) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832804045) (lf 1044942872669519940) (lf 14832804045) (lf 14832804045)) (lf 3391803)) (node (node (lf 117659959279767) (lf 86869874901022) (lf 117659959279767) (lf 117659959279767)) (node (lf 8523341879) (lf 738667310608580620) (lf 8523341879) (lf 8523341879)) (lf 15906676933) (lf 3187075)) (node (node (lf 10773348927599370608674) (lf 1008905281033994292) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535388872717) (lf 792716003695263766) (lf 44535388872717) (lf 44535388872717)) (lf 7449747505) (lf 86866250981406)) (node (node (lf 8781505959783715651750) (lf 1130531059214909452) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098995421161226388) (lf 891802892078989348) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1024097) (lf 13087260744))) (node (node (node (lf 3154239499) (lf 819740902544556060) (lf 3154239499) (lf 3154239499)) (node (lf 1007677) (lf 891820488761327684) (lf 1007677) (lf 1007677)) (node (lf 8523603999) (lf 1044949469739286608) (lf 8523603999) (lf 8523603999)) (lf 3391821)) (node (node (lf 237595) (lf 7527136367765052981292) (lf 237595) (lf 237595)) (node (lf 869299194305118384) (lf 7674584203072756809742) (lf 869299194305118384) (lf 869299194305118384)) (lf 16040911047) (lf 86865915133976)) (node (node (lf 1450151) (lf 954868679756546112) (lf 1450151) (lf 1450151)) (node (lf 8707800064226900869260) (lf 891809487940616224) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443662517) (lf 107213927022636)) (node (node (lf 12953460909) (lf 1130512368053829652) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568553951382) (lf 891803991590617126) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375389) (lf 123156242088032))) (node (node (node (lf 10134659219) (lf 8265096193911231774748) (lf 10134659219) (lf 10134659219)) (node (lf 1466523) (lf 1130531063107223622) (lf 1466523) (lf 1466523)) (lf 843877) (lf 3359063)) (node (node (lf 990895282651873420) (lf 1008900882987483180) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681079912863791333380) (lf 9076861011850404134926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315497005) (lf 123151745310744)) (node (node (lf 15772000427) (lf 9298167925027583557696) (lf 15772000427) (lf 15772000427)) (node (lf 663629) (lf 1107993268392067104) (lf 663629) (lf 663629)) (lf 16577650871) (lf 954862087988478004)) (node (node (lf 64325255864341) (lf 16845045792) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007709) (lf 8707755012281399296048) (lf 1007709) (lf 1007709)) (lf 3309861) (lf 1008900880973791256)))) (node (node (node (node (lf 2483134469) (lf 8456306712) (lf 2483134469) (lf 2483134469)) (node (lf 105015642742935) (lf 1130531060959739942) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389402717) (lf 8560181064089500958776) (lf 8389402717) (lf 8389402717)) (lf 3375413)) (node (node (lf 30238650343447) (lf 864777994706092062) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058205) (lf 1130537662458789992) (lf 12685058205) (lf 12685058205)) (lf 7315726437) (lf 3178857)) (node (node (lf 53330676293661) (lf 819754096684089396) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852101) (lf 936830092259754004) (lf 48933703852101) (lf 48933703852101)) (lf 131407344877742) (lf 963856087936163868)) (node (node (lf 8707655931444491223180) (lf 698136016963354636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 64327403610133) (lf 792723700276658212) (lf 64327403610133) (lf 64327403610133)) (lf 1139548161054703804) (lf 1135012670153392192))) (node (node (node (lf 1155085) (lf 7084324429206577840156) (lf 1155085) (lf 1155085)) (node (lf 106115288719541) (lf 1130533260654116912) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832738461) (lf 8707908145663846449220) (lf 14832738461) (lf 14832738461)) (lf 3375425)) (node (node (lf 31338296188951) (lf 963857190132301854) (lf 31338296188951) (lf 31338296188951)) (node (lf 12953575607) (lf 8707691942095406694412) (lf 12953575607) (lf 12953575607)) (lf 15369543845) (lf 3473789)) (node (node (lf 15369347237) (lf 864791192469504054) (lf 15369347237) (lf 15369347237)) (node (lf 100344827885064449117683724) (lf 9076861016248450646038) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 860209) (lf 954849988058832926)) (node (node (lf 8781505959233624260750) (lf 738675560569667598) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 8707800041680603316260) (lf 48934106488855) (lf 48934106488855)) (lf 3293443) (lf 1135019264605519939))) (node (node (node (lf 11745222795) (lf 7896071240443822080028) (lf 11745222795) (lf 11745222795)) (node (lf 1007667) (lf 107762542116932) (lf 1007667) (lf 1007667)) (node (lf 1843297) (lf 1062977062656868440) (lf 1843297) (lf 1843297)) (lf 3539277)) (node (node (lf 1269907) (lf 963864884029227052) (lf 1269907) (lf 1269907)) (node (lf 106115624272048) (lf 792711605648752654) (lf 106115624272048) (lf 106115624272048)) (lf 1908841) (lf 98966985670680)) (node (node (lf 15637815461) (lf 105561572573248) (lf 15637815461) (lf 15637815461)) (node (lf 7449747527) (lf 1071953475719790624) (lf 7449747527) (lf 7449747527)) (lf 16980549813) (lf 94566456254508)) (node (node (lf 1466419) (lf 1130531059885998102) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 9076861025044543668262) (lf 48934106603593) (lf 48934106603593)) (lf 3490077) (lf 711654505045000216))) (node (node (node (lf 14161207443) (lf 7084324430306089467934) (lf 14161207443) (lf 14161207443)) (node (lf 2056347) (lf 1130534361642156102) (lf 2056347) (lf 2056347)) (lf 1892581) (lf 3490135)) (node (node (lf 86441664234464075638292494) (lf 7084369475098456277038) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 116561924366530) (lf 828743699054985236) (lf 116561924366530) (lf 116561924366530)) (lf 130307900154029) (lf 734173611149213724)) (node (node (lf 24741897609229) (lf 1008918473160097864) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448841) (lf 1071965570347876384) (lf 5436448841) (lf 5436448841)) (lf 16443580601) (lf 98964502765620)) (node (node (lf 134702591025301) (lf 138005219033120) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810643) (lf 1062946276331159600) (lf 1810643) (lf 1810643)) (lf 3227943) (lf 1008901980485435416)))) (node (node (node (node (lf 4630814725) (lf 116556688949272) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651925158) (lf 1130504673351368752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 1044936275599753272) (lf 6241820701) (lf 6241820701)) (lf 3506485)) (node (node (lf 84023517546404981246148614) (lf 8265006123018195828766) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091037) (lf 639588118806249484) (lf 16980091037) (lf 16980091037)) (lf 7315693637) (lf 3285391)) (node (node (lf 303139) (lf 864790092957876276) (lf 303139) (lf 303139)) (node (lf 12101460473106039095364) (lf 9076861015148939018260) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 131407344877742) (lf 774708756708950046)) (node (node (lf 26941189316623) (lf 792718755963994124) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974708232082422267924) (lf 7674674287159932289060) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8523800687) (lf 105561572532288))) (node (node (node (lf 9887797121270128132100) (lf 7084333436405832597532) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953526455) (lf 1107982275759226928) (lf 12953526455) (lf 12953526455)) (node (lf 794719) (lf 936857580050448454) (lf 794719) (lf 794719)) (lf 3195205)) (node (node (lf 48930482233365) (lf 783720897994670124) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819292319) (lf 1044912086343942156) (lf 12819292319) (lf 12819292319)) (lf 7986864231) (lf 3408255)) (node (node (lf 10847144912193109418018) (lf 100064014434358) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130305886871749) (lf 90165859352608) (lf 130305886871749) (lf 130305886871749)) (lf 7986896979) (lf 1008893184392585246)) (node (node (lf 4362477615) (lf 882790748645785614) (lf 4362477615) (lf 4362477615)) (node (lf 103366625961301253300994070) (lf 1044925280483475492) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3514795) (lf 1135023662652096579))) (node (node (node (lf 11879440525) (lf 954848888547246108) (lf 11879440525) (lf 11879440525)) (node (lf 1548459) (lf 1062957274601717828) (lf 1548459) (lf 1548459)) (node (lf 6510223393) (lf 1108015258624950360) (lf 6510223393) (lf 6510223393)) (lf 3457359)) (node (node (lf 85835946946058649289785356) (lf 7822338316140471222316) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 7305793436785970806798) (lf 614467) (lf 614467)) (lf 7449976939) (lf 4832387096)) (node (node (lf 1908913) (lf 918839885556187200) (lf 1908913) (lf 1908913)) (node (lf 7449665551) (lf 101160975794208) (lf 7449665551) (lf 7449665551)) (lf 2023543) (lf 918841538044854318)) (node (node (lf 16308936883) (lf 101165472088096) (lf 16308936883) (lf 16308936883)) (node (lf 53332287332377) (lf 8707691961886615994416) (lf 53332287332377) (lf 53332287332377)) (lf 3440927) (lf 85770362912792))) (node (node (node (lf 46731190542357) (lf 9297933719155262193694) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575901) (lf 1044949473161969744) (lf 4362575901) (lf 4362575901)) (lf 1876131) (lf 3391835)) (node (node (lf 999886538786652302) (lf 864786790799114286) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 1071938082556870676) (lf 1630279) (lf 1630279)) (lf 1135037413930598604) (lf 878297595318222876)) (node (node (lf 59926403915789) (lf 123153758814280) (lf 59926403915789) (lf 59926403915789)) (node (lf 15034097868) (lf 130849266401312) (lf 15034097868) (lf 15034097868)) (lf 135256306679992) (lf 100064014393398)) (node (node (lf 9002839869819446395028) (lf 891802896575283236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827027) (lf 8707908134668730171440) (lf 1827027) (lf 1827027)) (lf 3375405) (lf 1008905279020367896)))) (node (node (node (node (lf 4764917767) (lf 138546921832472) (lf 4764917767) (lf 4764917767)) (node (lf 9076653868811560468630) (lf 1130512369932877872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 891820484265033796) (lf 15101305045) (lf 15101305045)) (lf 3178809)) (node (node (lf 118209782210711) (lf 954849988058873886) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592287) (lf 1071933684510359564) (lf 4362592287) (lf 4362592287)) (lf 6778560549) (lf 3277175)) (node (node (lf 1400995) (lf 8265060178308352278580) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 82469277925398) (lf 13758980235) (lf 13758980235)) (lf 909417) (lf 810734798842003486)) (node (node (lf 91277957943850287122169894) (lf 936833944040112140) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704470204565) (lf 7674728330355460833316) (lf 134704470204565) (lf 134704470204565)) (lf 8523849793) (lf 117658683621448))) (node (node (node (lf 11611119757) (lf 7896017197248293535772) (lf 11611119757) (lf 11611119757)) (node (lf 1515701) (lf 138001058037816) (lf 1515701) (lf 1515701)) (node (lf 8523604055) (lf 8707908146763358076998) (lf 8523604055) (lf 8523604055)) (lf 3162439)) (node (node (lf 10330573015638421454868) (lf 7084369473998944649260) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 4362543153) (lf 882783596853854222) (lf 4362543153) (lf 4362543153)) (lf 6912794663) (lf 3539327)) (node (node (lf 127005875364007) (lf 963870384271835190) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323533) (lf 91265370996768) (lf 130306155323533) (lf 130306155323533)) (lf 9224480056519836713138) (lf 783720904101576748)) (node (node (lf 11879702701) (lf 1062934733740933134) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068439) (lf 792724799788285990) (lf 135804653068439) (lf 135804653068439)) (lf 3293453) (lf 1135024762163740739))) (node (node (node (lf 1712269) (lf 85770363273244) (lf 1712269) (lf 1712269)) (node (lf 1564843) (lf 1130517868967493702) (lf 1564843) (lf 1564843)) (lf 15101313244) (lf 3424597)) (node (node (lf 85837127663780156267462668) (lf 8265096202707324796972) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 8560181040999756775438) (lf 1663171) (lf 1663171)) (lf 15906726059) (lf 116553870237720)) (node (node (lf 3154485291) (lf 954868682575216704) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879004368910) (lf 107758045659168) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 16577880279) (lf 819754099167117364)) (node (node (lf 1482805) (lf 138001997414432) (lf 1482805) (lf 1482805)) (node (lf 12691792317210304249880) (lf 8707746005082144538672) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3211553) (lf 86869874556952))) (node (node (node (lf 117108525670547) (lf 8264925058224903012382) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009373) (lf 127553751547992) (lf 4094009373) (lf 4094009373)) (lf 1892515) (lf 3539291)) (node (node (lf 18144022470681) (lf 954858784151896110) (lf 18144022470681) (lf 18144022470681)) (node (lf 15436669122) (lf 7305739396888977145876) (lf 15436669122) (lf 15436669122)) (lf 1135037413527748780) (lf 878307490923020316)) (node (node (lf 90673421238057828838834188) (lf 1008918475173527628) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16309199059) (lf 1108015258624950304) (lf 16309199059) (lf 16309199059)) (lf 1007723) (lf 954868685058244672)) (node (node (lf 65424767508519) (lf 90170356072484) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056403) (lf 8781713125362212110384) (lf 2056403) (lf 2056403)) (lf 3506477) (lf 918839882200645656))))) (node (node (node (node (node (lf 1597587) (lf 105561572507672) (lf 1597587) (lf 1597587)) (node (lf 135802102669463) (lf 1130512369261789222) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 8707746009480191049784) (lf 1810525) (lf 1810525)) (lf 3522863)) (node (node (lf 954862087519248530) (lf 810734802801426462) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953559197) (lf 1130533264412213352) (lf 12953559197) (lf 12953559197)) (lf 1990819) (lf 3195235)) (node (node (lf 53330676293663) (lf 963865986225324078) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933703852103) (lf 8560172037099036901396) (lf 48933703852103) (lf 48933703852103)) (lf 909359) (lf 954852741669879836)) (node (node (lf 130304007577741) (lf 1135024762298269782) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327135158341) (lf 7231916400593078714404) (lf 64327135158341) (lf 64327135158341)) (lf 8389566573) (lf 1008911880586788928))) (node (node (node (lf 13624254603) (lf 7895918118056491204636) (lf 13624254603) (lf 13624254603)) (node (lf 35737953542169) (lf 1044931880975925296) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353237) (lf 1062957271447437380) (lf 16980353237) (lf 16980353237)) (lf 3473723)) (node (node (lf 18143619768341) (lf 9298077834343338311710) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228243487) (lf 6789194529629104635916) (lf 4228243487) (lf 4228243487)) (lf 15906676901) (lf 3219847)) (node (node (lf 10773348923200854310916) (lf 1135006070600597556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928551661581) (lf 8781478923887937257494) (lf 59928551661581) (lf 59928551661581)) (lf 893033) (lf 918821190502998046)) (node (node (lf 8781442908838841073806) (lf 1062934733606715404) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269653250196) (lf 8560181053094384680996) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1024065) (lf 954875276826345539))) (node (node (node (lf 3154239495) (lf 864776895194464284) (lf 3154239495) (lf 3154239495)) (node (lf 516139) (lf 1130512371275055172) (lf 516139) (lf 516139)) (node (lf 15101321431) (lf 1062963868517204048) (lf 15101321431) (lf 15101321431)) (lf 3440973)) (node (node (lf 253979) (lf 8265006130714777223212) (lf 253979) (lf 253979)) (node (lf 869299194305118384) (lf 738668410120208398) (lf 869299194305118384) (lf 869299194305118384)) (lf 16040911015) (lf 107212987154456)) (node (node (lf 1515687) (lf 963875879145504832) (lf 1515687) (lf 1515687)) (node (lf 8707854109071898132620) (lf 96762929217568) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664576181) (lf 918828892922937388)) (node (node (lf 1450157) (lf 1130538756333289492) (lf 1450157) (lf 1450157)) (node (lf 1108003719927611542) (lf 936839987864404006) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3391773) (lf 123153758814275))) (node (node (node (lf 12013707411) (lf 954848891365916700) (lf 12013707411) (lf 12013707411)) (node (lf 2056371) (lf 1062958374113345606) (lf 2056371) (lf 2056371)) (lf 942181) (lf 3408215)) (node (node (lf 8117414155484147122316) (lf 1135001672554086444) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115941660810297348) (lf 675621310113693716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68726792233005) (lf 138546787147800)) (node (node (lf 15772016811) (lf 1008911878103760960) (lf 15772016811) (lf 15772016811)) (node (lf 6510223433) (lf 108857557303328) (lf 6510223433) (lf 6510223433)) (lf 1112522164304265398) (lf 963869287243235380)) (node (node (lf 93089501971846011145191444) (lf 127553751547936) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 679963) (lf 8781541988576371720240) (lf 679963) (lf 679963)) (lf 3326245) (lf 94566456066072)))) (node (node (node (node (lf 4630618117) (lf 1008918473160097816) (lf 4630618117) (lf 4630618117)) (node (lf 135802505322647) (lf 1062940781927301158) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321693) (lf 8707755016679445807160) (lf 6510321693) (lf 6510321693)) (lf 3391797)) (node (node (lf 47830836387863) (lf 7527136360068471586846) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091061) (lf 1130538761970434152) (lf 16980091061) (lf 16980091061)) (lf 7852597349) (lf 3211625)) (node (node (lf 53330676293657) (lf 864790089333997620) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874309) (lf 8781587009179482718228) (lf 57729796874309) (lf 57729796874309)) (lf 131407344877742) (lf 1008892084880957468)) (node (node (lf 8707709976289488486540) (lf 85221546655756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400632900) (lf 8560081973902582349860) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1139548161054572732) (lf 1135012667535679552))) (node (node (node (lf 42334217805837) (lf 7527046286976412385308) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639157) (lf 1071953478740197424) (lf 12416639157) (lf 12416639157)) (node (lf 16980353181) (lf 8781695121958818873412) (lf 16980353181) (lf 16980353181)) (lf 3408193)) (node (node (lf 48930482233367) (lf 1008893186406088734) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953575599) (lf 7305793435686459179020) (lf 12953575599) (lf 12953575599)) (lf 1892455) (lf 3506557)) (node (node (lf 1026919682631049378) (lf 918834384642572342) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 100344827939109294114947084) (lf 9003083047152732979222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7047094321) (lf 963859941058854942)) (node (node (lf 1450033) (lf 747682759824424974) (lf 1450033) (lf 1450033)) (node (lf 65426915254295) (lf 8781587017975575740452) (lf 65426915254295) (lf 65426915254295)) (lf 3350935) (lf 112158642372675))) (node (node (node (lf 11745353871) (lf 8265006121918684200988) (lf 11745353871) (lf 11745353871)) (node (lf 94905178124558540946620442) (lf 138001863344196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321697) (lf 1071984262045827160) (lf 6510321697) (lf 6510321697)) (lf 3359055)) (node (node (lf 1269899) (lf 1008900880974020652) (lf 1269899) (lf 1269899)) (node (lf 106115490054320) (lf 8560081961807954444302) (lf 106115490054320) (lf 106115490054320)) (lf 1621353597059760200) (lf 105557613084696)) (node (node (lf 1515685) (lf 7822338327135587500096) (lf 1515685) (lf 1515685)) (node (lf 5436399631) (lf 1107982273275625504) (lf 5436399631) (lf 5436399631)) (lf 16443416757) (lf 878307492130979886)) (node (node (lf 3691421747) (lf 90170355646496) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603545) (lf 7231952435987167510576) (lf 48934106603545) (lf 48934106603545)) (lf 3522845) (lf 864776894657298456))) (node (node (node (lf 7748434236364146507923) (lf 774706002158518302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150015983770) (lf 1130538759688732742) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1925349) (lf 3539287)) (node (node (lf 86441664369572614550798358) (lf 819750794525327406) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 125358017388738) (lf 882786895388737556) (lf 125358017388738) (lf 125358017388738)) (lf 139104127590605) (lf 711654507528044572)) (node (node (lf 26941055082509) (lf 116556688949320) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223437) (lf 1107994367903711264) (lf 6510223437) (lf 6510223437)) (lf 16510779624) (lf 864791188510081078)) (node (node (lf 6936804533563976614036) (lf 747687708499165220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810635) (lf 1071953475720118320) (lf 1810635) (lf 1810635)) (lf 3260711) (lf 95665967710232)))) (node (node (node (node (lf 2617368583) (lf 117656200593432) (lf 2617368583) (lf 2617368583)) (node (lf 9076653869361651925142) (lf 882802294390292528) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369933) (lf 1062950674377670712) (lf 8389369933) (lf 8389369933)) (lf 3359031)) (node (node (lf 100615985488019) (lf 9298023791147809767454) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 738667307118886924) (lf 1564735) (lf 1564735)) (lf 7315693605) (lf 3482023)) (node (node (lf 319523) (lf 918833285130944564) (lf 319523) (lf 319523)) (node (lf 630859) (lf 792716001010778134) (lf 630859) (lf 630859)) (lf 7449976937) (lf 878296495940796446)) (node (node (lf 61026184060967) (lf 882790748511567884) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726246480931749908) (lf 828752497295687716) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 115457101795695841518534718) (lf 112155286896707))) (node (node (node (lf 10537246859) (lf 8264925057125391384604) (lf 10537246859) (lf 10537246859)) (node (lf 1515703) (lf 1130538758212337712) (lf 1515703) (lf 1515703)) (node (lf 8523620447) (lf 1044943972181147718) (lf 8523620447) (lf 8523620447)) (lf 3227973)) (node (node (lf 48932092846101) (lf 8264925065921484406828) (lf 48932092846101) (lf 48932092846101)) (node (lf 12819226783) (lf 1062926485121859596) (lf 12819226783) (lf 12819226783)) (lf 7449927719) (lf 3441023)) (node (node (lf 10847144907794593103878) (lf 8265060179407863906358) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871693) (lf 1062939679260966944) (lf 130305886871693) (lf 130305886871693)) (lf 16577896691) (lf 1134993975838007326)) (node (node (lf 4362477613) (lf 891797947900542990) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151126) (lf 1062939679261392932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3547567) (lf 116559172321364))) (node (node (node (lf 1450127) (lf 963856087936204828) (lf 1450127) (lf 1450127)) (node (lf 1548443) (lf 1071964473856475204) (lf 1548443) (lf 1548443)) (node (lf 106389051217826615441096736) (lf 8781713156148537688168) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3539279)) (node (node (lf 85837127537679366701088780) (lf 7896125292435443646508) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 882783598196326414) (lf 680003) (lf 680003)) (lf 109412288176133265261412394) (lf 13086818328)) (node (node (lf 1908921) (lf 7896161332227578953792) (lf 1908921) (lf 1908921)) (node (lf 12322920488879407054918) (lf 1071957873766367264) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 69826975031351) (lf 1008901980485607470)) (node (node (lf 12282388627) (lf 107756703186971) (lf 12282388627) (lf 12282388627)) (node (lf 48933972287513) (lf 7305793455477668479024) (lf 48933972287513) (lf 48933972287513)) (lf 3473695) (lf 864777994168942616))) (node (node (node (lf 46732801155093) (lf 774706005782396958) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074925) (lf 1130531063778312272) (lf 4094074925) (lf 4094074925)) (lf 1925351) (lf 3440987)) (node (node (lf 999903581552459926) (lf 8265006131814288850990) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5839069255) (lf 1107966880112705556) (lf 5839069255) (lf 5839069255)) (lf 1135037413930598572) (lf 810737553593761820)) (node (node (lf 90673421238059478307651620) (lf 138546921832520) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728595) (lf 135247849783328) (lf 1728595) (lf 1728595)) (lf 16510681272) (lf 105557948653632)) (node (node (lf 9002857885867424645268) (lf 1130512369127571492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827019) (lf 8781695110963702595632) (lf 1827019) (lf 1827019)) (lf 3391789) (lf 98964502642712)))) (node (node (node (node (lf 4765048839) (lf 6420178592157042720796) (lf 4765048839) (lf 4765048839)) (node (lf 1515577) (lf 936845489918836784) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 8707755023276515573828) (lf 15101305037) (lf 15101305037)) (lf 3211577)) (node (node (lf 100066162565266) (lf 963857187447832606) (lf 100066162565266) (lf 100066162565266)) (node (lf 8523358271) (lf 1107962482066194444) (lf 8523358271) (lf 8523358271)) (lf 15906709733) (lf 3309943)) (node (node (lf 1466531) (lf 918833288486420532) (lf 1466531) (lf 1466531)) (node (lf 1053954476615417994) (lf 1071939182068498454) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7449944145) (lf 819741998096760862)) (node (node (lf 91277957943850287122169870) (lf 85221547114508) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098999269653364932) (lf 882795692824231972) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1040481) (lf 123158389325896))) (node (node (node (lf 13758603405) (lf 8264952078723155656732) (lf 13758603405) (lf 13758603405)) (node (lf 1581241) (lf 1130531062167699512) (lf 1581241) (lf 1581241)) (node (lf 6376054815) (lf 8781695123058330501190) (lf 6376054815) (lf 6376054815)) (lf 3293511)) (node (node (lf 84628054252200188107210772) (lf 8264961094718503436332) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4362543137) (lf 891790796242812942) (lf 4362543137) (lf 4362543137)) (lf 16040927463) (lf 89620666875928)) (node (node (lf 1035927981531652258) (lf 1008906380545622070) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 130306960629957) (lf 1071947978161569824) (lf 130306960629957) (lf 130306960629957)) (lf 2007157) (lf 878297596391964716)) (node (node (lf 12953460911) (lf 1071941932995690510) (lf 12953460911) (lf 12953460911)) (node (lf 135804116066455) (lf 828753596807315494) (lf 135804116066455) (lf 135804116066455)) (lf 3277079) (lf 117656200593475))) (node (node (node (lf 1712305) (lf 9298077833243826683932) (lf 1712305) (lf 1712305)) (node (lf 1564827) (lf 108862053744710) (lf 1564827) (lf 1564827)) (lf 123709958095056) (lf 3473749)) (node (node (lf 846763051944411276) (lf 9298113870836938735660) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1728707) (lf 1044913185855569934) (lf 1728707) (lf 1728707)) (lf 1941613) (lf 117658683621400)) (node (node (lf 3020251147) (lf 8265105220901695832128) (lf 3020251147) (lf 3020251147)) (node (lf 1712209) (lf 1044942872669356064) (lf 1712209) (lf 1712209)) (lf 16577880247) (lf 864790088998453300)) (node (node (lf 64324987412517) (lf 114359611818016) (lf 64324987412517) (lf 64324987412517)) (node (lf 778333) (lf 8781532981377116962864) (lf 778333) (lf 778333)) (lf 3178789) (lf 864785690750451736))) (node (node (node (lf 117110136348821) (lf 783713205037154334) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107757) (lf 138004279394392) (lf 8389107757) (lf 8389107757)) (lf 1990891) (lf 3318163)) (node (node (lf 35736342749213) (lf 1008901980485648430) (lf 35736342749213) (lf 35736342749213)) (node (lf 126458200121538) (lf 8560117993903508357140) (lf 126458200121538) (lf 126458200121538)) (lf 1957999) (lf 89620667236380)) (node (node (lf 90673421238059478307602444) (lf 1135019264740130892) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916691) (lf 1108016358136594464) (lf 14295916691) (lf 14295916691)) (lf 2072827) (lf 954868679756505152)) (node (node (lf 65424767508503) (lf 1062939682415673380) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728667) (lf 9076861030542101807152) (lf 1728667) (lf 1728667)) (lf 3522861) (lf 954868679756480536))))))
set_option maxRecDepth 524288 in
private def p18334 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc741a3421997462ea410c8af913f20f745d9856b17620e341788b8b00b62ccc2308aa308a6034c409869f0fa50f7605b830b198908665d18ba9016e12c457c830b172a17cc5c08219173a339c5d984cd02b22ccc32d86a50ce21a34267848b19da0e1422983dc8cb7045c05b84b105a617a431e8139026e0be40fc81930752196c02b8ac48cb70d543538bae8433004c6588c7d043118ae65f84ce8be705141788b8a8b7f1a0c1d3c6a90cb5086616884910431061e05b818706820e9c27c445998de0b0a1cdc2d30735109605b84cf15da123c5d68bb104360e9e26c83a685cf0b4417343bd822e04e20ffc117096607fa014c4dd00510e9e28e8bae87370eb417c4335822e16fa18dc48f19b10bc629680b683cb17cc235862b0d15018e00d8062816f02dc6478baa816f2eac0ab8ba3175605545d584d117160e9c5d48303173a0b645d584a105e22e540a48b81003e12f40f28bb3075607f463185f30bd218ac35286a10c3a156c2998bb1073a2be415e80b7045507965ca8bab074e2ea41818b9d09420b6417782f1171605245c08cdd164610942b481e507360c0c5ce806517160af44fd89f908b207e405183bd080a0c6c19a850b175a146c5d74459803e337c2f486a50c3a33a411541e597162e5415e8bb117522be41d181f503ca0fd422c8b33059a114c4894cdd803e07ec0588cf50bd21a9430e8cdc8c471acc311824e99ef127c6724cf583f6337a1d3cbab02ae33d21d2c3a507da0e9a67acb95175205546748b8b172a0af416687fa99cf007c67343db87b60be2679c565078d33c657c80b5166533be0578b32840f0ea41d58207014533b616c82f099d72ea4674c0b9166506860d082f88d3f10a40704469972a2e2c59982bb0ff60b1411c82870fa213f40698af888cf09540d141ff83f604e20c0c2d9030102a6234846708ca0ec405481ff0c7e1a7c2ad4ce796aa06846314cc596aa0eac1edc63d0d4a19c41ed4c63822e331258cc47b08fa00220d0cb190c7d06061a082ee805306840c0802902d11a7e33f869e87b7318c1ed4cc589763312672c4d909f1337666e822a99c7171c2e94ce182ce09ba66fc117097a04e266ec2bb1665336e0c9805098c7114c5994b5585a612e41d582f8963319fc2f84aed891a133a353c4c30ace11fc28a4207840e2eca2dfc197026d1266168849907120b9a1e4c2db05e10f1e1e383f5079114de1bd83c4843714dc254848884330e2c17341f785b2318a054c4b907620be204ac21904b6086a008c1150021018e08b8063015207ec09c80950bde1a542df41f583ee094c0fa4699883a1a1e223845a8ab311ac2ac86870d4e1a62055c0ab15e62d540548b1c815702ac57680b115cd02ae05b80ab163113f6032808089f713f423784fa8bf71a5c2fd45ff8c6217fa66cc4b1099d143626c850c99af0acc1094487890e002266ac0650141334e284835b19a319143548650999f0ac41644127822a00340ba8126999b01940424ccb8b3e201a036c0cb00da1012664c23f05991af612a825d08c70714165446188c60fac23046298d7a093c31886288c33080c35b86a30c31039606480e4998f08fc162437d86fa14f20b1c11d02c60022662c1fd0271330e15782c499830b4c00f82f88d37046c26384888c171a6c3054cbf8a261a3265ec6ab0cbb1a8c32e453b8912160429d840485cb0b441724cbb8d4a18f265cc3f308060d0a65bc115024d32d6423882302061f42659c2d109220c3c172401183c2124c00881289963124418884ce995f154c2c74cad80ca020a1f1c0c7054602340774333818e0a9c02480f081ef032c07b432d865a0f8c19943b7876e32ae2d885d4931326244b3859912c926262d085a7131116462158590859f15fc2c785910a6e128c24442cd859e094416645c18d4617021dfc2db077e0bfe26482fe9953124c0934ca783b209ba652c54f0ae9328e0e8821499431a943464c9f80ca028a310c6950c41327616c8c9b8232002219fc4a5067e0bca64ccc99099d27060b0818a937f27044df8404993317843474c97895a0bba31cc67f0c71178635385e0991f130417e45e780ce09ba2d7c5af0bcd00ae067802a85f70b6c17d42fd85b60bf2265c4cb0349322e16d8c8e8ba3322c2e84c9586b2175e2d985d69927129c27c4c9189b2142a647c4cb05f93236032809e99171acc340407d80fa0022644c2db05fd320e0648c82990f0a1c16545bb8d3616ea642c289059532060648c808c9f1acc327466d851e19a62bf85908c6b1a9c31a46658d66199232ac5c70d0516ce2d986548bef1aa42fb45b18b6219a230dc66d0d0a186a63dc0c918f5320e2168c81850e0392020c42d008131fe30886a30b9131ee2178c7a98fb18d4353868e98f70a540724c798986142a63bc47908fe142a63ac46d08de142a0d6c21d04c606b2639c11d023e09ba638c161031d31be31785c78d52171a636c12b0516062a036c06d01ed183e354860e98d70de41db4c6983a2319e0b0828b04dd319607280e1051a0212631c4a905e1181e2ef85138d4a17a2288c51108ee144a2dbc5b70c0d1ae60cf86b90c071a5c30146018d661802630c065001103e606580f898bf0dec1d14c5d8c5a1ac635985d08bb31a142ec45cd8d661ac211cc23905060b12020c0c900820a4407245b58b6a1732071c0c901c5) (ReplayFast.packedGroup 6 0x2aec0b781dd18860c1c5be845105b2044c3a188cf165a044405a8b1506361a6417882ec83bb016c1088bff1896149462d401980b62ffc00c8c430273323c351401995ca04e4625805d1576008402d8bff02de00340188c550032077462c8679064200d42dc85910a26179465b84650cf61a820eec4930be60c2c2f0868f19b104e6572834f18860d441cd41138116315462183c7075a0c1c4664111989604e43f040eb87ea116a018c031165a31540888c4b0d2e03aa088c031165a30cc0908c5500b62ffc02e8abb031a2df40b780af0d2a1f82075cc3318aa0c340188b2d00b604440298ae516fa03ac228867282230d7c619812117fe2aec0c6834502de0c943f140319866315402d8bff00622aec02e8b7d18960c3422886a518360aec05c86a90bba187c089811101a203a411481dd162908a600a849d0716078431d85af0251077627e8c8d03ba07e411446a9802a127431a85e107160b9c0948b15070a077466646a59896016c5ff852f02ae3162089c2bb0172044a018c05b17fe005424e8c5502de32dc2f185e50b7618e434a838b05ce0b9458a8385064a32b462580d100b200c40108ae487170e2c17346a398b214841cd46a182922f3234fc2bb16f91a762978c4a8d2f02bc5be4011896600442498c988737084462d413986260c1c34b8c5880b7315402b8ae516fa017c02d8c4b157605540a281530296072c62c8bcd18362eec1898017096602e4249800d07361fec09c868f0442178409446958d2a316462a83030d2f323c6214695862231521cdc14b1776124c267434b802a0b9c0948385030d0d161a283ef06950c6e032831b19a9007600e839a86fb150c2444185830a009626e802483b307641be469382ce12220b4c47709e9009601281688d230ac4165468b897e1432344c3f507411a1612a80e4840b081405141ff803607fa33fc4690b89123e24784ce8c97003c325467d8cfa227c04689308cfb024404788888ce7202c33987d88cf7065409b46798942083233bc28701c519d60e9806e8ce7112407a41f7873a07da338c9f513ee10120d6c2b30359198600085f08c2f185c054465b802e065425981368c970c946594649894a0832322c037001118fe15a863d889203e2318c4bf192118ae1a7834d1591189e20f845e8c4b0fd41d146178c2e2e941808b9e8c2f0c341838b9a8c23200c3ed80ff0fa504fe16c813e84370b6410d45f3822a32a22f4c57f195d036606280d881e3031c07845898af21622092c115024904a608a812881b7031406d40dd818a037206ac0c501a9035e06280d685d30b4417440ef818e03ba076c0c701d904ce08b813285f30b4c17c4137822e04da09ac1170269165e2bd85968bb718c42ed45cf8c62173a2e1c6310b85114e34284528b7b1a1433045ad8d0a192a000c67f0001164e33f863e8b2319fc2de458f8d2e19222c6c6a30c211096354842487bb1aa41ee458b8d521912234c6b308d115ae35986168a7b1a5434e44d78d26135a235c68908d50fa633e83e8892f19dc1f4448d8cf20fa2234c67307d1114e33d83e8884b19d41f4424f8c4e093a1eec625049d00062d6800087b7032434f438d803e337a17fc2db05fd0df62c0837c824f125c09343478afe1642199c443066501be066806e867f160429e4169823a05a218fc2dd063d037e06480de81c3032407040e78192039a097c119025d0bb616c82ec867715fc2c742f38afe1632177c57f0b15076e08f81da81eb032c07a40fb819603ea079c0cb01e50bae2bf8592841b0b64177420785b20baa014c11d0051064616c8c96827f0cec17740b784c6097410a40a985e62e8c054801f1702046c00c8ac50322014c05b8207041a0194646804b009e002423d813e841b2a8c59982f3174602a400f8b81028e2e540a2819113f22be405980d308d21f4412880de840f0bcc5d180a9003e2e040a380b7028a2e5400c8ac51666014c5518191041a11a405c8ba8816f0bcc5d18207016d0c6e0258008827312cc08b862b027106462f9831a831b063412a8190863b132417e431b96462e0400d80a905e70bcc1088bae85e7147405b4211898a0bf20d0c4d909e902a60548ba919e20c6c59180b713f201940d0848b091e12342488bb1175a2e741ce82d901060bcc19f834118c9068618d8b2300ca02dc5d18ba90616068425882111942336218dcba919de02a20c0c4a5030108661598c68840f0c2c5d441a19702051c0548ceb1729061e0ee8084815302dc5d18ba9061612c416980a916460eb41ed40a9815202dc5d18ba90616086425882d300ca081c1ed40a9815202dc5d18ba9061612c41698b95030e2c8c1d681a103fd061e5d18ba9016e0c2c0548219096227e4032831d17160844352868d1962336418d8aed173a122c5d88bad05b2061c1ce833f18ca32b2108c11705a617a431e821102710c7605b80a9026213340d7815884230be40fc83a9014502a65c0814717462ea410c8b9504222c8c1a380b709620b4c18583ad05f218fc33f869102360c742908cb119b2001c5d78b9d0152131c2128bb284232ea45d18065042218fc33f8691063a0d1e0a28b8a863b02dc18584b11962336418d8aed0a422e742458bb1175a2ebc16c839d09b202142a2869a842302dc18584b105a60be45aa83a91766084405142f180ca32b4004803f085a)) (q (ReplayFast.packedGroup 6 0x122204ec2b50896027407b4243886610dc4b1417f86b216cc335417982fe090c0bc4af9886e10e444c46ab8852152c63741ed83da1aac08189fb8b422032405c4130a82162465e8c8c8d571a8c0f68c8310162c5421186ab129a31bc63246af88461172355c6a3162a1abc14681ed1906202c211807f128a1fec31d803f1286104407180710a7e2be4461854d129609fc62186ab0cba32345d546af8a7e1a8c0f687fb15f2230c58a8c831016108c063890f192e110c4fd89450d5e2eae3f1894693f7152c5d546af86e6250c18b835f04ee01dc1bc83cf08220e4c357865f1296163c4fd4c978d4607b46418461101532361bc83cf0725320e08281070ff5202e4a48103101530ce2178c3298ab10bc62a4c7d885e31be14a833a835712ac09741a7835609740d346af8af20dcc4a18c43062e1aba634c37908d131962cc894a812b04ec04a4c5b8b4e25da4fdc423052a31ec01689fa98b300fc63d4c55852a038a625c5a112692f3614a8c7b067a0d1a0cfc509033d2cce2d385a112ed038601f80e09647108433446b98a121ae42cb4ac583660574272802f02f52aee1b9846092670abc0e182c491ff23fc2cf8902913f2ccc4bb85a512e92276499859f1269226e02485b7833e16dc1ad487b82ba16ba302c605033d21be11d82c890bb166442e46058bb218123ecc287159116f620e87e288d70a1c03880de83db22940f68599114507b657c886f03da09f44118277110610bc235888d051224c21f3c03f190507b645281ed0b3e22820f6c1ed08d62234144834708560cec26f8af910de22941f3887b158a05742848ac90fc61534444889f110610f42ab86290b7a031435a88230bee320c016824a87cf161455d41ed88d622341448585113607b435a83e7114210844528ac90fc6222444f843d0aae2aec2dec87b158a14242cb43e7914a15ec591889d081611ac44682891592222415287d908d622341448ac911122be4437810b07aa208c21780e3119a0cec038887b0a7e15340ae8883039e088c0f4860d0c2a188c2de83e707250ab621382ac9647109c235888d055b0a24467424b82ba06cc0bd41ed95f221bc272846b111a0a240f6833b084210bc4508bcd104507b63ec81ed084210bc450810b104507b657c886f049611ac4468289055a07b4450424b805a00bc63d882283db14fc30785f708d6223457c886f1646087c3ec810b1046038c03881ed0496220a156c5c705120ab4411802f083203743ec807300ea220c2f4889c96470b3416481af055e2c8c0bd42ad89ca31ec0168c4a8497092c0f481af039e0b2c15688889897162c2a5889d082211841af8bba9887139c20b858898670a54334424b8bee183c1254c1b895615d25ffc07107212eee18b832e9647057443d424b82f6092c0f4446b8b422292000c00108d52be657c88a50b422be45918823177622845e6c10b0fb12eee57c88a51646208c44682851776228c21088130cd221ec562850509e6226c20c8421067614fc2bd80c50a9a2b243f1854b1106222444f889d04f210f41bc855700f2165c35a85c7074e109406e8323072d2eee57c859911492c8e57c888d16460a1434e4b23884610bc45085a511452be65918b7d15f21fea313c3730c4d2ebe2cb83ab06ad2e5609581ee807300e40044af981fe2e545be8baf15f12ece2528cec8d5f114c3574b959746041c07f8b9518f6169c4b94bb18c36080a5d7cba30b4221725d6c29308420cea5d5c94b0b3225325d4c4e106512e8e1488ba280df0dfc03746638b9e198a5d1c4230d392be657c8847020e2162599c59f16652e7609581f090270a140dd8812973700f463d4b95807a21625c5c4210fc52e0618b835a8d3311c434c4b23820604145918b7d83923322599c59912e52c8e58a8b2308462522596c5d706b508d6156823505892c8e591869d16292c8e1428291162b32d458a810901fe1f6258ac7fb01fa223257cc10101fe2522314c57b0aae073c3144ac9855a2b22572c2ad05122b2611a82c8958b0aa4155887a95771acc44688a315470a2446646b3856e1aca4fdc66909be0cba4fcc07301b101fe03f80e293ef08ec16649318a9a0cea467c54b067518a63148596919b070c409c2af05951fae2c681e88fc7111c22e4345868a0ca234fc69f06551f8613b8411005e01e406e46b3809e18f2354c41d08b91a96197869f01b91a8e0e58cc88d43013c0d445b78b6e195a34fc58f0b951a7601e80e48d3311fc27a4697846a0b3234ac13b034519ce2118c808c77108c072461f893a0772301c4bd026d093e0cf8603049d177625984ce8b7312cc65845af8c4617d40bd4539895a33b21a5c49d0695149622580f883b714e40ed44a18cce0eca249c49303b911462568206877b128409f439b86f20e2e19783458b1e123219ac3a919110c6e25b833485e3078c24d812883bb00340b78cb68027004c0f081288273006c0fd83bc8227197424b411187d60f1202dc46d05f9006602d8bff027200645dd805b17fe310c088816b022631642588141029e2f3460d81dd003e016c5ff867b032a17b4305869f0371077657280590d39044e00c81511775044662180191776315402d8bff16fa053c0a88c1b18b202e415d830b0fc21fec2ba81b309561fac0978031855e08e200ccc5500320164625803100a6016c090818d17fe) (ReplayFast.packedGroup 6 0xd0c0048481080605444c84403819e03341a180090902030c27c80cf019a0d0c00482db0c12030c132865b010e09a412b818b0282100c3158a4508fa295c02c8744880709a412f840305b6298c544805906aa26e2315c2db04d2097c31581a500b206643a983050e8118ae304847d84d2097c201c059034614321a1c0c304d2095c08c848313210be617c89d884cb100c13283f302361bf41a1825704d205040c580c3019a033c0048473090213e21adc6f3132d0c9603b880a84cb11f4382826504ae09a4192818b010e0d6c10889db07fe18aa1adc47d010e0c9412b82690316099420183f306860d6c10883ff88060fec1f983ff133205bc338462b8d921bf223ec26504d20c9437880870186097c0d186c708fa066434586db001a05bc38a84930bc617942dd86390c56192c39f462b894a083419083490c5626da38ac9b9032a282a36dc9ef032a26b223ec0870d8e097c13481a304ca095c192818b0db611f439e816f05fa27d236dc6db0dfb033406782d900111b6e3788265080603341f980cf06861b6c00446c784ca2664315c60905f9099637886fd0d8e09a437e826504ae0c940c586f1010e097c13481a3019a033c30480090906143c0cc873d02de18aa37ec26504ae09a4192818b0de2021c37e87050e2a033406780090e2e032c0f6874302de273a38bc309060e29f238ac0c309b2095c134832503160fcc24f8cf7197213dc4678bb28e0b09a412f87468dfb22d4183899e84cb095c13483250316030c20183f305b211cc24082648de705bc4f946c7869e2632192c6f1019e033464e840307e60d0c08c80090db6021c0658325132e0c043ae4325819e033408c8009193a0c940a789d904ae032412f80cb058a28e415d87230dfa03f43634325864a0c043cc46db85b603240658999148a0c94382872913b603f436d46f1819a033c3798a5b05b6326c37889de8de7033406789df0de2327452480cb13151bc64ce808704d2033412b80c9019e032c0c580a902de1b2e36480090e2e1bcc07e86ca8d93032406587150de203f43644991831613e24c5c15114ea0c140f648b581961d760f6898e8eab150c19d4747834a1d1a3a4c8b5036e23d2265c60706350146134825f019e032c02884cb05f91d161aa89b48e831484535452f89b21a6a043c087144e288c06187410a5d1b1e06480cb0d821b1c07f86d08e830c441898a17143e196e252865a890f11dc27c4485819a033c24284868cb70ce41064087819e0334043800905b2285c16d8a1b14460c0c2974265868613e2043c0c30236280408c89f104ae09a40c58483093e0334064825f07e6099427b833b0ada15a42a5854d1426085451a808703fa270c0f0875c8c1303340678b188a5f032c0f689d28693008401a42f993b60c144f3419b8bc21822061c0cd019e030c0cd8119193a1d1400482f9069205cc4ca434987e6100c1a482690192097c4d38a910a5e069450781970eaa00bc37a452f8286148454242f984ae09a40c7819b019e033408c800908e604bc064825f01961c5c37982f913d608e407f874085f3095c134818f07e6100c06780cd033632741a4811900121d1409080c304be32840d282f88337030c12b8269031e033412f80cf0336196c3a4852f132206a40d2811b0012264c4c589958a3626a24c5c3271315264e16c89a714aa0c9465849918e9203340678c9905f22a440cb8a0f023632a400442f99932033c0658051019a033c0cc811b00120b6417c498b85b2146c52b47498e92325c4d3465b8336030c12b8269031e100c066825f07e6033c1a482d90012046c0d28747033232643a4865b134d1d260b7817313fd06663a48199032a28423a4c40307f60fcc1ff89af032e26fa3a3c0cf019601420cdc0c304ae09a40c78403019a097c1f980cf019628ac4ca8a2f13e21d1c0ba834905b2002408d81a5140232640cd80511361030e12b8269031e100c06683f3019e032c0618a2b132a1d144f881750e8e0d2416c8009023611f438a8a0105fa049c50d85df097a007c28981370326014402489b08e8f27c40ba80cd019e14bc1938a1705b2002423a820c8e8b26545158403019a0fcc0678119193a00241a48a1705b60c9c50d8799060a0544513473f940a06544da465b932626344c8819502e23262297c0cd019e1d1c3a4800886b7033406480cf0196016429780090e921c5c379874506c20d6c365452f8192032c38a86f10e8e1d0c1b086c906b703f44ef42f981961d2438b8049136a0c9c4c640c38a56033406780c300120b9e23e84830a15030e12b8269031e32bc50789a709fe033c06582d905b62954533800f097a007c06189ff02de127465b82e70bbd030e061815115090b9e289867b026e336c4de40c3941e0b6c533801f097a0b6452a800f131609a406180c904be0c14248852f0c72164c17382e50c960be4208832306f210ec212865106b6010c0ca81a30dea00bc39f452f8be2196c29789bd1963016453c4caf819a033c08d80090a56269c657814113fd32be0b78ca9995205245424ca985b6299c16c8a55060a1d12650c2d9194205cc3a4832713e6050c2948a50994326440a185291345326606680cf0e7e1cf40044c9782e226422f4c427051e17a206dc02f01b5047608e811b0345320e20789f898df02640044b1588162eea2a3c5470aa2))) (q (q (ReplayFast.packedGroup 6 0x32342dfc5bf08ad19ee158867a93571214671825e935309e406c49a38206268a179c29305e5124e1438cce864b10741db4285850a0c92134c2790925095e134805109be095c0c743f384fa0fca4d3c437087210cc45649a3853a097a1a0c3410949267e12d825103e1255e1418cc28c07032c301494f881610244a748f390ce0f543ea482190421ffc1e8895690430f541e588008d270f544ae4351854e23ca08fc28d023e07cc0f881190d2504061a8810106a21f5c085882086a3043c1a84101820a0402252c4a5040d17462e880ee82ff00fc0bf499d955205d45c6429188520a42405c427101505e601784e502f2100a14fc29f053a22ba06dc02f09ca036a3a9c1cf04f203f403986cb0ea6079a4ccc81b115e03f443449978a7e0cea05bc237027602dc0ed42f389e215241794865818a031c4144751884e0e7a314c15d0c5119ee225867a8e7b0a9439e469180e6219229bc44b0a6d02ee05d80ee846b0a2411a453b839e1d42264c27103d1079608b81e502690f764ac807703d10c36264853a846701dc64641df850e1a420e2c237061906fe11181e880cf021462a4025986631f414a857f01920ac46678c7b18aa0b2c1198067037e071401241778bee0f740ef81768eab0a4c3aa4609844218224cac29304dd264e28e8b488ea309e43a887589323338c24242038446080a4c7c2851591185613c80c50c1a185431185b507ca12124c6cc7f09091866152873d0aae024430c473d887a1cf2432c07710c90476149811c919f109c467475180f21d424c5c5df0a260ffa330c2d30cc10a6614c829f127d0bbe11b8214835710ac17741598356056245ac28906750bbe277854905dd0df62158347067613a4277837c9017152c17747cd8b4224923cfc5a112111a562d0897c81b7092c34a80da8cc3007c33083fe8e2b1c542e447998b4221a2314c2a10a0a10f431442098412068a3b1c1d704dd1d7629f85728eb309e420a807901b115f6151857c8ea716342ea475198fe07a23a4c5a1127d1d1e2d0881a8e8b0a3c4374743888a0aac0774741851e154c21382ea825b0aac096473f97aa2e140ba8aa68e7b155c2cb47298b063382391c09700111c6621586c88e2f175438ac5c1017d180e0e886028e0b153463e460582ba18120adc1f104de04840ad81768b13105c27085888d73110435c40bb8baa170405d4025804a09ba37ec5ad065d1bd634a817a8de7112c07d419f8552067a378c5c90b8202f2302c5070c0905e62e585fb02f10be61bc843f05f10e0620a83808db701d44ac4545882a09d41c0c07501b107561c0855d0a8a075236bc3cf18d51b2e22283e28d930a3c49846c784ea09cc418464b85c60cb208fc11f0c9505962c1816504dd1a7606681d318cd1a562fd85ca8d2701ec004467b98de03da338c26304aa09a431c433f84c609540f841d583aa0cfa325c1d30011181619982a70c0918e6639869304dd18ae14e82991115182662e82c286cf10a41b34603856a09ba03fc28d00fd15f6049843f01dd157e24484f3027a0852279c55f0ac61222276c32f0b5a17f2231c28d01c50c96158846284f709ec19244d786c62c52249c10b1905121613c89f888fb0a2c5ce420580d6081200bc0170cf5116e2be84d6880709f406d4181851e06021ffc01f0c0509fe13f8c4285230a4434e407f885201fa0f5c2b10c79019e0f5806687f70a2459140db8832036a1f9c41908b2036a1dbc44908b90d9e07180e5004601f21a5c41300ea0a0406c430d8276335a17cc3b701dd097e21f808f01dd076e159869483330c5c20883e883031534179417f885a039208ec4f3068d046e21d837902fe0ed2033c06703b5030e31a85e10695014617c80c302360144304805d03020bf408e8a5f14b60c34522411d823a29341838a48823b0c0c1808a70823703341fd83f3019e032c028805d08b607b44d589df0236002416d81990f3d046e06581ed13a626ac12f811b023a1d440ca89d086b7005424e8cb686a3043408387cc820304043e74013893a004a172c49105c90d0e19c819085f3014c02b805084cb130c28740c384ca29e402e805f0185099617c826513790be617c8053134d0be613289bd005a015c061426586a20d3c548821114cd0666065834f06ce07b44ed412d888a03c2043c32308d1014606182650cb6021c13482570192097c065834300a2062c096812b09da04640a08151029e1824242848905b60b141ad819905f10d6e06581ed0ec61de44ea82270dad01461a180c304ca021c06680cf00a20464253814102a204bc00482db0c12196c1ad826904be01644d581a304720be44e881950e910d6e13480c904be032c0ccc05906e6068c28681990eb21bd4080871880a30d0c04380cb00a2100c0f6835b08fa05bc30482fd07fe0c0c4fe447d819a032406780cb0d950d6e04383210186099432d89f306b60164006826904be26d41a485910bca124c5288149034628140ca8c988807030c132865b13b2021c132834300a20c8400789cf02de187c2f185bb069201644d54051931e099406581ed00a201644c680c30c12143417e89a906aa2662028c0c304ca196c134825f08fa06a40d28051080511f606182650cb609a412f80590422068c201c149132e268c182899886870334067834308e611d40044343818609a40668257019e) (ReplayFast.packedGroup 6 0x77412e84df00be0144240847309ea13e402c857f02d6066c16e82d905be1af418683750c7a1084202844705ee1b8c3c281030e650c365b98b5d158205243038b3c83bb066c240847b05b20c14290850f1851066e16d819b178a05145f081490a5a30da0cdc2db05b230740cd8c35061e30dc0aa853117c1066e16d82d9183a0c345d2849d063230dc0aa815717c2302c02c805d16ce2b6c55982bb032a05bc0ee819b03710c6616d852d00be2f82186c2db02a230dc0a5852d17c10c2612c805f17d60b161828bd884db2fa41808bd884cf0b6c16c861684cb2ed40b88c4c84c305bc55b425984b2308c1828c4484b30c241808c248457152c16c82df0ea1086e3c085bd0f09084e15b80f883ff05bc30341fd83a20a2c5ca41fb838e04ac0c641f98b1e0ca20ccc5cf033107962368486832f052c2968bd8827f04fc58d83af16dd04fe1d683ab164104e61a78ac28267108445a4117822e198208cc3190dfa116a031c5031205006e0a0814b029e006c099811900c60c741338261042616041fc83fd0786159c261813913b6287209cc30b027d018e08c81330036053c0a5814102a207944ef8139032e298429c8a3b140e272c53783af00c627141ce857483cb04641fc83fd078a0bea09ac1010c2204be097810301fa213a097c895021220a208cc12f003604d41df82db0266053c0a581510b06160408c85750956122426281e5062204fa0f2c9e7143104be09a813302960cd4262812f027f28942908a82825f09ac0a58135066a131400d84ad0792053c1df813302a2096418981e50cb604fc0c7812e83cb28842908a7a825f32940974135829605040a7801b026604d409c833507f20ff40d2c561078104d609a826704c208541358259027212b40cb8a3b143a281c5378a6103fa0c4c52e865b027e0b144ee8a69031e266c15d81731179065e1858309144a14a44ec413582720cd409a8a1d0616289209cc139060a0c2c527413994c20c44523413584d609641f883fd08da130c09a8a6106220c4c2b18a4714ba327c29c865b027e0e8c0c7854f025d04d61358261034a0964182830b0612282451e8a731506293c0cb865b027e276416289e5031e268415d8173116504ce00d814f029605040a88a3f141a04cc532813503fa2a3c09c84c3093104d609a8a3e82730cd4529830314fd04d65068a65071a17bc3108a2913d20aec11580b914fd04ce0a5815114520504506814f026604d40cb8211151504d65068a3f139a07ec1338261042609ac10881a5145228fc12c8261027104ce09a8151028228340a78a3f077e2a3c0fe826704c208540a58a2904d6096409981a502730b144f482bb11d904d60a5815114520504506819702662a2a00dc15103fe006c09a8a64803707fc0a881e50a26053c51f8141141a052c514801b139a32ec00f83ff071a270c18d819303f209941d486a7151504d60a881410296053c0ff8a2905b607942898a3f141a006c4e68583080209b41fc83f1023204cc54584b7032e04d409c81fd061a2a3a09cca8b1452129c28d8a8682670efc10d401b8b06006c09c81fb063612bc09984d5151509960fc81e50a260c6c65d814f04ca290c520821b14762d5451e426583ca144c18d8cbb029e052c12c826118c62a4c10d82c513da29bc15d89c30752327c4e380b30ff5086e0a782db02a2160c2c08119098a306c24441ff8282053c0a581e50a5a144c13082671406285425981ff042a28dc0fe838d026a287410889350a1228c20ffc513142a07fc4e48cbb04360efc50e421b87fe0e344e1819303f20ea43538a3106aa0d344d98059144107960a7814b0282054408c868d03ca28a45018a1504ca28dc51284b3091e28cc2c185b914322bb410d8a2d0986196c518851f1441099625984cf15da12445168a19066a196c5128a2119ce147c50e84c514610796319814f028205442968a3f141a0794532826519ce29fa132c1510282053c2968a0d0c66079453284bd003e2a3c13281370be2164c4e183a90932130c1cf449995160d541a689bb00b229da1cfc61d0b02159c0fc8a7f147e0af411580b913d109960a88a8f028228342c18193032e099454543358b06160408c82d9095a12220f2c151028228340a7814b0b0609ac200826d07f209841f883fd02320b6c4f78a5303ca2a3c18684ab14fe0e7c54683890932003c4d28053034626ec0ca88fc83cb05440a0814b029e27bc52982d105b6283451f85830b02098413381190aaa12ec0fe821513d6122424584a709562a1c546853303ca2a2c19a84d58326145219aca0d03fa12ec09a85ef0a7a0cd42ad41e5832e13540f249eb941a07f41358261098a27aa4f7c2db141a28fc2c1826b0802160413683f904c20fc41338119095a0c342448a8f042a13140fe89eb834a2a2c0cb88ee93cf148452c49df896212cc50349db8a4229b24ecca810cb629ca303c4bd002e181c1ad49d582e22a924e9c491060a336206fc28701bd0826131820893a301d438a83808c0b01243024931851e108449849cf88920ac407b43bb811a0f8c111871685ff0eec17f45ed802e0d242dd85ec938712f466049bf8a562fa24dec05d155126e602e8ab685e30054178499f883e1f8a163c283133e0b1a4dbc283133e0b224d7c41d135d26d606b89b18caa115a4d7c39f07ea11724d6c4090866)) (q (ReplayFast.packedGroup 6 0xe94075449987ae1bfa1d5c42107560edc37643a5874a12621d5c0050102121c21087e308ba0eac22486c30e561cbc39c8073079e0b9e173850316250e96405854b06720e9224cc48308ea233c405829309f1123e2d087b689130c5c1c54487800a1b3423d871b17161d9c050808f07561d9403383cf0dee03f458e43ab884200142a586ab01020eaa240c54b18bd11ee21083b688f303242bf829518e511de2398b3702de2d2a239c17502e62cc2232c5690429080e0e7820288b7088429d42c986ca2e02102c13b194500a615889cf03d6032c2bf828907f6321416480290409096621c840f07b20962216c57908261092200c2b7009e03ca184c287084618ec18480e287ff0d2407c40038006047a184c9cf000e07aa0c4cc8d0312097a16ec16105ba06f40d18c710612062a1fec4fd07450fe6171832887e3040c14e826f8e2e03ba0f9c41500f207ca0c4c65d0ba9060e0c1818904dd0f260b98034878b03e41dfc25101c90ec623b823103a211e4236833480471084224829501c618ec31e80f7000f008c00343af85261d54179866909d608621d6c4d9098a08621d5c6250d510e7e21c85d108ad0c7e1a0820709520baa013c4db004e0c7a003c00718c10e36003867a823f001c08f437d800e1c8a1b3c00706f90d6e0038638869b001c3384349800e0d9a19ac0070abd0c7600384f28637001c6374319800e151a03ec00700f900e6003803882c7001c0b1430f800e1a6a167c007059d086600384888013001c00440c380ca030a036c5070a06241a031c50700c501a6034806d04a2038a06bc07501ad033e00382b304321a740678008861b001c322430190420c02184c007094e14ba180c95912be0f3c40142f187622d9a000c115093a005400042df8cba191a16ec161037a06a216dc2b70d410b662258212857b09f41c042bb8556097a102c20504dd0a0e15a80f6826f0f5409b4213809e084a06dc27d01b509b6207825884cf08dc04a426585ee0d5a12cc10b04b1098e03b83ba84b3115c32a826884570a9c4d5421b80e602fa0f9c7590cc60e4a0f7cb9b09f1078e1b28bba810717a404141e18a961d420eecce30eb106e60e18cc8832b0a0c0ca40e7852a039a0cbc283032d038621680e08337153414781f2832f074411681f2832b0ac44374193847a04ac0fa40ed808603b20c3c36b0b7d04de0858075136904a61db81ec800f1a8c00387790b421e92028c13f1639004e1588524800f1a8c00980070da20f4c1ec83d704361e2a009c00705b6004c0a9815700a20c0c1888be305822da2028c2db05b201441858bd705822d6a028cbdb05822d7a00fc4490d5d004e00382db0026007c0aa805117a20b045a94051803e055416c8303179e0b045a8401f85b2007c181830b1809007e16d82d9181a0c446004013857a0afc009801f00a104965f1831117ad014616d805106222da2028c2db05b22d6a00fc2d906060c2c5af401385b2055400983031685004e16d8b44800f066c16c805104b2001c61181550a6209b2003c2d90336014412c8157024a0544133815504da0c040c98c4702922f1c00a849d090211cc003801f02d606cc27b83ff045617ac2f080130252061c586401f897a007c240847b06b6177c289831b026e135462441938336014416c8259060205544df412598060c04609405183360b64028819302a205240ab81b9024a300c5df8c17172e06540f741258372064c0a8805104ca06e429581b90336065c00f81250326014416c8c270ad2006463185eb0bc2187c4dc41978372064c0a48051032d04960dc81930292014409281978a562f2a092c1b90326014409285eb03b904960ab815105b2178413281e104c6126c0b88197024a078c60142658a562eda131cc2705e2305a0f7c05915a107760cd84bd0372005c02881dc83c330ac0cb8c5283bb01642958ae08373064c0ab814902a20554028819b17a62e345de8bed003e06e42ef851318c62fcc5a382cd057e15a45f8858703c61e440c087608373064c0aa8151171a01445f681271379065e0b8835a832b05c4303419385b201440cd8193060a309c2948308832701640cd8adf03260d54627419380a2313402c8adf05b230940cd848108f6143c0c9805d16e62ad40ca8309001e05cc1938bc9097a17b20cac147028a050460a8beb176a09941ad85e30c160aec0dc405180ba06540cb848108f601442858c4e80a3014402f8059032a0c840cd848108f60b640a8814903ba07bc0f0850b157107be240847b0a162fba0f0c48108f60b640f0850b17710786006816f069216442f28cb706b611942f68bc283bb2b5c5668ae3152a2b1c565868b0c3e064c4c54195832e066c16c805900be06540a8814906aa2b5c5668a95158e2b2c30f801f099506560ca819a832f066c16c84cd0a5a0c220cac35515bd01460cd82d900a206545ae8b35060a05445b9419585b2066c02f805103ba120423984f509f22e6c02c8293032e062c5638b9f02c20c145da86bd02920b043a781951705065e0cd800705b2053c0a8812b01020784182819683c3305455a8b1101a602cc36041dd971a05441844051890211cc27a84f91736017c149819b000e0b64090818b04c609740288309168e055c4678cc717a6020c15f8afb03de07843b04051890211cc27c805f09ea0a4c090818b02c2) (q (ReplayFast.packedGroup 6 0xeca1a7c34f01fa12b21a7c46106be0aac06880c50af60a0416b82d506e60d3c25084250ba60f841be84ab0dcd12ee07884bb0efd0a0e141876e89770a040788783087a1ddc16982d5064a1c84155850306d20d5c32b85db09661b3a25bc5990f1d12ce07e825e896315ec21e845e85bf104419582df072112be16b82d5082a19fc15e44ad8dd616643734281888e1abc14043af805a0caa1b3c44108d10a0607883af0f2a111c4cf83af06ce1ebc3898281090e1f2a140c0c50f460db416882d705aa15e427082810652190c2c785bd08d21ab43dc84430b121cec2a081950ed90ebe2238367075e03142cc845d08421c421d7c503088215ec16982d5063619441d7434f869e1c4420c87ac88bf0b5c169845e81e303c423044ab8f7a0f4c3d040f181e20dcc2d087ae89430b4c17d8b66893b12741eb83d30f61127636e83cd0dc1126e18d84a08923193c32c429d888a11a2089c113072103c62d085a70f961e8c1b280f1084631f4619853f09be1aac3dc829d0fc61efa14ec2d105ae0b5420883cd06520b7c1c740f1853a0c8407843c9887e0d0c65589a2853b16842d3873b08f61f2a078c5a70b421ebc2d0829d05a20b543e587130f46108407f841906da24c43b687e30f7e03c424880430eb60f243ba80050e9a00bc34f840287930b4416a857d002a174c29583c888b309d411384590909124602480f081c72ffc071448788421172240c41b082a1ed222fc31b0cce0ed2216c73b02aa1c4a202c42108bd0ffe1948cd106ad03c616982d5088632540784005837a00121f0c6d904be1ea21e4c58b06510e3621f80c705ae0b541e7842d07190ef616b82d30aae0ee21d8c0c705ae0b541f485db01dd0ebe19a8356875b17542d88342872b1d0c077829d0f290e36333834286fb0b4416b82d5082e11a43218ba886cf101c22e434f8836105c38143498ef6316437d434385ae0b4c04783b4867314fc099433586be118218ec39507c20e6218dc2d505ae109218cc42105d50c360a9868500550c2619c84a480d30324034840485cf137c61942e584760ab404442cf809e069a0c1c183059e1f4403c8808859f01cc03b8854830720ec3f98075123100160028182845300142404007800a001a10cc005075907de00283ae833f00141d84191800a0ffa0aac0050611033e00280ce82a70014186414b800a0e320a2c00506f9050e0028366828300141a44139800a0cd2093c0050639030e002831a80fb001418c4057800a01f201cc0050071007600282ce8023001410c400980120016002801119920b9a00cc10307c5005e0ae819e802300141d28010802b09c4243401180221f142cc87c0802316942cf87c8801b0adc23b400b80222dec0058b65001a0c445bb400d80222dec00a8b6f096200345a0800b16ca2ddc0a0814716762d6411489d315ee1a3c34680c31976007200ac191001b00445bd800d1676052c2968b4e801b00445bd800d0d1e005a006c00d16de002c5b2801500222dec31a85e105ca17cc190816b00ae00640f282fc80af00445bd800b16ca00542f085f30c6a1394172401780162d9424885dc801b00345a78139001a2d3c1a78057158500460a480111681002e0058b7b093a002c5bd801182aa05445a7800d1675002e00581f7099a15ba005cb77024e2cec0a18017169e002c5bd8af7028a054c5a0801116b106466458b408287002c5bd830b06262dbc5b8865b0422126c00c413980be2dc2093c01702962d3a00bc00b0a5a2dea005c00b191e2dba005c155169e005c5618af702722dc41de8a9f001619e40c88b41077a2a7c0108321067200641e485910bca050c0938b3a83230ef454f84bd001a2cec1a1819100320c840b985ec827304e400bc01702a22cea00bc017093b05245a04017801a015c5a7400d801a2dbc647821116f614845bf400d8a622dc425e805d00b22a7c561816f001a005c2f686070bd60c845b285e10cf217cc5bd449b8a2e2dfa00ec01d1641126620a807907250efe07a80f307d60efa240c0cd0072095a187c07101b90b7663a830e83070acc0b0857f0526060c01c80cd0ec5060e149857f0566058412b8ca705b9006e00d818281af105406b420984b6082223cc1b30c09109e2138480804711e4011433782121512135c25d04d5009e19b802682ef09dc0bb433585660cd2247c2770c511226111875287430aa435c434d80fe0bb2135c26b06990dfe1bf83a088ef15fc4ca4005800a1a8c23b4005891200143518786891316ac2d080050f89121e14e86090af9088611081cf0991120e11881f088ef16ac2cf8792800b24c400241f386f207ca102c22f040911d623b8a9b08e711cc54b817115310fc621c83e2875706c4161433d81160ed2073c42f01cd09365cc8bd502de2ab2002c6a3067a001412642e7849a169c17343a580be118219ec5a7000a0b9a101c55704050b9e2d087c8849b1e342cc879283df10fc04783f0800b1084002829518661184072833d1866120c23a81ee81d7031c22184888103191c12687ea800b121c0028081075603ac1d282e70d461df4075848e85cf1084173849907ae0f3c3f1879c89330b9c21087e30dbe0f3436942e780f2126417386e8893301e407e8af2874b001404080eb075603a424384210d7e1c1c03b84990fc61c2c050808f15d103ae210854b0746) (ReplayFast.packedGroup 6 0x30615a842901e603e404b83f702a60c340c3403f807e038c02ac59f0e2500fe07180c1007e01542d580ee8237167c3dc40ef8efe1e54355811a80ab022c04782490562077c07980f707d6015464040c181c610cc01f82d705a60ed433785c301de065c10182490926087c0948c5500e20302094c19704f6166c3da828300fe04a43b5427b8b4a1f2a124c72d055a169439b4203807e038c0cb82d305ae10cc1da86670b16080c168824918aa16ac63e877f073a2d72124c2490b52168c3e5424988661e3c2bc840d13c2117a101c10f089e1154101878f0b361e52101c2d105aa31ec1d78348832f1c240cb85ab0df5065e38982ad0b361c42077c2d305ae10cc1da866f0bb6031c1e4810501de092422f840b081a065c38486fb055a1c420cbc1970efe0f9c3d34197820a1d0c1ca82ad0f95038e01f80290e1e1ecc07187c68323169c3c4418780ae0f6a071c02901c61f0c01482ad02ab16843c44129887a0a942ab8091077a088c0e78bb081c700a40c38429190219dc01b8056814f0a1c1588190807f00a401f80e302521c3c39a80a70052065c3d581550f860d343b4827b09ce16743a582850f11065e01481550f860f9c0c3c59d0f11055614a842f070a31ec1a08347063d029e01481290e1e038c0c38155087a15ec16882d706b2117c32c8391014e2d720c3c2d11495055620884130f5631643e141298b3e038a08dc59b0f1d038e01f802905a20b5407181290e6a1bbc219810f08121c841f38727023605541958329005a31ec270873682ab00a41b1873482370b4416b82d30c86191c332865d023504a6071802905a20b4c16a87130f8e10cc08784090f2a0f9c14282870f5e1d3446683630eb6139428383fe82370ed4053839081c71c4c01480e30f9603c62d287c681c70b4416b842f052a03c42198409030e038a078c0290f8d00fe01482d705aa031c1e4843f011e0d0c1c686670cde16c41d385db007e03bc124849708121044387878907ce1eaa01fc02905a2041438787c318aa01c463e853f063900a6094811b007e0cd407880290e26108c3398677050e00b4038815502fe1eba0aac2d105ae0b5416f4129807e00a4094803f0405046e01f82810f7e00fc08d843f02aa065c04786ea832f00a420a80c501e20b4416b82d3076a117c3338579074e1f2c19c838e82ab00a4094c3cd0f45046e01481290e4a0c5408d4129805200fc1e6873b02370cd4078802905a60b540f5811b139d00fe078802905a20b5c2bd803f087a04a4062841506b219640aa833d079a12c41d68391071e022c2ab807100f214fc4e7871f032e1c7219ec0f100521c944e7808b09620c561e786d482ab00fc21e857b005204a420a80c50636174c15584b30daa04a401f8029082a03141ac8641066a0b4416983cd062904a655d834f007e0cd4078802902520d1419e870302aa1c9c1c686d8867b0d3c01f843d01e200a416882d706be031c1be86430c8e199432e833d0846055433b872500e20f341c8433d81e200a416b82d30e021bbc1e6833d139d0df619a82d105aa2ea21afc03f087a15ec19a837c868b03c416882d50f5a1c443398155005a1cdc19580c706b2190a094c03f087a15ec19a80f100520e1416882d705aa10841fd84df094a0d7c1e681290f2e275c1a2435f81e204cc29f83fb09be10f401482d105ae0b4c16a838f0cb2197c33283590b1e0ed406383290116273c393434f807e10f419a82d305aa0d3c32c864f09010d3e01f835f087a0cd416982d5069e19ac2d9848086bf00a42098411079a11843d08701179a1e5a1a7c0290826101c01f843d01e20b4416b82d30766155c1418289026614fc18e80710cee2b2437c42838e221f643b9403f8af603c4014828105061c341a7803f0822104c3d487bd179a118201fc28101e2055439880c70ce600b419a82d105ae0b54246858f065600fc3d442838af60cd401482d305aa031420a84410636194424040f181e20a0c367411b8116010c08d428381e20a043c182830df60314014841500ea0b443bb83cd05ae0e4432c879506b30b5c16a857b087a11a2141c029050203c43c18777079a0b4416b80d106b20a0c33383a70722104420983490f1d0a0e14080f10f061e5421e80290eee0f3416b82d306860ed4390808b012211241414359884600a4078807100ee118c3af402986b203c4014879486b300a41ac835f0e261bac06287a305021efc1e986a9055a10c422487cb0e7615e420d808f08bd0eb616b82d309350d7e01487b886b300a41d682870846034416982d508ba118421686eb0f4610c41af83d3068619ac2d98359009223343ad43ad8052080e14087be805300a407882030efe1bec07886ab096d080e014820308920554354870884070eb4014834f05ae0b4c1f087250e5a1bbc03f82870e3a2b24362871f07a6024415282030c360ed2240c50306ad0f86230835f075a00a41a782ab05a60b5428183570b320f8436e82ad0dcd0f8632b85db0ca616c41a1825f07a607b21d6c02905021c343d886ab0b321ef21a7c281087a111438681550e6100a625d80c50af60a041a787b10f361b7424e843d075a1cb44e780290116120422f43ad887a0aac1d684b2869f03142bd828105ae0b4c16a82ad0d521184218844906be0d3c39887250d8a1cdc1e9841b084a194433383570b2a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac42e383e3090a243209bc22d026d0c7e0d9815d054e0c5c283889a863b1694435431b8b3e20aa16fc5a5121508161028886808310e416f83d51276010449142df86de10e41cf826d011a2432168c5a512fd000635180008457100c01786f4840b10d4136420387aa098a0cbc3d504d9063e27084e510e9058e0e58238807300e40cb8163031d07564228403118106fe43b8403105506ee281887e834b042422c419f84f206fa018c23b0061005e0d98016830b0b4c4c4417d8566081209bc1bb12ad04a6159819e82330f444d6404981fa08aa000c36b0b56030c2d58000808326441f14001862a0004024804101be2552087c69308ad043620188ca80930124083c59f1131029e20580a6809316ac1698027062a0124061c59f11f5029e0178136809309ec000804901b6167c46540498526332c00088cf00920f54034c59f12b901262838293119e10d420584570d021a0c2e380490b3e0b22024c1d50d920b441f6864f062e10d4225835705ea0692023c075122100060008047020e043c2d187dc808f011c000810f004e168c2d4881c808f0004087810d0b461f52000c00105a501162258203008a00dc07180c301e9011622582030252030c071802a800301a40808c5500e231ec0168295085e2e6c57c857f186631f436488cf09be061429f8067129e033403082970092041443c888f113221b44408891062e135c284815d04ee0f5432186470c9a04642e6864f0cba17fc2cb82df06ae0e4c1cc817d0a6a12e402280470001012657c87fd0fd21f5c40384d7062e01246694069804e332c085827a804f112c2bf8c33085e31ec0138069014d0c562cf8954861b1384473402b81f2097401583c485bf10d45c042d7889a227a0b4c46d02d10b565b38b73060a2d72066c0cd0bcd04ae095833f18d906fe0e78073037d0b4e2d5859f0b4a25a20cdccad03350b460cb81808593257448a875910a50b1e4a288470eb2243a006c161001900fe1498549007d04461f6811080570fbc015429188120a4214ec1d708ed0a4620589788507167c2d288b084ff167c2d2881c84f7167c42942498b3e26020fcc293119d008e15b802283bf01dc05f419789e213ac00841918b422612078c5ab01e105560eb806682970b8c195400789c2138c46b4001800e000208dc0070ab103de0398075124103c62cf896281df167c2d2898681cf167c45640e1855e321206fc4430a0e012419985d70591010621b8363062e0ccc0248509165900ee03580a2806315341634013837600c2003c0130b3e001c009803b02161baa01dc0130b3e004c13d80e1007617242e7865d01ce0ab43dc801301be0102073c0070026103c06282d705aa15ec21b83e8807703841568013023603840038013081e0b4416a875901ce1db40c0823b0d92153426f842b0f5e100c3a682f309d60dbc19486470cba01041e5857300761efa020c0070026010403a86ea81cf167c00940e181c2004c2cf879481c316ac009403b8ac21574008402980e2109a009c029002603843c440138052004c3d980e7005200ea073c2ad0f85004e00380290dca01d420a87c70af6031416882d701ce171432c8391079e1eec0098735088a0aac07e84af06960ec43a587c3011a072411a8770802700a43e3857b000e031416982d500260b640218757088214240fc40e780521f1c2bd8007018a0b5c16a836680ab038c07c403f89e20baa003c02900aa1f1c0148055061a0154014870f18b203c4077805500521eac00387350f661c3c01f87c7018e0b5c16a857b053900fe61984df18fa14fc16882d705aa190c32c8331072e00b403880e6800f0154014870f000e31ec3e1803b8b321f1a003c02900aa03c43d9803f007603dc3c481910562112c003801281ef00a402a80e18b421f1a01dc02900aa1c3c01d80e10f5500ee02a80290e1e31543e1802d01e21ecc0aa874b00761e2402a80f6807700a402a870f007600fc0a581918f760f3c3724155882600a416882d509ce0cc42c786ad04fe15043b48195032103c602a80290f8e00a402a80f10619044e0a280f281ef00a42ce87c681e300a402a86ab0e1d015602a859f01e2037c01f40f18b4a00fc35587a107b21b9a06fc6eb07aa1ee2053c44b01c603d412483c480830b4416b8409072100fe01f859f01e100fe01481df01e200fc3dd802902aa1f0c141878900821d2c08987350896004c158804301ee026401480a70f660b4c16a821302a61d5c06f84410a1201c41ae849105bd044e2bd802905a20b5c16a80c7088a0f9c3d5819709ce11a43218331005a320406f842900e2044a020c02905061e242bd8041050a1cd40638445052200f42358112850700a414181558052055462a80710af600a41408735018e11141f382ad022700a416882d705aa1ecc0778112861b16643e142df85a20b5c2098390850716743e142818896004c1588c7b18aa001e00380f6849300dc06141f9863619441ae40f183be07e407887ca84070e0c04c807b0ce903c601480f083f307e43d7820307ce1e52101c0290b561f1a0fcc295186631f446784df0a7e0c84077802905a20b5c16a87c70f720e3c1b781f90cbd077e38980290b3e1c3a0cbc029081a105c3d540ef805203bc3d984110f5504a607183be81df102420587a681c7012c004403f807e00a4372859f0dd5) (ReplayFast.packedGroup 6 0x24c43f186ab06ca1fdc40b881506f21044075808103c5054e102819903aa054c2d087de83ab16843eb41998fce047c3ee418788760c5c1b08264828303143f08379033100960a08b7d004a050440d8aa3030d00963f287ed101e139401287d3083209f4017824b0bfa16b40f140258fca1fb440d8025030f166440c40258282061c01287da830f203c0a9c44506ca0c7a08fc36508860c7a072c2090af901ee146846300f6054c0724015823e005440781870512075446687ec83ab07540edc2b101dd075606f87da823310642728118830f00540a0c747100500563518014826f04dc2918992826f2d342968b78802b047c0c38014804707040ed4015802a008c3ef87fd0fd2036c3e7801f026d008e0ea80230b421f9a011c023002a050406d81c38b421f52011c015003e050406f81c2802b00543fe87df09ca008c10dc6b30fae031c21086ab0ffe31ec3f18807082200b4400831706ca11042bd839a8047008c3e7401583aa00542d087e709ca16843ea80238832046200acc3303ca31f42a4854304d60a543558023126210842bf8c550fc6019c06682b30b42070c3f387f7102e1fe40db8014812b08dc04a4187830e08163fe81d58b4220420e1c7d7037f16843ee419782c20acc14e4187823e06fc14988cf084219a419d84a3040e061c0cb82e30a2205042838b62837f047c21081f70526233c334833b094606f41038187032e0b8c5a185230a5a2d8c25f8b5e832f1ffc2d0881480f31f3c3ff80790fe1061e4fd87fa82831fa42d087ee826f037c3eb411f8d46043208cc403005e172c2c781e2821b043440385a7103904362cc81058b422012077c1cb1909030642f84e3105d004e11180c109090006009859f000216ac4aa40018026167c000810b020a2184454802505a1000600080130b3e25ec1e880ef1272024416882ad021a10bc3828677199a2c72086c59f002600044bd80ef12720b4408688a9055a25e404883d110c2043c0ca891e821f09e411189d0821b0ab4148809107a20a8c1b5839e81df004c2cf8ae505a1010602b80410801006e3a0855309ba07c400d8c92802716ac00940e7844e09c4161408784e60a6c1d5402b844e086a009c40b0002004c351802b01ce10bc14a8c3318fa021c07886c9119e137c29f8c5518f601c4666802d0b3e24544ae837907262e6c200865f119623ec2fd8277049500ae351800101ce00ac2cf80ef0b3e0dbc2058087048626c4086402b81ce1a8c000836f0b3e00ac077c10b10a500ae42982930816021c12180f108ae233c340868300562572073c6a305a5038e11f849280df0a1c4664013800201bc009842f052a31f429f80e70b3e1a8c0678105119e1b241b780e281cf1a8c07840e392ba046448a4013800201bc04389a700260dbc205859f0652115c34185c7021a06fc1448ac903a9004e000806f010e0d8c00940c180e61c52043c3d107aa03c415682488027269c20580c10026033c156859f065220ac45584570d021a0c015c5c7074e021a009c40b020a023c22b839f0d021a0c12082ab05461ac42e380e3125a00ac009820481c70a4c467898f12ba0e0442940c1934e03c4087898f08ae1a0435880c107e2039a060c59f127901be000828301de0f44047806f06c611340c2810508160e7c14b82a705560b7c0e18c8680df000407789a70506023c1e88105089a0614205836308ae0e7c34182ab0b8e0c74201859f0b4a04da015c105073e0aac0cb4003851a000c08f815301c603941f5802a80af03040258141030e015c1298153028a01ba09bc3d1081622c4435808f06c604da104c5d90d761cf20cbc32908ae0e7c0cb82a3108908161f1835104bd04de082839f04da0a9c15582a3026e250207bc0f7107a01dc4314087818a0de41c080d700ea021a0f0c42f0afe0a342a6866d03bf180c11884dd19260cfa043c391048a021a08cc0770231065e34185c7090a08b44434137924e242c09b88e6821f042c08288268083333462a40018b56010418a80410002167c408400180020b6400082af0082070c2cf88a905a208e41568235123e25e41018938820f16ac66540998446077a020c0410896084c0004039898e1bcc04c829318ee00e2020c0410002167c13f85ab1546201a076c1c31909029e2cf85ab1195025609d8095042a022c07682088083029c020844d020e033c0c28439020a0a5446785ab0816043a083c0a700821a0435880cf0b56041421c83e3020e05562cf892c820f11340c28c3318fa150c2a48295119e10bc364857f019200041598b9b03ca04060aa835a814f010408080a7019f16ac08340a78002033c2d5844d030a10e42cf88cb021a214c01784e50b960dbc2c780a7065a2574170837b03c1033e2d5844d030a07e421c840b019e043e1b7859f021d033e226818503f215fc21c86810d061ac42e383e30b3e0b24067892c821b0434429404180020abc0e18c870002070c15785a5047201040cb82ad0636167c455836f0409065e2cf88b080830abc0e18239087204140208197055a08d42cf88f3108a21041318866832f167c4354041820a10e415781c30472102c12c82ad046a167c02082a3121a24ec1b7819684b30abc11c859f124e0dbc12c82d68407041421c8202840b0f5410241d58d021a0c35885c707c60752194c10b020a20aa116c6810d06)) (q (ReplayFast.packedGroup 6 0x152c1bd83fc80970f5c0874037806202dc00b40239226200c011892b0446073c4b3802985b2257c2818618804713940278041109e009420185cb0b1e008c4a4825501d6233c4ac40178032244c13b8803006223dc0d9815d002e25442158c59109e031401b892b0446073c15081210c2a1ad40cf853f12ce15ec282848f0c46257c2e28029057a0f7c4ac859706f615541fe8536806f08dc00c803112ce200c48988f7002e2544281851118b2213c062815d036609dc01b82a90af60ad4021804b0742093c2aa81cd028a085a01bc2b51006244c00b895118b2213c03980f309fa2bd200bc27709ca036c427842f052a315463d896700e200b401b824b0bea17e4300858d002e010c029892b0446073c4cb81e880a70ad408940318032014c46388730fca23941448081055a08ec38288dd10622b9445f86cb0ba617642e386bb01ae24cc3f28019118e2b9445f808d03021b2421581e511b21c1441882ad11ba01d42a6823b11ca1114155857b116e143428281cb01de165c018825b0aaa11440cd814116520e1c59740818032231c55188bb0032231c45b82ad11ba020419988d90ba60f9c2e387591061014e0298cc90396014e00c8803112a259c029809b12561b2c2e985c70e0a213c15e80bd8bd2256204dc0530032259c44a88030e0a213c05e809b12be15940be409b851e0aec2e985c70252100c0a1895080a700644b388950556200c489827700a624ac11186cb0ba6171c04d884f00e60484244816f01a9026e36585d30c1e073c111829518fa233c29f83dc80a700644b3889500a6026c4278565017a04644a8842b056608dc0e0813b042a094c19d814309a2056205ec47911ed026e00c829508f223dc467856504ce026c03340539226225422282ab1006257c04782bb0ba617542ec85c70b821aec029884f00e6100c15e895112b2152c23c850311ee165c46781ab1016155412984e903b204e410f80bf07a62522029c80312be0aec2ea85c1011e244c14a88cf12b20c0403b80bc805f04644a84019805e014c36380190e8e039c34a842b0d9210ac14c81b70f3204240a980d90c5d0486062817681b303143e6822700e603640e7874881cf039c09080b7809e070409d8023016e0b3c0b38c788243014c3a3812101ce006402987470d2a10ac15a80cb036e1b1c2bf879f0536054c31785c70bee1e640988337051e074433684df02da154c118815a82db16844c141318e8e039c00c80530d2a10ac3e682270f3e0a6c0a9862f0b8e18b4300815d056a06dc3638799018a0cdc03980d9039a16844c18507033a04c40d5880b09d2049c17740e78e8e014c00c82b9025e039c31586950856054c31686b102da06c20bbc073039e03620b6c4430331039e0b6874700a61b1c00c80e70d2a10ac33684e902eb13bc0ba40e7853e0ae4432812f01ce18b431786b10d2a06c40bb82270f9905de0db879902ee15942e3833708560acc2d08925130601cc06c837b0a9607341fe821d191633ca0bbc25f032105b63a38053057204bc0b681b081cf06dc0a980e70b4210ac48f4175824e05f20b6c4790f3d036630785c701b203540f381e907ca05d40b6817680a70a540bf805282a706dc07385a10d922492029c69500330064017c5a111c90066190801500a600642d0886902120a64434802f127d006602980190b4231ec0168c5500e20a54217893f02a6242420086c9119e33320a9c42f04e6054c63e86c90a7e08844924019864200540df805306420054382801881f70db41fc40198b420a640db88af127e2494073862d0d62110c00c40538642005402980fb024304243cc40fb82420ad40658053064200542bf8179009e069414781d10c06153411881df00360bac0cd83eb01f506960db84e504e616844348925083208ac12381a482f3168443480db1211048602981b705720c8400a812f03860a3c0e8854d046207c409081790f31070e14f81b7064200542d08869124a040620c81a480a70c8408082b500ae07840338c7b012e014c0794101864200540df829f052a10bc0db8321186631f436488cf03ca128c2a18101038606c2080c295019215fc159810083870c8400a87cd01ce18b435885a1066624220dfc103036100be112802e83631684457419980321d220bdc93f08b6260a0a9c15d0362184c2fd82e702f5050620c80c5074e1094191875d072d00a63ac89a90052256208fc11f11ed04361e38111043219a2075c36d0c95020606f88b6805f06dc1f94025918e00bc42740158d460204012801501d61124243810c820b10ec63440eb81d62e8c08287fd0fae20143e780c708420a4c20c88070af60aac222833b12621f8c0fc853f0fe220043ff831706ca140c1bc8497091a114c32e85b30d762ebc24c41059746070c07f81be810300940408105028216644034141804a02042d38105840a112408287df100a1084403857b003e24c43e787e30d521fc440087ff087a0502082c47b0b422072040c08101d716140864081840a0054012808101d604120a5c411062e0d840a540eb804a108400a80810af6054c07587df0fae1fa427280c7088a0c5c1b2893104361f8c3f887cf100209dc20c802f02820e2c19787ff06ee19342a585cf061e0e8a075c5a1010320743ee88070fce03fc2728273057e1f542108c7b18aa31f401680710a7e) (ReplayFast.packedGroup 6 0xb6113807703dd009e01388de804b0094272802c8013063c43884e3114d0006000800880070004001401580020052029c0011141013e0008948809b000440d404b80022062023c00110b100ee0008972807300044ba4031800225b200cc94b008e258400c83d310090066000894b06d2006444b804712c20bdc4b2880500620dcc17d8b6701fa21445d184fb007230e2018c2fb1869006600089650892189c4a9804b12b61044023896106f200ec18b86b311f210ec4a58507030e19442c58019006221445d18038809700041928964808f00044b2846100be00044b2844708ba252c3138953009a256c171880507ae012c0238bd8809b00042de8964809700044b2841f083a0bb2023c52d0a56148c6128c271852127c0d04019818a0c5c2c583a7084a00644f14045884207da020c1af049a05c40b98aa0800b0004002400b827e0bc4005403d89ca223a01dc94b079a256a01cc8c909ca254a013c4e309c2235200bc3530771003627184e11189000635185ab002e00ec083800104f6103c13485c70d0610d42cf836b08ae0f644a64001886a00ec169800d020e00040138295019e233c0a180690ac210241ea820302aa00e4159836b08ae1a0435881c1012900ee083800d05a6042c62c827a807300e4061400181e21a8c2d58001002f005c0064001800216ac2cf88530866041c1e8826d06e2253201cc0df08f20c5408e80a6806f01e4023801b80e601dc42540138122004a000c6a3000231640064001889a00041f38184802f005c00d4031882203ea015c109005500be017899d02e62752017cbb704c22fb2016c4e312fd00a628381ba800f001c4714025861a236a011c47108da159a00dc59f12290066171814b01a60e4200bc2d30856005a000c00104fd005e36482d2801b00040834009839600160c28003800604740028003038e153411e819308fa04ac0e9803d010500160018005039203840018005173607240148285055a0224004891d11d6221400b80de801308d400482ad0d221444006801b106e21f400c890503ba1b2a00dc2230a0a08fc580400980360022006c90912fa266406f88ae801323c4017888a800b00a4001802d02c206f4004891312a20094427841912ce0034002892b0446073c01182db056e13fc0d186190072257a011c84f112a04d44c886ca801b213c021804f112a04d44c8812c80131f340148025000600b400481bd02c2008c06582db009e0adc00681a3007200ec20040238e9204d40fc82f301121a441038aef0b4222bc4348983004602341c4810e8013000c0de8005009a08a40cb8008805b00b4489802912a223dc0018025109e01cc4b385050a220d9401881f9011100c61ba8b0e805b1684016402f81be24da016c029000625f44928909053606d45cd810110d100a6001811d002900965cd8002804703fc0bd401b911603f44214017802e1fd200cc83701fa21f200bc88501fa20fa001c6a30032200c00b8967000624ac152801b1226008c10982d9080210c44af808b0aae140c01485968047006400d8913000624ac00b880311ee00b40228025004500b64b384410a0a244c401895f0aae024439e80298d6e16c436b80bc804b231c427827d004a00b420c85fd0b6a03742f486da80370064001892b12ce005c4018223039e00a400c80031256073c4018223118e09dc4b382a50af6005c47b81b302ba141430c895f0896006c4a8842b18b2213c062824f0c46010c30680f9033e09444cb401b918e05740d9857b09ca009c463884f004a03142d74003802e15fc017828f0c06000c109816707d619b40ba828f0afe13e42a881de800700bc0e880170afe0a3c301801912ce02744af82b50af6032c46388f704621534001884f0e320314147895100360c5c016841912b204142fa402f802e02dc00c801712ce244c017895118b2213c46388f7018a0ad401b809700620fd402a40318032231c00b8967122600bc4a88c59109e031447b8511013a200c03985030062152c01b842b07f900de154815d036609dc28182b50af603cc02183a1049e15540e68237042d00c60448301162500be463891304ee200c272831706ca00bc47b8041109e009403984190d4900be1b28317118e13942818441056a06cc0ae82a90b6e010c0798097005e213c012841909da00b2017c05700cd00b613e8ac4802f006440188c7002e04bc44a842f005e1b24401892b011a259c22282ab052a05fc06388cf1006244c63d802d12a213942bd8277039e00c41118c5500e22564042841100c20c5c1b2850303c6190c323864f0ad6188c2c683570402057c0f38123022d00c60d9887a805f005c00c8803025e0a540bf842f019200bc159803103a219b439481e509f201f425384828063005c00c8803025e00bc14a8c55119e021466681d7038900be00c88c7002e200c097829502fe254408f8894802f005c0188019118e0ac407680170062006446388e50a061f94158851115ca22fc017803702c622ea01bc2811062140c039822315ea0b945ab402f917e239447080910e7a0ab43a286b711ba22ec2e083cf0131005e0188017032a005c38c8019002e1c14017884e80471c644a840178062076c01880191006244c00b804f056e008c4a8842b18b2259c42780371256088c0e785030c32257c379808b00a62564025894880a7))) (q (q (ReplayFast.packedGroup 6 0x1b6211807a807b00f4436406b809630b200cc0b700ad0036006801880c309d41398056803f007c02b404d80c203f4081884a8097004c01d8c3c800701f4001804a80930134024803f00262f82034c25108cd01960328ad715b600fc56f406580ca2b540098adc80cb00ec0238ad8808b0114558803f156501160238013155d00e60008b8d00722e240238b8f00762e1c33c804506e602a201cc2fd007202a41088b93171a13045c78013170e196c28b8b9080732e3401c8c8f171d018e1d2800080c30184351889080c31684455405f80be2da45b9803b16bd017e02f804700262d6a02fcb67007e2d72029cac1157e00ec55e4051976a2e9c01d8ba0809f1184000404d97b62f8c01d8bea80932f640238bd680270c4400940478616004a022c307002500fe182801280770c0c00940398626004a018c931000500b600284f88017002c028401b80ca027c2b28cd4800b000c0028b8b05f5001614988cf000600145d18931011100160018b8b000600c4058845d08920a4c19d866900b200ec1b98095002a001400d81490ada011431881a68037000c0188373002a0a4c01f802d0076004c5d180951262006a002c00300620dcc00a80b108ba1124149833b007e00b402c803b00262e8c04a8043014a01ac04e800504ba006c0ab814908c9006e05780a701ee006c1e982c105a9001601880b1052619a4278800306e600b404a805d04ae004c0c5803902a2001405f40458a22011201fc00300620a4c058803e808b019c0554043814618fc050403f8cd2117432d8688807700c404a8293059a321412e8039812a01740a7818a805300a4047806c80631184001402d8c9201a4106402b85ee004a00fc07300ea22e200bc2e30027007c351894d0af6007c3518013008e031401680c90056251c21e855700c207b4446857d012603942e985d50b6200c44a2841506f2005c21240318d46007c018402b803e1a8c0158061111900ae00f86a3005600c60188c6480571a8c00f80e918ca1a8c00f8945009e004c04d87fb06e600aa016c6a3003e018444681ed009e004c2cc894b126200c416385c50d621d0c04587fb057600b44a383730aca0132018c01f0d46032c027401380620f9c0094031803e013c55d8013802600c400f804f01c6014c0f6803901be23fa01cc01f00de013a01bc52b0a4e2d22009c061002630cc5d18c7d094613e426e853f18aa01c414a857f03da108c00f86ab0fc6005402f8037019a22344a18945128e0a5c04c401380c207b45d18423003e1f8c00985991296228c4688287119a11e4480403783da0a1c46687d90a22018c052867d163d007e2d08c5b003e000c2d3803a805b11ec0f68047126200ac4a2891912d604cc20c80368057011c2108415005600b401c888d11ea01245d5403983da105409980378a7e00dc57280c8805b07b449889171106037c474402b926200ac0dc890e8057011c20a81ed08421d642e285c90d6219740158bad007e0a4c0228755102614fc446894d006e08cc09687430192251c021808b0ac604f408681ac8057011c0dc81ed12860464461401f884216843f180138026011c015801f00fe246a00fc0390026011c016801f114900b6009804700561aac4bb802d101a25c4047843f0072004c0238423010a19dc3ec807101920a8c11180ba805b169c4a6402b92e220340428013008e25bc016894d0056316a016c971101a02140098047005625dc20983cf0072108c07186770fb2229403880c90cfa10fc15183bb05f209bc0c4891b0aaa087c29f89f70ae205344db402b879e00e400f8931114a246c21f802d04c625343ec80c88027021440689710072034c4bb84211262246c13c80d512de0f3c20a838103e6004c2e485c70a7e03242e0862f02662eb419d894d11a6094c113802b010e022c0e2890281ab032c01c40d38b4e1a8c4a640cf879e01d437883808187224c07e884c815f030c09280ae817f15dc05581270416083c0b24047808e217442d8421017e0edc41140bf808e217442d80bf0197152c40589af0cb6118205fc7d1008e217442d84210fc6215c498883b10aa02fc0168846817f217442d8047126202243e884210fc62b9423d80be8193032462589288193032c49781b911de01840f680c881972aec44e40c981be2222063c6b30001030e17a80af06060c2c5ed40c18292069a01bc98d033d00be0178475017200da05fc0a5030607b433e8ae6817b107434486a8816f139406040b18842000a01bc0410e7d006e01b801b1071029e0538b0316160c4458440a7814e2c441818b06814f0c2c05340af97d60b145f04005800a02cc05a8c03182a0c146054005800a2c2458880a7860a2c12002c0b915fa0c2c57f40018002001204ec22f03f900060008cc88137111c20240998822062204ac1c9074a0012048c0910a0e207c0818834812303f4084850710f102365bc8c8f16d901e603c88250212223a042c06103d9020e58f8b7501622d5a033c0810052040c0334081810202e40568b2a810330640578b2680fb2aec00a4079820603f44244077888e0f041f687e280d312a418c40678a06141c47d404d82221a1a025c04b0b320132030c0610006227a030c06100ce253423d8c6480cf11ec599406183d60164230405f92621aac042402d879e00b202bc0570d4620b202bc5a11065) (ReplayFast.packedGroup 5 0x2d1c05680b3164a2bec6668001195901565a280b917c100e601c80630126004c103804b80da14ac291807e8073323c00dc063003600e40258211002f015400b8bf4809700e40498013040e018c025804880ab005c2918c568073006c049801300c60214002803917ee0bf45f1805906aa2b3a01cc093010a0bf400980050036024c1038523187e007600e8c2e8037024c009820700c600ac26f80850036001604981a1000a3392015c02b0a4e0052015c0630047005c031852d0a3a2ff2009c06318ea134c00b846d0026006e296851d17fa0c245ef803f05fa2f9a009c06318ea134c00b801308da006c62b8309185e0bf461f801d8076313a00dc46d0916148c5fd8bf5096a165425384a300722fe408a85330a02046c1d4802b19122f8a00bc5190a56149c5fb401380b6006c12a825109a631d4237847100ba024c03182ed0026025404d802300aa017c34b8045002e016404140138036134c0478c7500ba024c03180b1010e015402f8049094e13ec02c800305160194044852d0025006e2698c7500ba024c031801d00ae016c04783ed010e01540018309094e13ec02f80490316016412e816101f201941658017078614b400d801280af00742698c7500ba024c031809501360bfc011809f00aa1a5c18484a709f6270402b401d88de11b4058801c80af018c00b813680ab0bb4025806c80a3031c288404381320254049805901ea0144021820d06fd01360318059018100b623f802d0d31005e0018093009a015403c8091002d015601580568013002407e801880a3335464f82b5012e0152022c08100dd004e0098051016a02cc0228c37184a30540b78607028e2f2203ac00902060032009c0131621011e2b480768027011c01d80131615011e5838047160501b603a851900f9012e295804a802f005c610400180da0002021c043000101de03b8000814f032c00040a5817a0002051c9af000102861fd8000813f18ec000409d8b7a000204dc4470001026620e8000812b1124000409386e60002047c45d0001021e2118000810b079400281688107068c16e81a881032e8c000407b962e13f45754045808a2ad2035c08101050106023803b169219e45a1401580d600041b9814902a2084402e805900c6055c00a804100fa00bc03d80b9010901ae108804b810e012c0358047183d021e6138c4d007e30e2042cb6100762daa03fcc51188200ec618407d97ba2f9401d8bec80f7309c5db8c3915c2181c5e540419782303c6038b9917aa2b4c020860680eb2f9c5ef803b17dd01ce5e78bd100762f4a02bc0c302060424413403d80f2139402b810901fa00f2037cc7b09f5)) (q (ReplayFast.packedGroup 4 0x2603180070012002c02485230039002e01f852d0a3a2f7a004c0090a5a14745f34009987e148c5f14007800e024c00a80851921001e02c8001070a0174049806309be004c0288007006e00ac001852b17b62aac567849500420c9c00782e90c6e16ec01a803302d6034401e80a10011001e009805109be000404e805d0126018c0ab8151014e1a8c0528003005e0634051800700ea33542b4800a8027137c031804a801b027417d40058046005a000c01b000201740318005013e01640a480690a2100160008013000a017400c808903f600c400086a3002600140498207002a00342d080248033000c00f80390116006c0008031047a0174009800503f608443518093040e018c00a805102a200f4006801903ea11cc0308047000e033c0134039800208f402e8013000a07ec3518093040e0054028803d0155007e00080030422006c3518013000a024c103805d00c600540288151031a00f4239801f15de2bc401d8af2805b024c0164001812600e404282fd0036004c10380630082055c00040418036024c01c8013040e021417e81570292054402c805d008a1334001852300d60154656804100ae014c54e8b39167e07fc5b14057817202cc58940559876023405c8c108083306401d8c08800301cc0018055000202e4020400180c6) (q (ReplayFast.packedGroup 1 0x18c003804b000e000404e805d0126018c04280450012127c016801102ae013405386a3014a1374001804309f601c466a8c6d00d6019c291802900f5) (ReplayFast.packedGroup 0 0x13c000800d0126018c00186790cb6083463a80048007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18334 : (runProg 6 (evenMask 217) (s18334,get4 s18334 0) p18334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h39 h56 h64 h68 h72 h80 h84 h103 h108 h120 h124 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u72 (R u68 Z173 68) 72) 84)
  have u66 := (R u84 (R u72 (R u68 Z179 68) 72) 84)
  have u76 := (R u84 (R u72 (R u68 Z184 68) 72) 84)
  have u100 := (R u84 (R u72 (R u68 Z186 68) 72) 84)
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s18334 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5006 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1381,Z6402,Z1381,Z1381⟩,⟨(R u109 Z2325 109),Z7688,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3536⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z5236,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨(R u29 Z1510 29),(R Z6636 u108 108),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2516 113),Z3758⟩,⟨⟨Z781,(R Z5549 u100 100),Z781,Z781⟩,⟨Z1819,Z7244,Z1819,Z1819⟩,(R u56 (R u39 Z2790 39) 56),(R Z4151 u100 100)⟩,⟨⟨Z1125,(R Z5842 u127 127),Z1125,Z1125⟩,⟨(R u109 Z2121 109),Z7493,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3150 93) 109),Z4528⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5062,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1414,Z6464,Z1414,Z1414⟩,⟨(R u109 Z2358 109),Z7737,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3585⟩,⟨⟨(R (R Z560 u67 67) u76 76),(R Z5272 u100 100),(R (R Z560 u67 67) u76 76),(R (R Z560 u67 67) u76 76)⟩,⟨(R u29 Z1564 29),Z6948,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2551 113),Z3857⟩,⟨⟨Z883,Z5632,Z883,Z883⟩,⟨Z1924,(R Z7305 u80 80),Z1924,Z1924⟩,(R u56 Z2847 56),Z4211⟩,⟨⟨Z1177,(R Z6076 u108 108),Z1177,Z1177⟩,⟨(R Z2184 u108 108),Z7525,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u64 (R u56 Z3273 56) 64),(R Z4583 u100 100)⟩⟩,⟨⟨⟨Z293,(R Z5126 u127 127),Z293,Z293⟩,⟨(R u29 Z1468 29),Z6520,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7787,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3652⟩,⟨⟨(R Z589 u4 4),(R Z5453 u127 127),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u64 Z1626 64),(R (R Z7075 u80 80) u108 108),(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u113 Z2604 113),(R Z4052 u76 76)⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z5707 u127 127),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1969,(R Z7421 u80 80),Z1969,Z1969⟩,Z2965,Z4328⟩,⟨⟨(R u84 (R u72 Z1233 72) 84),Z6156,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R Z2236 u108 108),Z7583,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3434,Z4702⟩⟩,⟨⟨⟨Z406,(R Z5164 u127 127),Z406,Z406⟩,⟨(R u93 Z1492 93),(R Z6576 u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3713⟩,⟨⟨(R Z719 u80 80),Z5494,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1712,(R Z7153 u108 108),Z1712,Z1712⟩,(R u56 Z2748 56),(R Z4099 u76 76)⟩,⟨⟨(R u93 Z1070 93),Z5741,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2031 39),(R Z7448 u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z3033 124),Z4428⟩,⟨⟨Z1321,(R (R Z6321 u80 80) u108 108),Z1321,Z1321⟩,⟨(R u45 Z2298 45),(R Z7653 u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3489,(R (R Z4956 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5014 u76 76) u100 100),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1400,(R Z6424 u108 108),Z1400,Z1400⟩,⟨(R u45 Z2330 45),Z7693,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3546⟩,⟨⟨(R (R Z511 u66 66) u76 76),(R Z5248 u100 100),(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨(R u93 Z1530 93),Z6658,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2521 113),Z3773⟩,⟨⟨Z789,(R Z5580 u127 127),Z789,Z789⟩,⟨Z1824,(R Z7258 u108 108),Z1824,Z1824⟩,(R u39 Z2807 39),Z4163⟩,⟨⟨Z1139,(R Z5868 u127 127),Z1139,Z1139⟩,⟨Z2150,Z7503,Z2150,Z2150⟩,Z3183,Z4535⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5068,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1434 u20 20),Z6472,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2362 109),(R Z7750 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3596⟩,⟨⟨Z568,(R Z5284 u127 127),Z568,Z568⟩,⟨(R u29 Z1568 29),(R Z6975 u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2556 113),Z3875⟩,⟨⟨(R Z907 u20 20),(R Z5653 u100 100),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1945,Z7358,Z1945,Z1945⟩,(R u56 Z2853 56),Z4220⟩,⟨⟨Z1198,Z6086,Z1198,Z1198⟩,⟨Z2189,(R Z7539 u108 108),Z2189,Z2189⟩,(R u64 Z3280 64),Z4599⟩⟩,⟨⟨⟨(R u39 Z320 39),Z5139,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1476 29),Z6538,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2412 109),(R Z7799 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3675⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5462,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1655 u80 80) u128 128),Z7091,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u113 Z2615 113),(R Z4062 u76 76)⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R Z5712 u100 100),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1975,(R Z7428 u80 80),Z1975,Z1975⟩,(R u124 Z2983 124),Z4336⟩,⟨⟨(R u72 Z1241 72),Z6248,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2240 u108 108),(R Z7612 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3454,(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z5186 u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1496 93),Z6584,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2493 49),Z3719⟩,⟨⟨Z724,(R Z5511 u100 100),Z724,Z724⟩,⟨Z1737,(R Z7181 u108 108),Z1737,Z1737⟩,Z2768,(R (R Z4118 u76 76) u127 127)⟩,⟨⟨Z1091,(R Z5752 u127 127),Z1091,Z1091⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z7455 u80 80),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u124 Z3080 124),Z4451⟩,⟨⟨Z1330,(R Z6328 u80 80),Z1330,Z1330⟩,⟨(R u45 Z2312 45),(R Z7660 u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3498,(R Z4968 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5028 u76 76) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1406,Z6434,Z1406,Z1406⟩,⟨(R u45 Z2334 45),Z7701,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3566⟩,⟨⟨Z522,Z5261,Z522,Z522⟩,⟨(R u93 Z1534 93),Z6674,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2525 49),Z3799⟩,⟨⟨(R Z802 u8 8),Z5601,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1832,(R Z7272 u108 108),Z1832,Z1832⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),Z4183⟩,⟨⟨Z1147,Z6046,Z1147,Z1147⟩,⟨Z2158,Z7507,Z2158,Z2158⟩,(R Z3208 u128 128),Z4548⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5097,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u124 Z1443 124),Z6480,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2382,Z7759,Z2382,Z2382⟩,Z3620⟩,⟨⟨Z575,(R Z5312 u127 127),Z575,Z575⟩,⟨(R u93 Z1582 93),(R Z6994 u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2578 49),Z3880⟩,⟨⟨Z936,(R Z5666 u100 100),Z936,Z936⟩,⟨Z1949,(R Z7399 u80 80),Z1949,Z1949⟩,(R u64 (R u56 Z2860 56) 64),Z4231⟩,⟨⟨Z1203,Z6122,Z1203,Z1203⟩,⟨Z2209,Z7543,Z2209,Z2209⟩,Z3333,Z4651⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u103 103),Z5146,(R (R Z352 u67 67) u103 103),(R (R Z352 u67 67) u103 103)⟩,⟨(R u93 Z1484 93),Z6546,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2453,(R Z7823 u108 108),Z2453,Z2453⟩,Z3682⟩,⟨⟨Z671,(R Z5471 u100 100),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7121 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u124 (R u84 Z2663 84) 124),(R Z4080 u76 76)⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z5720,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u39 Z1987 39),(R Z7434 u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2990,(R Z4382 u100 100)⟩,⟨⟨(R u93 Z1281 93),(R Z6298 u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2249,Z7634,Z2249,Z2249⟩,Z3460,(R (R Z4911 u76 76) u100 100)⟩⟩,⟨⟨⟨Z459,Z5213,Z459,Z459⟩,⟨(R u29 Z1501 29),(R Z6602 u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2508 113),Z3725⟩,⟨⟨Z748,Z5527,Z748,Z748⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z7193 u80 80),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,Z2778,Z4130⟩,⟨⟨Z1108,(R (R Z5778 u100 100) u127 127),Z1108,Z1108⟩,⟨(R u56 Z2047 56),(R Z7466 u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R u124 Z3100 124) u128 128),Z4495⟩,⟨⟨Z1355,Z6354,Z1355,Z1355⟩,⟨(R u109 Z2316 109),(R Z7670 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3505,(R Z4980 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z5049 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1410,Z6456,Z1410,Z1410⟩,⟨(R u45 Z2338 45),(R Z7714 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3575⟩,⟨⟨Z551,(R Z5267 u127 127),Z551,Z551⟩,⟨(R u29 Z1554 29),(R Z6934 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2530 49),Z3852⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5610 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1879 45),(R Z7296 u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u64 (R u56 Z2842 56) 64),Z4200⟩,⟨⟨Z1158,Z6066,Z1158,Z1158⟩,⟨Z2162,Z7517,Z2162,Z2162⟩,(R u64 (R u56 Z3266 56) 64),(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u72 Z276 72),Z5116,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u84 Z1450 84),Z6494,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2386 45),(R Z7777 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3639⟩,⟨⟨Z584,Z5436,Z584,Z584⟩,⟨Z1606,(R Z7018 u108 108),Z1606,Z1606⟩,(R u49 Z2589 49),Z3884⟩,⟨⟨(R Z960 u20 20),(R Z5679 u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1962,(R Z7407 u80 80),Z1962,Z1962⟩,(R u113 Z2928 113),(R Z4250 u127 127)⟩,⟨⟨(R (R Z1222 u8 8) u20 20),Z6146,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2215,(R Z7548 u108 108),Z2215,Z2215⟩,Z3372,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),(R Z5152 u100 100),(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨(R u93 Z1488 93),Z6556,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7835,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3707⟩,⟨⟨Z694,Z5476,Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7131,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2708 113),(R Z4087 u76 76)⟩,⟨⟨(R u84 Z1037 84),Z5733,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u39 Z1999 39),(R Z7442 u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R Z3020 u60 60),Z4404⟩,⟨⟨(R u93 Z1293 93),(R Z6310 u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2260,(R Z7645 u108 108),Z2260,Z2260⟩,Z3465,(R (R Z4927 u76 76) u100 100)⟩⟩,⟨⟨⟨Z478,Z5224,Z478,Z478⟩,⟨(R u29 Z1506 29),Z6610,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2512 113),Z3738⟩,⟨⟨(R Z774 u80 80),Z5540,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1789,Z7207,Z1789,Z1789⟩,(R Z2783 u120 120),Z4143⟩,⟨⟨Z1118,(R Z5801 u127 127),Z1118,Z1118⟩,⟨(R u45 Z2084 45),(R Z7475 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4516 u100 100)⟩,⟨⟨Z1360,Z6370,Z1360,Z1360⟩,⟨(R u109 Z2320 109),Z7675,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3530,(R (R Z5001 u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z5007 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1383,Z6404,Z1383,Z1383⟩,⟨(R u109 Z2326 109),(R Z7690 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3540⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z5237 u100 100),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R u93 Z1527 93),(R Z6640 u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2517 113),Z3759⟩,⟨⟨Z783,(R (R Z5550 u100 100) u127 127),Z783,Z783⟩,⟨Z1820,Z7248,Z1820,Z1820⟩,(R u56 (R u39 Z2795 39) 56),Z4155⟩,⟨⟨Z1128,(R Z5846 u127 127),Z1128,Z1128⟩,⟨(R u109 Z2122 109),(R Z7494 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3151 93) 109),Z4531⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5063 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1416,(R Z6466 u108 108),Z1416,Z1416⟩,⟨(R u109 Z2359 109),(R Z7741 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3589⟩,⟨⟨(R (R Z562 u67 67) u76 76),(R Z5275 u100 100),(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨(R u29 Z1565 29),Z6951,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2553 113),Z3861⟩,⟨⟨Z900,(R Z5637 u127 127),Z900,Z900⟩,⟨Z1931,Z7312,Z1931,Z1931⟩,(R u64 (R u56 Z2849 56) 64),Z4212⟩,⟨⟨Z1195,Z6078,Z1195,Z1195⟩,⟨(R Z2185 u108 108),Z7531,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u64 Z3274 64),(R (R Z4587 u100 100) u127 127)⟩⟩,⟨⟨⟨Z300,Z5133,Z300,Z300⟩,⟨(R u29 Z1470 29),Z6528,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7789,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3671⟩,⟨⟨Z618,(R Z5454 u100 100),Z618,Z618⟩,⟨Z1627,(R Z7080 u80 80),Z1627,Z1627⟩,(R u113 Z2612 113),(R Z4054 u76 76)⟩,⟨⟨(R u84 Z1019 84),(R Z5708 u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1972,(R Z7424 u80 80),Z1972,Z1972⟩,(R u124 Z2973 124),(R Z4330 u100 100)⟩,⟨⟨(R u72 Z1235 72),Z6186,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2237 u108 108),(R Z7590 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3439,Z4703⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5172,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),Z6578,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3715⟩,⟨⟨(R Z720 u80 80),Z5497,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1723,(R Z7154 u108 108),Z1723,Z1723⟩,(R u56 Z2749 56),(R Z4100 u76 76)⟩,⟨⟨(R u93 Z1076 93),(R Z5742 u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z2032 39),(R Z7449 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3034 124),(R Z4432 u100 100)⟩,⟨⟨Z1322,(R (R Z6323 u80 80) u108 108),Z1322,Z1322⟩,⟨(R u45 Z2299 45),Z7654,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3491,(R Z4957 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5016 u76 76) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1402,Z6426,Z1402,Z1402⟩,⟨(R u45 Z2331 45),(R Z7698 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3547⟩,⟨⟨Z512,Z5253,Z512,Z512⟩,⟨(R u93 Z1531 93),Z6660,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2522,Z3774⟩,⟨⟨Z790,(R Z5586 u127 127),Z790,Z790⟩,⟨Z1826,Z7259,Z1826,Z1826⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),Z4166⟩,⟨⟨Z1142,Z5935,Z1142,Z1142⟩,⟨Z2151,Z7504,Z2151,Z2151⟩,(R Z3205 u128 128),Z4536⟩⟩,⟨⟨⟨Z244,(R Z5072 u127 127),Z244,Z244⟩,⟨(R (R Z1438 u20 20) u60 60),Z6474,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2363 109),(R Z7751 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3613⟩,⟨⟨Z569,(R Z5297 u127 127),Z569,Z569⟩,⟨(R u29 Z1569 29),Z6976,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2557 113),Z3876⟩,⟨⟨(R u84 Z920 84),Z5658,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1946,(R Z7379 u108 108),Z1946,Z1946⟩,(R u64 (R u56 Z2855 56) 64),Z4226⟩,⟨⟨Z1199,(R Z6110 u80 80),Z1199,Z1199⟩,⟨Z2197,Z7540,Z2197,Z2197⟩,(R u64 (R u56 Z3284 56) 64),Z4603⟩⟩,⟨⟨⟨(R u72 Z328 72),Z5141,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1477 29),(R Z6541 u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2421 109),Z7810,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3677⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5463 u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z7100 u108 108),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u113 Z2617 113),(R Z4064 u76 76)⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),(R Z5715 u100 100),(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨Z1976,(R Z7429 u80 80),Z1976,Z1976⟩,(R u124 Z2984 124),Z4351⟩,⟨⟨(R u84 (R u72 Z1244 72) 84),Z6260,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨Z2243,(R Z7613 u108 108),Z2243,Z2243⟩,Z3455,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z5192 u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1497 93),Z6586,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2505 49),Z3721⟩,⟨⟨Z729,Z5516,Z729,Z729⟩,⟨(R Z1759 u100 100),(R Z7190 u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2769,(R (R Z4119 u76 76) u127 127)⟩,⟨⟨Z1095,(R Z5754 u100 100),Z1095,Z1095⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z7456 u80 80),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u124 Z3082 124),Z4463⟩,⟨⟨Z1343,(R Z6330 u80 80),Z1343,Z1343⟩,⟨(R u109 Z2313 109),(R Z7667 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3500,(R (R Z4969 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5037 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1407,Z6450,Z1407,Z1407⟩,⟨(R u45 Z2335 45),(R Z7705 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3568⟩,⟨⟨Z531,Z5262,Z531,Z531⟩,⟨(R u93 Z1535 93),Z6696,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2526 49),Z3808⟩,⟨⟨(R Z803 u8 8),Z5603,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1835,(R Z7274 u108 108),Z1835,Z1835⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z4187 u127 127)⟩,⟨⟨Z1148,Z6050,Z1148,Z1148⟩,⟨Z2159,Z7508,Z2159,Z2159⟩,Z3209,(R Z4550 u127 127)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z5101 u127 127),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u84 Z1444 84),Z6484,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2383 45),Z7761,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3632⟩,⟨⟨Z577,Z5420,Z577,Z577⟩,⟨(R u93 Z1590 93),(R Z7002 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2579 49),Z3881⟩,⟨⟨(R Z957 u20 20),(R Z5667 u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1950,(R Z7403 u80 80),Z1950,Z1950⟩,(R u49 Z2895 49),Z4232⟩,⟨⟨(R u56 Z1205 56),Z6124,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2210,Z7544,Z2210,Z2210⟩,Z3335,Z4655⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),(R Z5147 u127 127),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u93 Z1485 93),Z6548,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u64 Z2454 64),(R Z7824 u108 108),(R u64 Z2454 64),(R u64 Z2454 64)⟩,Z3683⟩,⟨⟨Z682,(R (R Z5472 u100 100) u127 127),Z682,Z682⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7123,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u124 (R u84 Z2669 84) 124),(R (R Z4082 u76 76) u100 100)⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),Z5723,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R u39 Z1989 39),(R Z7435 u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2991,(R Z4384 u100 100)⟩,⟨⟨(R u93 Z1286 93),(R Z6302 u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2251,(R Z7636 u108 108),Z2251,Z2251⟩,Z3462,(R Z4916 u76 76)⟩⟩,⟨⟨⟨Z471,Z5217,Z471,Z471⟩,⟨(R u29 Z1502 29),(R Z6604 u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2509 113),Z3733⟩,⟨⟨(R Z771 u80 80),(R Z5531 u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1763 u66 66),(R (R Z7195 u80 80) u108 108),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2780,Z4132⟩,⟨⟨Z1111,(R Z5781 u100 100),Z1111,Z1111⟩,⟨(R u72 Z2071 72),(R (R Z7468 u80 80) u108 108),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R (R u124 (R Z3101 u108 108) 124) u128 128),Z4507⟩,⟨⟨Z1356,Z6362,Z1356,Z1356⟩,⟨(R u109 Z2317 109),(R Z7671 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3506,(R (R Z4981 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z5050 u76 76) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1411,Z6458,Z1411,Z1411⟩,⟨(R u45 Z2339 45),Z7725,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3578⟩,⟨⟨Z554,(R Z5268 u100 100),Z554,Z554⟩,⟨(R u29 Z1555 29),(R Z6941 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2531 49),Z3854⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5616 u100 100) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1905 109),(R Z7298 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 Z2844 56),Z4202⟩,⟨⟨Z1167,Z6068,Z1167,Z1167⟩,⟨Z2171,Z7522,Z2171,Z2171⟩,(R u64 Z3267 64),(R Z4563 u100 100)⟩⟩,⟨⟨⟨Z281,(R Z5117 u100 100),Z281,Z281⟩,⟨(R u124 Z1452 124),Z6500,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7778 u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3641⟩,⟨⟨(R Z586 u4 4),Z5438,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1623,Z7029,Z1623,Z1623⟩,(R u49 Z2590 49),Z3885⟩,⟨⟨(R u84 Z967 84),(R Z5692 u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1963,(R Z7409 u80 80),Z1963,Z1963⟩,(R u113 Z2933 113),(R Z4251 u127 127)⟩,⟨⟨Z1229,Z6148,Z1229,Z1229⟩,⟨Z2232,Z7559,Z2232,Z2232⟩,Z3375,Z4675⟩⟩,⟨⟨⟨(R u72 (R u68 Z391 68) 72),(R Z5155 u100 100),(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨(R u93 Z1489 93),Z6570,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7844,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3708⟩,⟨⟨Z695,(R Z5480 u127 127),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7138 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2713 113),(R Z4088 u76 76)⟩,⟨⟨Z1042,Z5736,Z1042,Z1042⟩,⟨(R u39 Z2001 39),(R Z7444 u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R Z3023 u60 60),(R Z4419 u127 127)⟩,⟨⟨Z1304,(R Z6314 u80 80),Z1304,Z1304⟩,⟨(R Z2267 u60 60),Z7646,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3467,(R Z4932 u76 76)⟩⟩,⟨⟨⟨Z491,(R Z5225 u100 100),Z491,Z491⟩,⟨(R u29 Z1507 29),Z6616,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2513 113),Z3739⟩,⟨⟨Z776,(R Z5541 u127 127),Z776,Z776⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z7231 u108 108),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R Z2784 u120 120),Z4147⟩,⟨⟨Z1119,(R Z5806 u127 127),Z1119,Z1119⟩,⟨(R u109 Z2110 109),(R Z7477 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u45 (R u29 Z3121 29) 45),Z4519⟩,⟨⟨Z1368,Z6372,Z1368,Z1368⟩,⟨(R u109 Z2321 109),Z7676,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3531,(R (R Z5002 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z5010 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1389,Z6410,Z1389,Z1389⟩,⟨(R u109 Z2328 109),Z7691,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3542⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z5242,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨(R u93 Z1528 93),Z6654,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2518 113),Z3763⟩,⟨⟨Z784,Z5567,Z784,Z784⟩,⟨Z1821,(R Z7250 u108 108),Z1821,Z1821⟩,(R u56 Z2796 56),Z4156⟩,⟨⟨Z1131,(R Z5856 u127 127),Z1131,Z1131⟩,⟨Z2136,Z7501,Z2136,Z2136⟩,Z3158,Z4532⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5064,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1419,(R Z6468 u108 108),Z1419,Z1419⟩,⟨(R u109 Z2360 109),(R Z7748 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3591⟩,⟨⟨(R (R Z563 u67 67) u76 76),(R (R Z5276 u100 100) u127 127),(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨(R u29 Z1566 29),(R Z6952 u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2554 113),Z3866⟩,⟨⟨(R Z905 u20 20),(R Z5646 u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1937,(R Z7336 u108 108),Z1937,Z1937⟩,(R u56 Z2850 56),(R Z4215 u100 100)⟩,⟨⟨Z1196,Z6080,Z1196,Z1196⟩,⟨(R Z2186 u108 108),(R Z7532 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u64 (R u56 Z3278 56) 64),(R (R Z4588 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u39 Z316 39),(R Z5137 u127 127),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u29 Z1472 29),Z6534,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2398 45),(R Z7797 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3672⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5455,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1653 u80 80),Z7087,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2613 113),(R Z4055 u76 76)⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),(R Z5710 u100 100),(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨Z1973,(R Z7425 u80 80),Z1973,Z1973⟩,(R u124 Z2976 124),(R Z4332 u100 100)⟩,⟨⟨(R u84 Z1238 84),Z6200,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2238 u108 108),(R Z7598 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3451,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5173,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1494 93),Z6580,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2490 49),Z3716⟩,⟨⟨(R Z721 u80 80),(R Z5502 u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1735,Z7165,Z1735,Z1735⟩,(R u56 Z2750 56),(R Z4103 u76 76)⟩,⟨⟨(R u93 Z1077 93),Z5745,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z7451 u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u124 Z3035 124),Z4442⟩,⟨⟨Z1323,(R (R Z6324 u80 80) u108 108),Z1323,Z1323⟩,⟨(R u45 Z2300 45),Z7655,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3495,(R Z4961 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z5020 u76 76) u100 100) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1403,Z6428,Z1403,Z1403⟩,⟨(R u45 Z2332 45),Z7699,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3563⟩,⟨⟨Z518,(R Z5258 u100 100),Z518,Z518⟩,⟨(R u93 Z1532 93),Z6664,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2523 49),Z3793⟩,⟨⟨Z793,(R Z5597 u127 127),Z793,Z793⟩,⟨Z1829,(R Z7265 u108 108),Z1829,Z1829⟩,(R (R Z2835 u120 120) u127 127),Z4167⟩,⟨⟨Z1144,Z6030,Z1144,Z1144⟩,⟨Z2152,(R Z7505 u108 108),Z2152,Z2152⟩,(R Z3206 u128 128),Z4546⟩⟩,⟨⟨⟨Z247,Z5091,Z247,Z247⟩,⟨Z1440,Z6476,Z1440,Z1440⟩,⟨(R u109 Z2364 109),Z7754,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3614⟩,⟨⟨Z571,(R Z5302 u127 127),Z571,Z571⟩,⟨(R u93 Z1580 93),Z6987,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2558 113),Z3877⟩,⟨⟨(R u84 Z922 84),(R Z5662 u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1947,Z7390,Z1947,Z1947⟩,(R u64 (R u56 Z2858 56) 64),Z4227⟩,⟨⟨Z1200,Z6114,Z1200,Z1200⟩,⟨Z2198,Z7541,Z2198,Z2198⟩,Z3325,Z4615⟩⟩,⟨⟨⟨(R u72 Z329 72),Z5142,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1479 29),(R Z6542 u108 108),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2435,(R Z7818 u108 108),Z2435,Z2435⟩,Z3679⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5467 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z7111 u108 108),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z2628,(R Z4070 u76 76)⟩,⟨⟨(R u84 Z1028 84),(R (R Z5716 u100 100) u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u39 Z1983 39),(R Z7430 u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z2985 124),(R Z4367 u127 127)⟩,⟨⟨Z1254,Z6272,Z1254,Z1254⟩,⟨Z2244,Z7625,Z2244,Z2244⟩,Z3456,(R Z4904 u76 76)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5211,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1498 93),Z6588,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2506 113),Z3722⟩,⟨⟨Z746,Z5521,Z746,Z746⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z7191 u80 80),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,Z2770,Z4122⟩,⟨⟨Z1101,(R Z5756 u100 100),Z1101,Z1101⟩,⟨(R u56 Z2042 56),(R Z7457 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u124 Z3093 124),(R Z4467 u127 127)⟩,⟨⟨Z1349,(R Z6344 u80 80),Z1349,Z1349⟩,⟨(R u109 Z2314 109),(R Z7668 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3501,(R Z4974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5041 u76 76) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1408,Z6452,Z1408,Z1408⟩,⟨(R u45 Z2336 45),(R Z7712 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3569⟩,⟨⟨Z536,Z5263,Z536,Z536⟩,⟨(R u93 Z1536 93),(R Z6894 u108 108),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2528 49),Z3823⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5607 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1840 u4 4),Z7285,(R Z1840 u4 4),(R Z1840 u4 4)⟩,(R (R Z2839 u103 103) u127 127),Z4194⟩,⟨⟨Z1154,Z6054,Z1154,Z1154⟩,⟨Z2160,Z7514,Z2160,Z2160⟩,(R u64 Z3216 64),(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5104,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u124 Z1446 124),Z6486,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7769 u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3633⟩,⟨⟨Z578,(R Z5421 u100 100),Z578,Z578⟩,⟨(R u93 Z1591 93),(R Z7016 u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2586 49),Z3882⟩,⟨⟨(R Z958 u20 20),(R (R Z5671 u100 100) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1956,(R (R Z7404 u80 80) u108 108),Z1956,Z1956⟩,(R u49 Z2907 49),Z4235⟩,⟨⟨(R u56 Z1210 56),Z6130,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2211,(R Z7546 u108 108),Z2211,Z2211⟩,Z3337,Z4667⟩⟩,⟨⟨⟨(R u72 Z382 72),(R Z5150 u100 100),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1486 93),Z6550,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u64 Z2455 64),(R Z7825 u108 108),(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3684⟩,⟨⟨Z692,Z5474,Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7128,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2682 49),(R (R Z4083 u76 76) u100 100)⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),(R Z5724 u127 127),(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨(R u39 Z1996 39),(R (R Z7437 u80 80) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2999,Z4388⟩,⟨⟨(R u93 Z1287 93),(R Z6306 u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2255,Z7638,Z2255,Z2255⟩,Z3463,(R (R Z4920 u76 76) u127 127)⟩⟩,⟨⟨⟨Z472,Z5220,Z472,Z472⟩,⟨(R u29 Z1503 29),Z6606,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2510 113),Z3735⟩,⟨⟨(R Z772 u80 80),(R Z5532 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1765,(R Z7198 u80 80),Z1765,Z1765⟩,(R Z2781 u120 120),Z4136⟩,⟨⟨Z1114,(R (R Z5782 u100 100) u127 127),Z1114,Z1114⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R Z7470 u80 80) u108 108),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,(R u124 (R Z3102 u108 108) 124),(R Z4511 u127 127)⟩,⟨⟨Z1357,Z6366,Z1357,Z1357⟩,⟨(R u109 Z2318 109),Z7673,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3527,(R Z4986 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z5056 u76 76) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1412,Z6460,Z1412,Z1412⟩,⟨(R u109 Z2356 109),(R Z7734 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3581⟩,⟨⟨Z557,(R Z5270 u100 100),Z557,Z557⟩,⟨(R u29 Z1556 29),(R Z6942 u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2532 49),Z3855⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5620,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1906 109),(R (R Z7300 u80 80) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u64 (R u56 Z2845 56) 64),Z4203⟩,⟨⟨Z1170,Z6070,Z1170,Z1170⟩,⟨Z2182,Z7523,Z2182,Z2182⟩,(R u64 Z3268 64),(R Z4566 u100 100)⟩⟩,⟨⟨⟨(R u72 Z287 72),Z5121,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z6508 u108 108),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2394 45),Z7782,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3642⟩,⟨⟨(R Z587 u4 4),Z5443,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u64 Z1624 64),(R Z7072 u80 80),(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u49 Z2591 49),Z3886⟩,⟨⟨Z980,(R Z5697 u127 127),Z980,Z980⟩,⟨Z1966,(R (R Z7416 u80 80) u108 108),Z1966,Z1966⟩,Z2942,Z4314⟩,⟨⟨(R u72 Z1230 72),Z6150,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2234,(R Z7571 u108 108),Z2234,Z2234⟩,Z3378,Z4687⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),(R (R Z5156 u100 100) u127 127),(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨(R u93 Z1490 93),Z6572,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3710⟩,⟨⟨Z696,Z5489,Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7139,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2714 113),(R Z4095 u76 76)⟩,⟨⟨(R u29 Z1044 29),(R Z5737 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2003 39),(R (R Z7446 u80 80) u108 108),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u124 Z3028 124),Z4422⟩,⟨⟨Z1307,(R Z6316 u80 80),Z1307,Z1307⟩,⟨(R Z2268 u60 60),Z7647,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3470,(R (R Z4936 u76 76) u127 127)⟩⟩,⟨⟨⟨Z492,Z5230,Z492,Z492⟩,⟨(R u29 Z1508 29),(R Z6630 u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2514 113),Z3741⟩,⟨⟨Z778,(R Z5544 u100 100),Z778,Z778⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z7239,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R Z2786 u120 120),Z4148⟩,⟨⟨Z1120,(R Z5810 u127 127),Z1120,Z1120⟩,⟨(R u109 Z2115 109),(R Z7481 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u45 (R u29 Z3125 29) 45),Z4526⟩,⟨⟨Z1369,(R Z6374 u108 108),Z1369,Z1369⟩,⟨(R u109 Z2323 109),Z7678,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3533,(R Z5003 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5011 u76 76) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1396,Z6416,Z1396,Z1396⟩,⟨Z2329,Z7692,Z2329,Z2329⟩,Z3543⟩,⟨⟨(R Z510 u66 66),(R Z5246 u127 127),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u93 Z1529 93),Z6656,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2519 113),Z3767⟩,⟨⟨Z787,(R Z5576 u127 127),Z787,Z787⟩,⟨Z1823,Z7251,Z1823,Z1823⟩,(R u56 (R u39 Z2797 39) 56),Z4162⟩,⟨⟨Z1137,(R Z5862 u127 127),Z1137,Z1137⟩,⟨Z2144,Z7502,Z2144,Z2144⟩,(R u64 Z3169 64),Z4534⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5067,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1425,Z6470,Z1425,Z1425⟩,⟨(R u109 Z2361 109),(R Z7749 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3594⟩,⟨⟨Z566,Z5283,Z566,Z566⟩,⟨(R u29 Z1567 29),Z6971,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2555 113),Z3868⟩,⟨⟨(R Z906 u20 20),(R Z5652 u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1943,Z7349,Z1943,Z1943⟩,(R u64 (R u56 Z2851 56) 64),Z4219⟩,⟨⟨Z1197,Z6082,Z1197,Z1197⟩,⟨(R Z2188 u108 108),Z7533,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u64 (R u56 Z3279 56) 64),Z4595⟩⟩,⟨⟨⟨(R u39 Z319 39),(R Z5138 u100 100),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u29 Z1474 29),Z6536,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2409 109),(R Z7798 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3674⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5459,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1654 u128 128),(R Z7088 u108 108),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u113 Z2614 113),(R Z4056 u76 76)⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R Z5711 u100 100),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨Z1974,(R (R Z7427 u80 80) u108 108),Z1974,Z1974⟩,Z2979,Z4334⟩,⟨⟨(R u84 (R u72 Z1239 72) 84),Z6228,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R Z2239 u108 108),(R Z7605 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3452,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z5177 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1495 93),Z6582,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2492 49),Z3718⟩,⟨⟨Z722,(R Z5508 u127 127),Z722,Z722⟩,⟨Z1736,(R Z7173 u80 80),Z1736,Z1736⟩,Z2754,(R Z4115 u76 76)⟩,⟨⟨(R u93 Z1083 93),(R Z5746 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z2035 39),(R (R Z7454 u80 80) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R Z3051 u127 127),Z4446⟩,⟨⟨Z1328,(R Z6326 u80 80),Z1328,Z1328⟩,⟨(R u45 Z2308 45),Z7656,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3496,(R (R Z4965 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5024 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1405,Z6430,Z1405,Z1405⟩,⟨(R u45 Z2333 45),Z7700,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3564⟩,⟨⟨Z519,Z5259,Z519,Z519⟩,⟨(R u93 Z1533 93),Z6668,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2524 49),Z3794⟩,⟨⟨Z796,(R Z5598 u100 100),Z796,Z796⟩,⟨Z1830,Z7268,Z1830,Z1830⟩,(R (R Z2836 u103 103) u120 120),Z4171⟩,⟨⟨Z1145,(R Z6042 u80 80),Z1145,Z1145⟩,⟨Z2157,Z7506,Z2157,Z2157⟩,(R Z3207 u128 128),Z4547⟩⟩,⟨⟨⟨Z267,Z5093,Z267,Z267⟩,⟨(R u84 Z1441 84),Z6478,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2365 109),Z7755,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3615⟩,⟨⟨Z572,(R Z5306 u127 127),Z572,Z572⟩,⟨(R u93 Z1581 93),Z6992,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2575,Z3878⟩,⟨⟨(R Z934 u66 66),(R Z5663 u100 100),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1948,Z7392,Z1948,Z1948⟩,(R u56 Z2859 56),Z4230⟩,⟨⟨Z1201,Z6118,Z1201,Z1201⟩,⟨Z2199,Z7542,Z2199,Z2199⟩,Z3328,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u72 Z334 72),Z5143,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1483 29),(R Z6544 u108 108),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u64 Z2451 64),(R Z7819 u108 108),(R u64 Z2451 64),(R u64 Z2451 64)⟩,Z3680⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5468 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1658 u80 80) u128 128),Z7112,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R (R Z2652 u20 20) u60 60),(R Z4079 u76 76)⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z5718,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u39 Z1984 39),(R Z7432 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z2988 124),Z4380⟩,⟨⟨(R u29 Z1255 29),(R Z6294 u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2246,Z7633,Z2246,Z2246⟩,Z3458,(R Z4910 u76 76)⟩⟩,⟨⟨⟨Z455,(R Z5212 u100 100),Z455,Z455⟩,⟨(R u93 Z1499 93),Z6596,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2507 113),Z3724⟩,⟨⟨Z747,(R Z5522 u100 100),Z747,Z747⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z7192 u80 80),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,Z2777,Z4123⟩,⟨⟨Z1107,(R (R Z5773 u100 100) u127 127),Z1107,Z1107⟩,⟨(R u56 Z2044 56),(R Z7459 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128),Z4471⟩,⟨⟨Z1354,Z6350,Z1354,Z1354⟩,⟨(R u109 Z2315 109),(R Z7669 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3503,(R (R Z4978 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z5046 u76 76) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1409,Z6454,Z1409,Z1409⟩,⟨(R u45 Z2337 45),(R Z7713 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3572⟩,⟨⟨Z550,Z5266,Z550,Z550⟩,⟨Z1553,(R Z6932 u80 80),Z1553,Z1553⟩,(R u49 Z2529 49),Z3830⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5608 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7295 u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u56 Z2841 56),Z4196⟩,⟨⟨Z1155,Z6062,Z1155,Z1155⟩,⟨Z2161,(R Z7515 u108 108),Z2161,Z2161⟩,Z3237,(R Z4555 u100 100)⟩⟩,⟨⟨⟨(R u72 Z275 72),Z5110,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6488,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2385 45),(R Z7776 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3635⟩,⟨⟨Z581,Z5426,Z581,Z581⟩,⟨(R u93 Z1593 93),(R Z7017 u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2588 49),Z3883⟩,⟨⟨(R Z959 u20 20),Z5675,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1960,(R Z7406 u80 80),Z1960,Z1960⟩,(R u113 Z2921 113),Z4247⟩,⟨⟨(R u56 Z1216 56),Z6134,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2212,(R Z7547 u108 108),Z2212,Z2212⟩,Z3339,(R Z4670 u127 127)⟩⟩,⟨⟨⟨(R u72 (R u68 Z385 68) 72),(R Z5151 u100 100),(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨(R u93 Z1487 93),Z6554,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2457,Z7833,Z2457,Z2457⟩,Z3688⟩,⟨⟨Z693,Z5475,Z693,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7130 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2705,(R (R Z4084 u76 76) u100 100)⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),Z5732,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u39 Z1998 39),(R Z7440 u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z3018,Z4403⟩,⟨⟨(R u93 Z1292 93),(R Z6309 u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2257,Z7643,Z2257,Z2257⟩,Z3464,(R Z4926 u76 76)⟩⟩,⟨⟨⟨Z475,(R Z5221 u127 127),Z475,Z475⟩,⟨(R u29 Z1505 29),Z6608,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2511 113),Z3737⟩,⟨⟨(R Z773 u80 80),Z5537,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u39 Z1770 39),(R Z7200 u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R Z2782 u120 120),Z4138⟩,⟨⟨Z1117,(R (R Z5788 u100 100) u127 127),Z1117,Z1117⟩,⟨Z2083,(R (R Z7472 u80 80) u108 108),Z2083,Z2083⟩,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z4515 u100 100)⟩,⟨⟨Z1359,Z6368,Z1359,Z1359⟩,⟨(R u109 Z2319 109),Z7674,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3528,(R (R Z4990 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z5059,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1413,Z6462,Z1413,Z1413⟩,⟨(R u109 Z2357 109),Z7736,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3582⟩,⟨⟨(R (R Z559 u67 67) u76 76),(R Z5271 u100 100),(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨(R u29 Z1557 29),(R Z6944 u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2549 113),Z3856⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5624 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1920 u103 103),(R Z7303 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u56 Z2846 56),Z4207⟩,⟨⟨Z1172,(R Z6074 u108 108),Z1172,Z1172⟩,⟨(R Z2183 u108 108),(R Z7524 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u64 (R u56 Z3272 56) 64),(R Z4572 u100 100)⟩⟩,⟨⟨⟨(R u72 Z288 72),Z5122,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6512,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2395 45),Z7783,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3649⟩,⟨⟨Z588,Z5449,Z588,Z588⟩,⟨(R u64 Z1625 64),(R Z7073 u80 80),(R u64 Z1625 64),(R u64 Z1625 64)⟩,(R u113 Z2602 113),(R Z4050 u76 76)⟩,⟨⟨(R Z988 u67 67),(R Z5701 u127 127),(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1967,(R Z7419 u80 80),Z1967,Z1967⟩,Z2946,Z4316⟩,⟨⟨(R u84 Z1232 84),Z6154,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2235,(R Z7581 u108 108),Z2235,Z2235⟩,Z3427,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u72 (R u68 Z398 68) 72),Z5163,(R u72 (R u68 Z398 68) 72),(R u72 (R u68 Z398 68) 72)⟩,⟨(R u93 Z1491 93),(R Z6574 u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2485 u80 80) u128 128),Z3712⟩,⟨⟨(R Z718 u80 80),Z5492,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7152 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2734,(R Z4098 u76 76)⟩,⟨⟨(R u29 Z1050 29),Z5738,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2030,(R Z7447 u80 80),Z2030,Z2030⟩,(R u124 Z3029 124),Z4427⟩,⟨⟨Z1316,(R Z6318 u80 80),Z1316,Z1316⟩,⟨(R u45 Z2297 45),Z7648,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3488,(R Z4955 u76 76)⟩⟩,⟨⟨⟨Z504,(R Z5234 u127 127),Z504,Z504⟩,⟨(R u29 Z1509 29),(R Z6632 u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2515 113),Z3756⟩,⟨⟨Z780,(R Z5546 u100 100),Z780,Z780⟩,⟨(R (R Z1817 u67 67) u103 103),Z7242,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,Z2787,(R Z4150 u100 100)⟩,⟨⟨Z1121,(R Z5816 u127 127),Z1121,Z1121⟩,⟨(R u109 Z2116 109),(R Z7484 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u109 (R u93 Z3141 93) 109),Z4527⟩,⟨⟨Z1370,Z6382,Z1370,Z1370⟩,⟨(R u109 Z2324 109),Z7680,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3534,(R Z5005 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18334 ok18334)
