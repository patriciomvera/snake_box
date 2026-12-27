import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s28992 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 134702591025301) (lf 138550679928886) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 9298276018015710412876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16040943791) (lf 90165322481678) (lf 16040943791) (lf 16040943791))) (node (node (lf 1543675923) (lf 3441021) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 9150503881753393463326) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 972862741596012564) (lf 6510321741) (lf 6510321741)) (node (lf 66528440279127) (lf 8707908128071660404772) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 29139809902597) (lf 819747502097350696) (lf 29139809902597) (lf 29139809902597)) (node (lf 2105537) (lf 9371765739143089799212) (lf 2105537) (lf 2105537)) (node (lf 7047258181) (lf 1130522266879852612) (lf 7047258181) (lf 7047258181)) (node (lf 1007723) (lf 1153040265016705092) (lf 1007723) (lf 1007723))) (node (node (lf 11068532865973856059404) (lf 98966650126366) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 127556839325892) (lf 9298059833138968330294) (lf 127556839325892) (lf 127556839325892)) (node (lf 9150666052579048063144) (lf 90165322481672) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11437512780695877238806) (lf 139651399532616) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798001593970114710) (lf 16844423176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419363561) (lf 1062950677062189076) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 30238650327059) (lf 11678277678) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575917) (lf 8264916056523206393896) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 747687708499165220) (lf 15101321431) (lf 15101321431)) (node (lf 136905775440055) (lf 972868784883367974) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 30239724216359) (lf 878307492130979886) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369576645) (lf 9298167914032467279916) (lf 15369576645) (lf 15369576645)) (node (lf 16443547813) (lf 138004279394384) (lf 16443547813) (lf 16443547813)) (node (lf 9445872513899808129212) (lf 1062977062656868432) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11142328850567594852366) (lf 109962437656616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947140) (lf 9372080996614564446262) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722712141) (lf 130854232637448) (lf 62129722712141) (lf 62129722712141)) (lf 3359007))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 7010591510958326464662) (lf 136355548954736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930391) (lf 138003205521416) (lf 136904298930391) (lf 136904298930391)) (node (lf 16309182643) (lf 140747555340310) (lf 16309182643) (lf 16309182643))) (node (node (lf 5972877333) (lf 15033720928) (lf 5972877333) (lf 5972877333)) (node (lf 8523358271) (lf 9150449844055423057960) (lf 8523358271) (lf 8523358271)) (node (lf 17248821471) (lf 1130511269750145062) (lf 17248821471) (lf 17248821471)) (node (lf 66528440393817) (lf 1062957276547874884) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 57727112241189) (lf 1144019869408149568) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430036103) (lf 9298077843139431333934) (lf 14430036103) (lf 14430036103)) (node (lf 15638257863) (lf 1062977065811017832) (lf 15638257863) (lf 15638257863)) (node (lf 141304359002361) (lf 9076870070726705397868) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1417385) (lf 131952938975276) (lf 1417385) (lf 1417385)) (node (lf 62127843418185) (lf 9298167925027583557696) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307900154029) (lf 1044953867785797640) (lf 130307900154029) (lf 130307900154029)) (lf 3457321))) (node (node (node (lf 2751537157) (lf 3277173) (lf 2751537157) (lf 2751537157)) (node (lf 1116994424628740264) (lf 8264925058224903012382) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1827037) (lf 16844980236) (lf 1827037) (lf 1827037)) (node (lf 139104933028069) (lf 1062950678135930916) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 999903581552459926) (lf 864780749256523806) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 8265105207707556298792) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 118759605100632) (lf 1990885) (lf 1990885)) (node (lf 141303956283625) (lf 1071986466035187820) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1400875) (lf 1144026468625399884) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 8265042163909842763828) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 140754334695542) (lf 62129453998121) (lf 62129453998121)) (lf 141303956119745)) (node (node (lf 16308920467) (lf 105565196386356) (lf 16308920467) (lf 16308920467)) (node (lf 14564237461) (lf 9150666034429723279432) (lf 14564237461) (lf 14564237461)) (node (lf 1957999) (lf 101166210138124) (lf 1957999) (lf 1957999)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (node (lf 6936804533563976614036) (lf 117660629778496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215052822) (lf 9298167937122211463254) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372026984762366017710) (lf 17181376526) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564843) (lf 9150548917749667250206) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 140754333892628) (lf 15101305037) (lf 15101305037)) (node (lf 69826975162455) (lf 1153052357497307172) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274414894044026257412) (lf 1008898686447255592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 8855301941074556616748) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 1071964473856475204) (lf 7315693605) (lf 7315693605)) (node (lf 2056427) (lf 972886377069412422) (lf 2056427) (lf 2056427))) (node (node (lf 130303739125925) (lf 112160789856286) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181279307) (lf 9298077847537477845046) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052578913616040) (lf 101166210138120) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211529))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 101717107957911) (lf 136353133035596) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288983) (lf 90170355646472) (lf 6510288983) (lf 6510288983)) (node (lf 16175177961) (lf 9076861015148939018260) (lf 16175177961) (lf 16175177961))) (node (node (lf 118209782145171) (lf 12215148598) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 7084333443002902364200) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 90170356006948) (lf 17114587351) (lf 17114587351)) (node (lf 140204310323415) (lf 8560262118987189125158) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88859811120682653817520134) (lf 963865988708352046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369543813) (lf 8264952088618760306734) (lf 15369543813) (lf 15369543813)) (node (lf 7449944167) (lf 138005084799056) (lf 7449944167) (lf 7449944167)) (node (lf 14093884496544902398014) (lf 140753998102608) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 16040452263) (lf 131952670539816) (lf 16040452263) (lf 16040452263)) (node (lf 120960038027460) (lf 7896125303430559924288) (lf 120960038027460) (lf 120960038027460)) (node (lf 62129722662957) (lf 972885277557686280) (lf 62129722662957) (lf 62129722662957)) (lf 3490079))) (node (node (node (lf 4764803079) (lf 3195245) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651826838) (lf 139654620758136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885001) (lf 138004547862536) (lf 16711885001) (lf 16711885001)) (node (lf 68727597867061) (lf 1153049058022850582) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 153937533648916) (lf 16107044931) (lf 153937533648916) (lf 153937533648916)) (node (lf 4228243487) (lf 7896107275837910876200) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 1044926383417786406) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1693419988264583256) (lf 118759604551760) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1333122667058085924) (lf 963880277192015939) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 44535120453701) (lf 9150593962542034059310) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 140754334580840) (lf 16040911015) (lf 16040911015)) (lf 141304358969585)) (node (node (lf 1581225) (lf 98967723868206) (lf 1581225) (lf 1581225)) (node (lf 1513271052884082760) (lf 9372026958916594040896) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 139104396091565) (lf 1062977062656868360) (lf 139104396091565) (lf 139104396091565)) (lf 3359023))) (node (node (node (lf 13624500363) (lf 3277175) (lf 13624500363) (lf 13624500363)) (node (lf 499763) (lf 9371729702649489375262) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 17181925388) (lf 1810587) (lf 1810587)) (node (lf 136905641205941) (lf 891802891542118436) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1843393) (lf 963859941058854942) (lf 1843393) (lf 1843393)) (node (lf 175926223028284) (lf 9298167911833444024360) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990887) (lf 129754720993307) (lf 1990887) (lf 1990887)) (node (lf 136905641107641) (lf 140753461772398) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7181033515) (lf 1117010363385823299) (lf 7181033515) (lf 7181033515)) (node (lf 57730333810761) (lf 8265060178308352278580) (lf 57730333810761) (lf 57730333810761)) (node (lf 108807456308923179341512744) (lf 127550328242184) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 9482770506746634698944)) (node (node (lf 64324987412501) (lf 123157382692916) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443285653) (lf 9372062992111659581512) (lf 16443285653) (lf 16443285653)) (node (lf 69826572574767) (lf 17181376524) (lf 69826572574767) (lf 69826572574767)) (lf 3473729)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (node (lf 9002857884217955877012) (lf 138551351017536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 9372062999808240975958) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856913489) (lf 1044953867785797646) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147925139) (lf 3473791) (lf 12147925139) (lf 12147925139)) (node (lf 1466523) (lf 9298167906335885885470) (lf 1466523) (lf 1466523)) (node (lf 16980353229) (lf 972862741730230294) (lf 16980353229) (lf 16980353229)) (node (lf 113038991888536552793096246) (lf 101166210482214) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 125906229502117) (lf 783720904101576748) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 8265060173910305767468) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 138001997496390) (lf 15906709733) (lf 15906709733)) (node (lf 14020088513050675216444) (lf 8707836089169320017990) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 130304812884133) (lf 136350046027806) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925323) (lf 9150548930943806783542) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 1062940778772611080) (lf 16040960235) (lf 16040960235)) (lf 3178765))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 135802505339063) (lf 131955757547606) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288969) (lf 12349300744) (lf 6510288969) (lf 6510288969)) (node (lf 1990771) (lf 8707601875600417259542) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145159) (lf 13423108168) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 7084369471799921393704) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 1062939682415673380) (lf 17114587295) (lf 17114587295)) (node (lf 9372063017957968363734) (lf 1153049059096592422) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 127005875364007) (lf 963870386754863158) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027664485213765386246) (lf 9371765740242601426990) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986864231) (lf 17181925456) (lf 7986864231) (lf 7986864231)) (node (lf 141304358953151) (lf 8781713147352444665944) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11745468585) (lf 95669054717996) (lf 11745468585) (lf 11745468585)) (node (lf 16040681671) (lf 9298077853035035983936) (lf 16040681671) (lf 16040681671)) (node (lf 68726792429645) (lf 972886377069330440) (lf 68726792429645) (lf 68726792429645)) (lf 3227941))) (node (node (node (lf 2617434119) (lf 3375473) (lf 2617434119) (lf 2617434119)) (node (lf 136901614297269) (lf 9150341752166807830558) (lf 136901614297269) (lf 136901614297269)) (node (lf 1007709) (lf 138005084798984) (lf 1007709) (lf 1007709)) (node (lf 13724918087124272316468) (lf 828753601907441700) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1269907) (lf 16912449603) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 9298059825442386935848) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 1071947981182058534) (lf 827427) (lf 827427)) (node (lf 136905775554793) (lf 17181376592) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416524455) (lf 1117002671837872200) (lf 12416524455) (lf 12416524455)) (node (lf 48933703852103) (lf 7084369478396991160372) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266164902) (lf 1108015261108060268) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141304358904001)) (node (node (lf 1466419) (lf 112161863598126) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 9371864833728054919240) (lf 1728659) (lf 1728659)) (node (lf 130307497500845) (lf 140753326931976) (lf 130307497500845) (lf 130307497500845)) (lf 3391797))) (node (node (node (lf 1206988890263601156) (lf 3424633) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 516147) (lf 9371765731446508404766) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 138004279394318) (lf 1826971) (lf 1826971)) (node (lf 16980549813) (lf 1062939679261327396) (lf 16980549813) (lf 16980549813))) (node (node (lf 352291) (lf 1080953531370700830) (lf 352291) (lf 352291)) (node (lf 21475369020) (lf 9298275998224501112872) (lf 21475369020) (lf 21475369020)) (node (lf 1925315) (lf 138004682702958) (lf 1925315) (lf 1925315)) (node (lf 136904835801273) (lf 7969885260326791331908) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11745452171) (lf 1144031966183538774) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527527676485877828) (lf 8855446060660679245876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803301) (lf 118753161494536) (lf 136905372803301) (lf 136905372803301)) (lf 3187075)) (node (node (lf 11363716799950764785684) (lf 139650057355316) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1098997070428668052) (lf 9298122895628379537484) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 140203907735787) (lf 127550328799244) (lf 140203907735787) (lf 140203907735787)) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 65424633159703) (lf 123158724870216) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 9372081019704308629600) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1657386792662138960) (lf 140753326931982) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 2080563219) (lf 10603749406) (lf 2080563219) (lf 2080563219)) (node (lf 2056347) (lf 9372062969021915398174) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 1071941933532561430) (lf 6510338079) (lf 6510338079)) (node (lf 140204444672231) (lf 1098979475289178150) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8412490009117514285188) (lf 963864889196724268) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 8265105209906579554348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 1130533262130511942) (lf 16443613413) (lf 16443613413)) (node (lf 141304224653501) (lf 1044953867785797712) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 61026049810471) (lf 95668786282536) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 9371954895824997842998) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 12348686344) (lf 16040943787) (lf 16040943787)) (lf 3162383))) (node (node (node (lf 11074183301) (lf 3260771) (lf 11074183301) (lf 11074183301)) (node (lf 100617327796375) (lf 131956428636256) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 108862053597192) (lf 15101272279) (lf 15101272279)) (node (lf 16577896691) (lf 140749837615126) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870385950048390) (lf 13691805772) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 7379562412976084877352) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 140748495478820) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957162926262) (lf 1153055656166457382) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8486322021408760414342) (lf 963875884313002048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503794375) (lf 7896107279136445759534) (lf 15503794375) (lf 15503794375)) (node (lf 7986798631) (lf 1071975468972752984) (lf 7986798631) (lf 7986798631)) (node (lf 9445881521099734106302) (lf 9076870059731589120088) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1433769) (lf 109962706092076) (lf 1433769) (lf 1433769)) (node (lf 15973728458) (lf 9150548936441364922432) (lf 15973728458) (lf 15973728458)) (node (lf 139104396091627) (lf 118753162035208) (lf 139104396091627) (lf 139104396091627)) (lf 3211559))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 136901614280873) (lf 9297933719155262193694) (lf 136901614280873) (lf 136901614280873)) (node (lf 1007711) (lf 17181925384) (lf 1007711) (lf 1007711)) (node (lf 136905641320629) (lf 1153012775078117412) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10551960982613777399830) (lf 756694358199435294) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 8855355982071061905448) (lf 12819292319) (lf 12819292319)) (node (lf 942147) (lf 140754334040102) (lf 942147) (lf 942147)) (node (lf 141303956299961) (lf 140751985377368) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 15637749925) (lf 1080976071694614604) (lf 15637749925) (lf 15637749925)) (node (lf 48933166964745) (lf 9150449850652492824628) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500738633) (lf 1099009161364930670) (lf 66527500738633) (lf 66527500738633)) (lf 141304224751809)) (node (node (lf 12282405043) (lf 136351119769646) (lf 12282405043) (lf 12282405043)) (node (lf 16443449555) (lf 8855446071655795523656) (lf 16443449555) (lf 16443449555)) (node (lf 8855504637150434525356) (lf 747687700647411724) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3424567))) (node (node (node (lf 1215988393071165446) (lf 3219847) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 417819) (lf 8265006123018195828766) (lf 417819) (lf 417819)) (node (lf 2056395) (lf 747682760227078164) (lf 2056395) (lf 2056395)) (node (lf 66528440377431) (lf 140748494864420) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1400995) (lf 1144001175226966046) (lf 1400995) (lf 1400995)) (node (lf 1581245) (lf 8264952087519248678956) (lf 1581245) (lf 1581245)) (node (lf 8929278100447367282850) (lf 17181376635) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9187586568371679461560) (lf 140750642348100) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 59926403915789) (lf 1144046259834699888) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906183) (lf 8855301946572114755638) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803273) (lf 972859988789870600) (lf 136905372803273) (lf 136905372803273)) (lf 3293443)) (node (node (lf 103916265447589) (lf 117659958689846) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 9371954907919625748556) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114734831) (lf 140751984590860) (lf 17114734831) (lf 17114734831)) (lf 3293509))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 90119) (lf 90119)) (node (lf 103915996881045) (lf 139650191573046) (lf 103915996881045) (lf 103915996881045)) (node (lf 103366625961301253300994070) (lf 9372062994310682837068) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114718439) (lf 1044925280483049486) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (node (lf 1548443) (lf 9298077834343338311710) (lf 1548443) (lf 1548443)) (node (lf 8389402717) (lf 1044920335634071572) (lf 8389402717) (lf 8389402717)) (node (lf 66528440148023) (lf 1153049058962374692) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 55528894341157) (lf 864783498371137576) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 7379562415175108132908) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1130531062973005892) (lf 7047258149) (lf 7047258149)) (node (lf 2072827) (lf 1153049061109858372) (lf 2072827) (lf 2072827))) (node (node (lf 11068532865973856010252) (lf 100066161770526) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 127557845983430) (lf 9371846809433940754486) (lf 127557845983430) (lf 127557845983430)) (node (lf 8855486620552901755048) (lf 972867685371379720) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3547567))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 11437512784544503480342) (lf 117661435084876) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777753) (lf 16844439560) (lf 1777753) (lf 1777753)) (node (lf 16175194345) (lf 1071957876316946452) (lf 16175194345) (lf 16175194345))) (node (node (lf 47832447049751) (lf 12080021539) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389140541) (lf 8855211866882985787432) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 1130494776941264932) (lf 1843423) (lf 1843423)) (node (lf 136905775308983) (lf 1044926379995037734) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 56628540203047) (lf 900815593925050414) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495621) (lf 9371954890327439704108) (lf 13490495621) (lf 13490495621)) (node (lf 15369543845) (lf 129752774836304) (lf 15369543845) (lf 15369543845)) (node (lf 9335178535360133824700) (lf 140753058463824) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745452199) (lf 112161460944936) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871749) (lf 7527172407557188288576) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722712109) (lf 17181376520) (lf 62129722712109) (lf 62129722712109)) (lf 3408159))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1006706695) (lf 1006706695)) (node (lf 9076653869361651925158) (lf 138554572243056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043081) (lf 127553751547912) (lf 136903762043081) (lf 136903762043081)) (node (lf 9224480056519836713138) (lf 8560262110191096102934) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5972877321) (lf 15033172035) (lf 5972877321) (lf 5972877321)) (node (lf 4228309039) (lf 9298023796645367906344) (lf 4228309039) (lf 4228309039)) (node (lf 15101305049) (lf 137999850012710) (lf 15101305049) (lf 15101305049)) (node (lf 66528440295513) (lf 140750643200068) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 57727112241161) (lf 1144021520621748288) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 9371864819434403758126) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 1130533264412213352) (lf 15638257831) (lf 15638257831)) (node (lf 141304359002353) (lf 9076897092324469669996) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 16174653609) (lf 136350985551916) (lf 16174653609) (lf 16174653609)) (node (lf 62128917192781) (lf 9371954901322555981888) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091621) (lf 1062968266563715080) (lf 139104396091621) (lf 139104396091621)) (lf 3375405))) (node (node (node (lf 4899282953) (lf 3309941) (lf 4899282953) (lf 4899282953)) (node (lf 1116998273120780456) (lf 8855220868584682405918) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1810643) (lf 129752774836236) (lf 1810643) (lf 1810643)) (node (lf 16980582645) (lf 140749837729828) (lf 16980582645) (lf 16980582645))) (node (node (lf 1581215) (lf 878307491057238046) (lf 1581215) (lf 1581215)) (node (lf 9371810785588483047582) (lf 9150548923247225389096) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876163) (lf 138003206307928) (lf 1876163) (lf 1876163)) (node (lf 141303956283577) (lf 1099008063799459948) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3154485291) (lf 1008923975214694486) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 8855337974269622157364) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500509225) (lf 90162369495048) (lf 66527500509225) (lf 66527500509225)) (lf 9482770506747171700960)) (node (node (lf 8929043885775664726162) (lf 109963242962996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443449493) (lf 9298239987019668127816) (lf 16443449493) (lf 16443449493)) (node (lf 69826572574827) (lf 140748628738060) (lf 69826572574827) (lf 69826572574827)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3539273) (lf 1138821) (lf 1138821)) (node (lf 9002857885867424759972) (lf 123158187999296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 9371954913417183887446) (lf 135804250415303) (lf 135804250415303)) (node (lf 1974385) (lf 140750642249742) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 1564827) (lf 9371909846634584522782) (lf 1564827) (lf 1564827)) (node (lf 16980386013) (lf 101165472858134) (lf 16980386013) (lf 16980386013)) (node (lf 69826975162423) (lf 1153055656032239652) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 99517145063557) (lf 1080956280485314600) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 7527172396562072010796) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1130537660042870852) (lf 7852564549) (lf 7852564549)) (node (lf 2072701) (lf 1044943972181082182) (lf 2072701) (lf 2072701))) (node (node (lf 12684992677) (lf 117658348077086) (lf 12684992677) (lf 12684992677)) (node (lf 1679563) (lf 9371864823832450269238) (lf 1679563) (lf 1679563)) (node (lf 1925227) (lf 91264834125832) (lf 1925227) (lf 1925227)) (lf 3227913))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669491) (lf 138552156323916) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426882121) (lf 137999715434504) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248952557) (lf 1153051256911921172) (lf 17248952557) (lf 17248952557))) (node (node (lf 100615985488007) (lf 12214362166) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559221) (lf 8264925063722461151272) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 137999715794980) (lf 14967038111) (lf 14967038111)) (node (lf 140204310323383) (lf 8781623047872106397734) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88859811120685952352403462) (lf 1144009973803499566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 7379517380278345973806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 138005219033168) (lf 7986815079) (lf 7986815079)) (node (lf 14093884496544365527102) (lf 8707908156658962727000) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 16040583343) (lf 136350717116456) (lf 16040583343) (lf 16040583343)) (node (lf 129757137707210) (lf 8265060184905422045248) (lf 129757137707210) (lf 129757137707210)) (node (lf 68727060930637) (lf 1044942872669356040) (lf 68727060930637) (lf 68727060930637)) (lf 3522847))) (node (node (node (lf 1543626759) (lf 3244397) (lf 1543626759) (lf 1543626759)) (node (lf 9076653868811560468630) (lf 139654889193596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570696) (lf 130852286480392) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727329300533) (lf 9003074039953478221846) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 153937533648904) (lf 16644333688) (lf 153937533648904) (lf 153937533648904)) (node (lf 8523341871) (lf 8265042157312772997160) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 1130531060959739942) (lf 843877) (lf 843877)) (node (lf 13872496543863466164312) (lf 127555697705040) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1333122667058085896) (lf 963880284506996808) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 48933166964805) (lf 9298167915131978907694) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 1071986464089030764) (lf 16577781959) (lf 16577781959)) (lf 141304358969569)) (node (node (lf 1974441) (lf 100067235512366) (lf 1974441) (lf 1974441)) (node (lf 1728595) (lf 9298276011418640646208) (lf 1728595) (lf 1728595)) (node (lf 132507057627309) (lf 1071984262045827080) (lf 132507057627309) (lf 132507057627309)) (lf 3408175))) (node (node (node (lf 111062084173963) (lf 3309943) (lf 111062084173963) (lf 111062084173963)) (node (lf 499755) (lf 7084360459103108497438) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 137999849668622) (lf 1827027) (lf 1827027)) (node (lf 16712114357) (lf 1153030367264423972) (lf 16712114357) (lf 16712114357))) (node (node (lf 15033958558) (lf 963857187447791646) (lf 15033958558) (lf 15033958558)) (node (lf 175926223028284) (lf 9371954888128416448552) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892547) (lf 129754721378412) (lf 1892547) (lf 1892547)) (node (lf 141303956185305) (lf 140753864425588) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11745468587) (lf 1117010368419266646) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 8855355988668131672116) (lf 48933703852041) (lf 48933703852041)) (node (lf 108807751456828358694338600) (lf 17179967496) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 9482770504547611443392)) (node (node (lf 64324987297813) (lf 131953475846196) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854691524) (lf 9372081006510169096264) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 69826438324271) (lf 972885277557686284) (lf 69826438324271) (lf 69826438324271)) (lf 3506497)))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 1138823) (lf 1138823)) (node (lf 9002857885867424645268) (lf 139650862661696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164759) (lf 9150666047623862812768) (lf 135804116164759) (lf 135804116164759)) (node (lf 62129722695761) (lf 1071975465952673806) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12147925125) (lf 3506559) (lf 12147925125) (lf 12147925125)) (node (lf 2056371) (lf 9371954882630858309662) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 1044920335768289302) (lf 1826911) (lf 1826911)) (node (lf 140204444672243) (lf 972878685722574886) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 125905692565637) (lf 810742501865848876) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 9150503889449974857772) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1130522267014070342) (lf 16443580645) (lf 16443580645)) (node (lf 14020088513050138345532) (lf 8781623065464292442182) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1062952877763674276) (lf 138549069316126) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663115) (lf 9371909859828724056118) (lf 1663115) (lf 1663115)) (node (lf 15906726091) (lf 140748628738056) (lf 15906726091) (lf 15906726091)) (lf 3195149))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 101717107859607) (lf 136353804124246) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967257) (lf 16845832200) (lf 8120967257) (lf 8120967257)) (node (lf 7986913395) (lf 828753600967917590) (lf 7986913395) (lf 7986913395))) (node (node (lf 819742003734659206) (lf 13422362691) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091061) (lf 7379517376979811090472) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 1071946881670430756) (lf 1843297) (lf 1843297)) (node (lf 9372063017957968363702) (lf 9076861025044543668262) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 6715398561535624495238) (lf 963877534855512118) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736542807803314182) (lf 7527136368864564609070) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 1044953871208480856) (lf 7449927751) (lf 7449927751)) (node (lf 141304358887615) (lf 9076861052532334362712) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12953444525) (lf 98967589650476) (lf 12953444525) (lf 12953444525)) (node (lf 130856783528134) (lf 9371864829330008408128) (lf 130856783528134) (lf 130856783528134)) (node (lf 68726792233005) (lf 1044943972181000200) (lf 68726792233005) (lf 68726792233005)) (lf 3260709))) (node (node (node (lf 4764917767) (lf 3408241) (lf 4764917767) (lf 4764917767)) (node (lf 136902151184567) (lf 7527046288075924013086) (lf 136902151184567) (lf 136902151184567)) (node (lf 761883) (lf 135250333057032) (lf 761883) (lf 761883)) (node (lf 13724936103172250566708) (lf 747687703466000420) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1269899) (lf 17046986878) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 9371846801737359360040) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 1130537658029604902) (lf 843843) (lf 843843)) (node (lf 136905775554777) (lf 1044953873154637912) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15637749927) (lf 1135017068199903304) (lf 15637749927) (lf 15637749927)) (node (lf 57729796874311) (lf 8855256909476329340980) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1130538762238869612) (lf 1908841) (lf 1908841)) (lf 141304358772929)) (node (node (lf 3691421747) (lf 117659421818926) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 8265105225299742343240) (lf 16309215443) (lf 16309215443)) (node (lf 139104127393965) (lf 140753461166088) (lf 139104127393965) (lf 139104127393965)) (lf 3424565))) (node (node (node (lf 1207006482449645572) (lf 3449251) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 516123) (lf 7379562407478526738462) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 129752774836238) (lf 1728715) (lf 1728715)) (node (lf 16443547829) (lf 1071946878650286116) (lf 16443547829) (lf 16443547829))) (node (node (lf 417827) (lf 1080950779504255006) (lf 417827) (lf 417827)) (node (lf 12953575609) (lf 9372062974519473537064) (lf 12953575609) (lf 12953575609)) (node (lf 1925283) (lf 138005085356148) (lf 1925283) (lf 1925283)) (node (lf 9445854497302812360920) (lf 8560181070686570725444) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15772016811) (lf 1135030262339436640) (lf 15772016811) (lf 15772016811)) (node (lf 99135754527527676485877768) (lf 9298167918430513791028) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899593) (lf 127550328258568) (lf 136904835899593) (lf 136904835899593)) (lf 3195139)) (node (node (lf 101716973740197) (lf 105565330604086) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269451923604) (lf 8855446073854818779212) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16175194347) (lf 17180524556) (lf 16175194347) (lf 16175194347)) (lf 3195205)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 11437260579116744491030) (lf 131954818023496) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076798002144061571222) (lf 9372063014101892137072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1657386792527921232) (lf 8707538824106122330132) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3691241495) (lf 13087522846) (lf 3691241495) (lf 3691241495)) (node (lf 9224227824150015983770) (lf 6420241649148895789096) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 1098963531296833558) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672215) (lf 140749837746214) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8412526037914533249156) (lf 1080958479508570156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 8855401020266358947884) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 140750776918086) (lf 15906676933) (lf 15906676933)) (node (lf 9445872513900345131228) (lf 1062968266563715152) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 34637770711055) (lf 98967321215016) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132727140365) (lf 9150666024534118629430) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224444023324234301610) (lf 118759604551688) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211535))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 135801968418967) (lf 136354475212896) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564384969) (lf 138001997414408) (lf 14564384969) (lf 14564384969)) (node (lf 16443662515) (lf 7969876227838769135638) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870386419851398) (lf 14362632278) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592311) (lf 7527136365566029725736) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 140754334023716) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9372058511608756486326) (lf 1153056755678101542) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8486322024707295297670) (lf 1008911880586788928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512007) (lf 8265042160611307880494) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 1130538760896692312) (lf 6912794663) (lf 6912794663)) (node (lf 9445881521099733975230) (lf 1153052360986968152) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1581231) (lf 112161729380396) (lf 1581231) (lf 1581231)) (node (lf 15973728454) (lf 9298122889031309770816) (lf 15973728454) (lf 15973728454)) (node (lf 132507057873069) (lf 127550328799240) (lf 132507057873069) (lf 132507057873069)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3539313) (lf 13356032135) (lf 13356032135)) (node (lf 864792845495992488) (lf 9371720695450234617886) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778267) (lf 12349300748) (lf 778267) (lf 778267)) (node (lf 16980549875) (lf 101166076264484) (lf 16980549875) (lf 16980549875))) (node (node (lf 10551960982613777399822) (lf 783715955963707422) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325175) (lf 9150503887250951602216) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 138001864130628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775456473) (lf 1062977067757174888) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 128105521160357) (lf 1117004870861127756) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 9298023803242437673012) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139051561) (lf 1108016360619688046) (lf 57731139051561) (lf 57731139051561)) (lf 141304224686305)) (node (node (lf 12148170899) (lf 138550143057966) (lf 12148170899) (lf 12148170899)) (node (lf 16443400389) (lf 9150593976835685220424) (lf 16443400389) (lf 16443400389)) (node (lf 9298240007368015970476) (lf 90165322481676) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3522871))) (node (node (node (lf 1215997189164187654) (lf 3375485) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 94905178124558540946620442) (lf 9150449838557864919070) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 101165472841748) (lf 1663131) (lf 1663131)) (node (lf 66528440377399) (lf 8560262117887677497380) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1466531) (lf 1144021518340046878) (lf 1466531) (lf 1466531)) (node (lf 1581241) (lf 9297969755648862617644) (lf 1581241) (lf 1581241)) (node (lf 1876069) (lf 17181925560) (lf 1876069) (lf 1876069)) (node (lf 9445854496202495295672) (lf 8560262135479863541828) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11068316684945203691532) (lf 92369580261406) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906181) (lf 9150449851752004452406) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803241) (lf 1062931982679457800) (lf 136905372803241) (lf 136905372803241)) (lf 3318163)) (node (node (lf 103916265447573) (lf 123157516910646) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 9150666036628746534988) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203907735727) (lf 1108015258624950284) (lf 140203907735727) (lf 140203907735727)) (lf 3342661))))) (node (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 134702859460773) (lf 109964048269376) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151126) (lf 9372081008709192351820) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16040911023) (lf 140748494503950) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (node (lf 2056381) (lf 9371864810638310735902) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 1062934734143586324) (lf 8389369933) (lf 8389369933)) (node (lf 69826975260759) (lf 9076861023945032040484) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274378863047984037892) (lf 900812295390167080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 7527136367765052981292) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1062957274601717828) (lf 7852630117) (lf 7852630117)) (node (lf 2089211) (lf 9076861041537218084932) (lf 2089211) (lf 2089211))) (node (node (lf 11611234469) (lf 105563719991326) (lf 11611234469) (lf 11611234469)) (node (lf 127557845983428) (lf 8265060179407863906358) (lf 127557845983428) (lf 127557845983428)) (node (lf 9150634525732254580904) (lf 1062939679260966920) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3383707))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 93696104730988573316399126) (lf 123158993305676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348809) (lf 85222083428360) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248952559) (lf 140749837598740) (lf 17248952559) (lf 17248952559))) (node (node (lf 100615985488019) (lf 12080930868) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 9150359772062875484200) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 101166076878884) (lf 17114603743) (lf 17114603743)) (node (lf 140204310421719) (lf 1071947978161913894) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88858040197222780681601030) (lf 900827139535339566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369609413) (lf 9372026947921477763116) (lf 15369609413) (lf 15369609413)) (node (lf 9003074085041038983332) (lf 138004547862608) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 2089087) (lf 1108015258624950352) (lf 2089087) (lf 2089087))) (node (node (lf 16040452267) (lf 117659019165736) (lf 16040452267) (lf 16040452267)) (node (lf 130306960629957) (lf 8265042170506912530496) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478797) (lf 891820483057057800) (lf 68726792478797) (lf 68726792478797)) (lf 3440927))) (node (node (node (lf 1543577607) (lf 3342697) (lf 1543577607) (lf 1543577607)) (node (lf 9076653869361651925142) (lf 139654083887216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 138004279394312) (lf 15101272265) (lf 15101272265)) (node (lf 2007157) (lf 8707836062781040951318) (lf 2007157) (lf 2007157))) (node (node (lf 5972860937) (lf 15033983072) (lf 5972860937) (lf 5972860937)) (node (lf 4228309023) (lf 9371810772940340330536) (lf 4228309023) (lf 4228309023)) (node (lf 17248821469) (lf 972868789379727398) (lf 17248821469) (lf 17248821469)) (node (lf 66528306077785) (lf 1044943977549987910) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 57727112224777) (lf 918844288233209928) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 8265105211006091182126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 1130538761970434152) (lf 16577847527) (lf 16577847527)) (node (lf 141304359002337) (lf 1153056760375722092) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1581229) (lf 138550008840236) (lf 1581229) (lf 1581229)) (node (lf 62128917192777) (lf 9150666030031676768320) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823917) (lf 1071975465952673800) (lf 132507057823917) (lf 132507057823917)) (lf 3391789))) (node (node (node (lf 9740205152082650513412) (lf 3162487) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1116998273120764072) (lf 9150368773764572102686) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1810635) (lf 138004547862540) (lf 1810635) (lf 1810635)) (node (lf 139104933028021) (lf 882795692287361060) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1843359) (lf 900827138461597726) (lf 1843359) (lf 1843359)) (node (lf 1581121) (lf 8855446054063609479208) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 127555698122856) (lf 1876131) (lf 1876131)) (node (lf 136905641238745) (lf 1108015263054217324) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3020251147) (lf 1080981569252753494) (lf 3020251147) (lf 3020251147)) (node (lf 48933166948361) (lf 9150485879449511854132) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751488355205487820872) (lf 5368807432) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 9482770506747171700928)) (node (node (lf 1482805) (lf 112162266251316) (lf 1482805) (lf 1482805)) (node (lf 16443482309) (lf 9372026963314640552008) (lf 16443482309) (lf 16443482309)) (node (lf 62129856929839) (lf 127555697704972) (lf 62129856929839) (lf 62129856929839)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 9002857885867424759956) (lf 131954281152576) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 9150666042126304673878) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129856946281) (lf 118753162035214) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3556941843) (lf 3408255) (lf 3556941843) (lf 3556941843)) (node (lf 2056383) (lf 8855446048566051340318) (lf 2056383) (lf 2056383)) (node (lf 1810637) (lf 138001058545686) (lf 1810637) (lf 1810637)) (node (lf 69826975031351) (lf 1153056755543883812) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125906229469349) (lf 1134999476013858856) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 7896107278036934131756) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1130538759554515012) (lf 7852564517) (lf 7852564517)) (node (lf 14020088513050675347548) (lf 140750776565830) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15906218149) (lf 123155906297886) (lf 15906218149) (lf 15906218149)) (node (lf 15772262603) (lf 8265105215404137693238) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 972868784883023880) (lf 7449976939) (lf 7449976939)) (lf 3293449))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 105015777091751) (lf 139651667968076) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401673) (lf 91269867290632) (lf 5973401673) (lf 5973401673)) (node (lf 17248952553) (lf 828752501456273430) (lf 17248952553) (lf 17248952553))) (node (node (lf 118208171532423) (lf 12886237248) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 7084360464600666636328) (lf 12953559213) (lf 12953559213)) (node (lf 2089183) (lf 1044925283906158628) (lf 2089183) (lf 2089183)) (node (lf 140204310192311) (lf 1153040263003439142) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100617059377319) (lf 963869287243235380) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 7896026214343152943150) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 17180524571) (lf 7047274567) (lf 7047274567)) (node (lf 115457101795695841518534718) (lf 8781695132953935151192) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 131403384971431) (lf 138549740404776) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097464516) (lf 8855355995265201438784) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930605) (lf 140750642249736) (lf 68727060930605) (lf 68727060930605)) (lf 3178789))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 106115288719541) (lf 7084306415907579953182) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 138004682096648) (lf 778333) (lf 778333)) (node (lf 13724936103172250681444) (lf 9076861016248450646038) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 253979) (lf 16643981379) (lf 253979) (lf 253979)) (node (lf 8523341855) (lf 8855337967672552390696) (lf 8523341855) (lf 8523341855)) (node (lf 942181) (lf 1062940781927301158) (lf 942181) (lf 942181)) (node (lf 1693419988264484952) (lf 129754720993360) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1333122667058069512) (lf 1080973872671359048) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 57729259987013) (lf 9371954891426951331886) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1130534364192292972) (lf 16577781927) (lf 16577781927)) (lf 141304358969537)) (node (node (lf 1974465) (lf 105564793733166) (lf 1974465) (lf 1974465)) (node (lf 1761491) (lf 9372062987713613070400) (lf 1761491) (lf 1761491)) (node (lf 139104127590605) (lf 140753058463752) (lf 139104127590605) (lf 139104127590605)) (lf 3457327))) (node (node (node (lf 42334217674763) (lf 3342711) (lf 42334217674763) (lf 42334217674763)) (node (lf 499739) (lf 8264952079822667284510) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 12349300750) (lf 1827019) (lf 1827019)) (node (lf 16980549861) (lf 972867685371740196) (lf 16980549861) (lf 16980549861))) (node (node (lf 303139) (lf 1008895937332641822) (lf 303139) (lf 303139)) (node (lf 175926223028284) (lf 9150666016837537234984) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892515) (lf 138004548485228) (lf 1892515) (lf 1892515)) (node (lf 141303956185273) (lf 140753998643318) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11611234443) (lf 1144031964036055126) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 8265105214304626065460) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803303) (lf 90162369511432) (lf 136905372803303) (lf 136905372803303)) (lf 9482761497348356702400)) (node (node (lf 11363464594523139899412) (lf 136351522422836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 990910679371776148) (lf 8265105227498765598796) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 69826438291503) (lf 140750642249740) (lf 69826438291503) (lf 69826438291503)) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 1499191) (lf 112163608428616) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 9298240000213807661152) (lf 135804116066455) (lf 135804116066455)) (node (lf 1657386792662171752) (lf 140751984590862) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 98966046916740) (lf 3539327) (lf 98966046916740) (lf 98966046916740)) (node (lf 1400987) (lf 9150666011339979096094) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 1062934734277804054) (lf 6510338135) (lf 6510338135)) (node (lf 136905775538391) (lf 1044936279760633894) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 6641602578041397330052) (lf 900814494413422636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940561512800755778) (lf 9298077842039919706156) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638241477) (lf 1130531063107223622) (lf 15638241477) (lf 15638241477)) (node (lf 141304224719085) (lf 1153040265150922822) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1433647) (lf 139648580960286) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9150593966940080570422) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 107764488110088) (lf 15906726059) (lf 15906726059)) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 135802102669479) (lf 138552827412566) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 107762541953032) (lf 8120901705) (lf 8120901705)) (node (lf 7852679219) (lf 8707610882799672016918) (lf 7852679219) (lf 7852679219))) (node (node (lf 963857191810515078) (lf 13691543628) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091053) (lf 8264961092519480180776) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 1130537657895387172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968232630) (lf 1153051258119880742) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8486322024707362447522) (lf 900825489529700416) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 8265006131814288850990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 1130531064315183192) (lf 7449927719) (lf 7449927719)) (node (lf 141304358756543) (lf 1153051261475323992) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1433773) (lf 100067101294636) (lf 1433773) (lf 1433773)) (node (lf 14899822790) (lf 8265105220901695832128) (lf 14899822790) (lf 14899822790)) (node (lf 110016382146554406048989228) (lf 1062958370958917640) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3309861))) (node (node (node (lf 4765048839) (lf 3441009) (lf 4765048839) (lf 4765048839)) (node (lf 136901614297257) (lf 8264916051025648255006) (lf 136901614297257) (lf 136901614297257)) (node (lf 778323) (lf 138005219033096) (lf 778323) (lf 778323)) (node (lf 139104933028083) (lf 7969741127546529169444) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1302559) (lf 17046683715) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 7896125290236420390952) (lf 17114341567) (lf 17114341567)) (node (lf 942187) (lf 1130538757541249062) (lf 942187) (lf 942187)) (node (lf 136905775554745) (lf 1062968271664152664) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 128105521160359) (lf 1144024269602144328) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453641) (lf 8265006135112823734324) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454227529) (lf 140753327317100) (lf 62129454227529) (lf 62129454227529)) (lf 141304224751857)) (node (node (lf 3557187603) (lf 123156980039726) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 8855401035659521736776) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167116) (lf 140753998102536) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359031))) (node (node (node (lf 9887797121270128132100) (lf 3539321) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1007679) (lf 7527136360068471586846) (lf 1007679) (lf 1007679)) (node (lf 2056403) (lf 17181925390) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618513076) (lf 1098968476817162276) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1351843) (lf 1116979577060089886) (lf 1351843) (lf 1351843)) (node (lf 17248559295) (lf 8264925065921484406828) (lf 17248559295) (lf 17248559295)) (node (lf 1990851) (lf 138005219573878) (lf 1990851) (lf 1990851)) (node (lf 9445854497302812360888) (lf 972885277557784644) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8633859947400709554314) (lf 1144037461594194016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125765) (lf 9371954894725486215220) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835899561) (lf 17179983880) (lf 136904835899561) (lf 136904835899561)) (lf 3219847)) (node (node (lf 101716973740181) (lf 109963377180726) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854576788) (lf 9150593979034708475980) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 140203907735783) (lf 1062968266563715084) (lf 140203907735783) (lf 140203907735783)) (lf 3227973)))) (node (node (node (node (lf 1335443) (lf 3539287) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503578662) (lf 136352864600136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076770979996205891734) (lf 9372081028500401651824) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507192107241) (lf 738671708118220820) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838725143) (lf 11275624488) (lf 5838725143) (lf 5838725143)) (node (lf 1548349) (lf 7084324435803647606824) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 1107970730551590934) (lf 6376054815) (lf 6376054815)) (node (lf 140204444672183) (lf 1153029267886997542) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8412526040113556504708) (lf 1135001675037114412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758963909) (lf 9150548925446248644652) (lf 13758963909) (lf 13758963909)) (node (lf 15906676901) (lf 140754334302278) (lf 15906676901) (lf 15906676901)) (node (lf 9445872513900345131196) (lf 1071975465952673872) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 61026049777679) (lf 100066832859176) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 9372026953419035902006) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 127555697704968) (lf 1941613) (lf 1941613)) (lf 3244303))) (node (node (node (lf 13221798021) (lf 3342691) (lf 13221798021) (lf 13221798021)) (node (lf 105015642742935) (lf 138553498501216) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885015) (lf 16844980232) (lf 16711885015) (lf 16711885015)) (node (lf 16577880275) (lf 7969885235038023893014) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551422750854) (lf 14362001475) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592303) (lf 7896071247040891846696) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401323098192) (lf 101166211096614) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2039929) (lf 891820490707484740) (lf 2039929) (lf 2039929))) (node (node (lf 1384489) (lf 1080969474624847936) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 8265060175009817395246) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 140751984877656) (lf 16040927463) (lf 16040927463)) (node (lf 9445881521099197104318) (lf 9076861061328427384936) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 16174817455) (lf 117659287601196) (lf 16174817455) (lf 16174817455)) (node (lf 130856783528134) (lf 9371909865326282195008) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104127639757) (lf 129749620490248) (lf 139104127639757) (lf 139104127639757)) (lf 3309863))) (node (node (node (lf 108862792450183) (lf 3178869) (lf 108862792450183) (lf 108862792450183)) (node (lf 9150449853405433594024) (lf 7379481342685233922078) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 680011) (lf 16845832204) (lf 680011) (lf 680011)) (node (lf 139104664576181) (lf 972878685588357156) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12819095703) (lf 878297595452440606) (lf 12819095703) (lf 12819095703)) (node (lf 12819226783) (lf 9298077839840896450600) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 138001998348358) (lf 1892581) (lf 1892581)) (node (lf 136905775456441) (lf 1071984267011932264) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15637881001) (lf 1135019267223158860) (lf 15637881001) (lf 15637881001)) (node (lf 48933703852101) (lf 9371810779537410097204) (lf 48933703852101) (lf 48933703852101)) (node (lf 66528037642313) (lf 140754334629998) (lf 66528037642313) (lf 66528037642313)) (lf 141304224686273)) (node (node (lf 16308936883) (lf 139649654702126) (lf 16308936883) (lf 16308936883)) (node (lf 14161584277) (lf 9298167929425630068808) (lf 14161584277) (lf 14161584277)) (node (lf 9298226494919463764140) (lf 1044925280483049484) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3359035))) (node (node (node (lf 1215997190170861578) (lf 3391869) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1564861) (lf 9371810767442782191646) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 138001058529300) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69827109511255) (lf 8781623046772594769956) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1351717) (lf 774711505823563816) (lf 1351717) (lf 1351717)) (node (lf 17248559289) (lf 8264961094718503436332) (lf 17248559289) (lf 17248559289)) (node (lf 7315726437) (lf 1130512371275055172) (lf 7315726437) (lf 7315726437)) (node (lf 1024123) (lf 8707836088069808390212) (lf 1024123) (lf 1024123))) (node (node (lf 11068532865973856059428) (lf 94568603549726) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044953874296258756) (lf 8265042165009354391606) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835670185) (lf 140747554865160) (lf 136904835670185) (lf 136904835670185)) (lf 3416479)) (node (node (lf 101716973625493) (lf 131953610063926) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 9298239989218691383372) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175194287) (lf 140753326931980) (lf 16175194287) (lf 16175194287)) (lf 3162439))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134702322458773) (lf 112163071557696) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511405016791359471638) (lf 9150593984532266614870) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114718383) (lf 1044926379994693646) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 1564851) (lf 8265105202209998159902) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 1130533258775068692) (lf 1843421) (lf 1843421)) (node (lf 69826975260727) (lf 1153051257985663012) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88255274414891845003001860) (lf 963862690173468712) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 8265006130714777223212) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1130533261996294212) (lf 7315693637) (lf 7315693637)) (node (lf 2056435) (lf 1153051260133146692) (lf 2056435) (lf 2056435))) (node (node (lf 15906218155) (lf 109961766567966) (lf 15906218155) (lf 15906218155)) (node (lf 1663051) (lf 8855355989767643299894) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 140748494503944) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3178761))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 101717107957927) (lf 131955086458956) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 85222217662472) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303419347177) (lf 1153049057888632852) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118208171532435) (lf 12080144436) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107765) (lf 9297933724652820332584) (lf 8389107765) (lf 8389107765)) (node (lf 1827031) (lf 138001058660388) (lf 1827031) (lf 1827031)) (node (lf 140204310421687) (lf 140748629082150) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88859811084653856798556166) (lf 918829992434565166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758931077) (lf 9372080991117006307372) (lf 13758931077) (lf 13758931077)) (node (lf 1892455) (lf 138004682096720) (lf 1892455) (lf 1892455)) (node (lf 14093884496544902529086) (lf 140753326932048) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819226791) (lf 123156577386536) (lf 12819226791) (lf 12819226791)) (node (lf 1062970472097464516) (lf 9150485886046581620800) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792478765) (lf 107757508788232) (lf 68726792478765) (lf 68726792478765)) (lf 3473695))) (node (node (node (lf 2617319431) (lf 3359083) (lf 2617319431) (lf 2617319431)) (node (lf 9076626847213796245654) (lf 138555109113976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 129752774836232) (lf 16711950553) (lf 16711950553)) (node (lf 68727329415221) (lf 1153040261929697302) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 153933104447496) (lf 16107462768) (lf 153933104447496) (lf 153933104447496)) (node (lf 8523341879) (lf 7527172394363048755240) (lf 8523341879) (lf 8523341879)) (node (lf 17248821465) (lf 1130522264866586662) (lf 17248821465) (lf 17248821465)) (node (lf 1693419988264583272) (lf 140750777417798) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1333088032240467976) (lf 963880277192015907) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1646665) (lf 9150548926545760272430) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 140753058881640) (lf 16040911047) (lf 16040911047)) (lf 141304359002305)) (node (node (lf 1974445) (lf 139649520484396) (lf 1974445) (lf 1974445)) (node (lf 1513262256791060552) (lf 9298239982621621616704) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104396091597) (lf 140751984590856) (lf 139104396091597) (lf 139104396091597)) (lf 3457325))) (node (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 516157) (lf 9297942726354516951070) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 138005084798988) (lf 2056413) (lf 2056413)) (node (lf 16712114405) (lf 1153029267752779812) (lf 16712114405) (lf 16712114405))) (node (node (lf 15101075615) (lf 918841536971112478) (lf 15101075615) (lf 15101075615)) (node (lf 175926223028284) (lf 9150593959243499175976) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925351) (lf 138004280049768) (lf 1925351) (lf 1925351)) (node (lf 136905641238713) (lf 140753327554668) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7181017131) (lf 1080981565829988419) (lf 7181017131) (lf 7181017131)) (node (lf 57729259970569) (lf 9371846808334429126708) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820840) (lf 118753161478152) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 9482770506747171569856)) (node (node (lf 64324987412517) (lf 117659824472116) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832672917) (lf 9298276015816687157320) (lf 14832672917) (lf 14832672917)) (node (lf 69826572574823) (lf 129754720993292) (lf 69826572574823) (lf 69826572574823)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 9002839869819446395028) (lf 136352327729216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 9298276023513268551766) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856946257) (lf 17180524558) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3556941829) (lf 3441023) (lf 3556941829) (lf 3556941829)) (node (lf 1466539) (lf 9150593953745941037086) (lf 1466539) (lf 1466539)) (node (lf 2072797) (lf 882790749182656534) (lf 2072797) (lf 2072797)) (node (lf 113039213253971786519593014) (lf 882806693175001126) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 99517413499013) (lf 1144006675268616232) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 8265042159511796252716) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 140754334285892) (lf 6778560549) (lf 6778560549)) (node (lf 14020088513050675347516) (lf 8560262136579375169606) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15906349229) (lf 131951999451166) (lf 15906349229) (lf 15906349229)) (node (lf 13758980235) (lf 8855401025763917086774) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133265261412394) (lf 1044926379994693640) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3326217))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 105015777091735) (lf 123159664394326) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901719) (lf 137999849668616) (lf 8120901719) (lf 8120901719)) (node (lf 1153054011731837160) (lf 738672807629848598) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118209782210711) (lf 12885450816) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980123837) (lf 8264952085320225423400) (lf 16980123837) (lf 16980123837)) (node (lf 1826975) (lf 1130531060825522212) (lf 1826975) (lf 1826975)) (node (lf 135805189939383) (lf 8707908129171172032550) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 127005875314855) (lf 864791194952532022) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736550504451858498) (lf 8264961095818015064110) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274535) (lf 17181139024) (lf 7047274535) (lf 7047274535)) (node (lf 141304358953199) (lf 1153049062452035672) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1071961176664260774) (lf 139649252048936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 129757137707204) (lf 9150503900445091135552) (lf 129757137707204) (lf 129757137707204)) (node (lf 62129722466349) (lf 108857020432392) (lf 62129722466349) (lf 62129722466349)) (lf 3195173))) (node (node (node (lf 4764852231) (lf 3342703) (lf 4764852231) (lf 4764852231)) (node (lf 101717107974313) (lf 8264898036627138740254) (lf 101717107974313) (lf 101717107974313)) (node (lf 761939) (lf 134150821412872) (lf 761939) (lf 761939)) (node (lf 13724936103172250681396) (lf 1153051257046138902) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1302683) (lf 16912769148) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 9150485872852442087464) (lf 12953575607) (lf 12953575607)) (node (lf 827459) (lf 1130533259983028262) (lf 827459) (lf 827459)) (node (lf 1693419988130267224) (lf 130854232637520) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 11342766245) (lf 1080973874818842696) (lf 11342766245) (lf 11342766245)) (node (lf 40136939708425) (lf 9372026949020989390894) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1130537662727225452) (lf 15503777959) (lf 15503777959)) (lf 141304358904033)) (node (node (lf 1080969475363537064) (lf 109962840309806) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 1990867) (lf 9150503904843137646664) (lf 1990867) (lf 1990867)) (node (lf 139104127590573) (lf 1108015258624950280) (lf 139104127590573) (lf 139104127590573)) (lf 3195187))) (node (node (node (lf 42334217674757) (lf 3375481) (lf 42334217674757) (lf 42334217674757)) (node (lf 1007677) (lf 8264961087021922041886) (lf 1007677) (lf 1007677)) (node (lf 2056415) (lf 16845832206) (lf 2056415) (lf 2056415)) (node (lf 139104664461493) (lf 1044925280483409956) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 1008913529518686238) (lf 319523) (lf 319523)) (node (lf 21475369022) (lf 9298239969427482083368) (lf 21475369022) (lf 21475369022)) (node (lf 1990891) (lf 130854233006190) (lf 1990891) (lf 1990891)) (node (lf 141303956054201) (lf 891820483728162884) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15772000427) (lf 1144031961552699459) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 9150548929844295155764) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835915977) (lf 91262015356936) (lf 136904835915977) (lf 136904835915977)) (lf 3162371)) (node (node (lf 11363716799950764785700) (lf 138550545711156) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1098999269854691476) (lf 8855401037858544992332) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 13503521126143666995246) (lf 118753162035212) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 65424633258023) (lf 117661166649416) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571270) (lf 9372063005305799114848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1657386792662171728) (lf 1108015258624950286) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1237015) (lf 10940039198) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 9372026940224896368670) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 1130533258909286422) (lf 8523620447) (lf 8523620447)) (node (lf 136905775538359) (lf 1062950678270148646) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8412526040113757855906) (lf 918828892922937388) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953832472922519257092) (lf 9371864818334892130348) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638241445) (lf 1062958374113345606) (lf 15638241445) (lf 15638241445)) (node (lf 141304224719037) (lf 9076861042636729712710) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 25841409253391) (lf 94569274638376) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 9298167919530025418806) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 108863999754248) (lf 16040943819) (lf 16040943819)) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669463) (lf 139652339056726) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900407449987498056) (lf 138001863180296) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 7986896947) (lf 1062950677196406806) (lf 7986896947) (lf 7986896947))) (node (node (lf 963870386419851410) (lf 13690830915) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1135012671898681516) (lf 9150404808059149271080) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1585320401457348696) (lf 1130538757407031332) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9150697582724241866934) (lf 1153052357631524902) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8486285992611741450374) (lf 918839888039215168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430052551) (lf 9371810776238875213870) (lf 14430052551) (lf 14430052551)) (node (lf 7986798663) (lf 1062968269717995608) (lf 7986798663) (lf 7986798663)) (node (lf 9445881521099734106334) (lf 9003083083436616695896) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 16174669997) (lf 105564659515436) (lf 16174669997) (lf 16174669997)) (node (lf 15973564614) (lf 8855401031261475225664) (lf 15973564614) (lf 15973564614)) (node (lf 110016824868412175078228012) (lf 140750776483848) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3162407))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 136902151184565) (lf 9150359766565317345310) (lf 136902151184565) (lf 136902151184565)) (node (lf 778315) (lf 17181138952) (lf 778315) (lf 778315)) (node (lf 16712114419) (lf 8707610890496253411364) (lf 16712114419) (lf 16712114419))) (node (node (lf 10551816850382935736334) (lf 17047249022) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292335) (lf 8265060171711282511912) (lf 12819292335) (lf 12819292335)) (node (lf 876611) (lf 140748629696550) (lf 876611) (lf 876611)) (node (lf 141303956300009) (lf 1071975470918910040) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12416524453) (lf 963882483530252364) (lf 12416524453) (lf 12416524453)) (node (lf 57730333745223) (lf 8855301945472603127860) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454227497) (lf 140754334613612) (lf 62129454227497) (lf 62129454227497)) (lf 141304224751841)) (node (node (lf 92487031301390908245950482) (lf 131953073193006) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309182611) (lf 9150548940839411433544) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007368016167084) (lf 972859988789870604) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408183))) (node (node (node (lf 9961448981879698046982) (lf 3187075) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 417835) (lf 7896071241543333707806) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 698140415546802196) (lf 1728667) (lf 1728667)) (node (lf 2023543) (lf 1107975676206120996) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 1116999920575774750) (lf 1368227) (lf 1368227)) (node (lf 12953559225) (lf 7084360466799689891884) (lf 12953559225) (lf 12953559225)) (node (lf 1990819) (lf 17181376539) (lf 1990819) (lf 1990819)) (node (lf 9445854497302812229816) (lf 1044942872669454404) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1417261) (lf 1135039058432458864) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 8265006136212335362102) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 101165136265224) (lf 128108474212521) (lf 128108474212521)) (lf 3227907)) (node (node (lf 99517816152213) (lf 112162400469046) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 9298167931624653324364) (lf 1761367) (lf 1761367)) (node (lf 16175194343) (lf 1071975465952673804) (lf 16175194343) (lf 16175194343)) (lf 3260741)))) (node (node (node (node (lf 1597587) (lf 3211609) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503578646) (lf 138551887888456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061472918) (lf 9372081032898448162936) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175194349) (lf 828753600833699860) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838921751) (lf 11544059948) (lf 5838921751) (lf 5838921751)) (node (lf 4362575925) (lf 7527046293573482151976) (lf 4362575925) (lf 4362575925)) (node (lf 8523603999) (lf 140754333909014) (lf 8523603999) (lf 8523603999)) (node (lf 136905775440087) (lf 1153030367398641702) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1368103) (lf 864786796906020910) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 8855446056262632734764) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 138003205521488) (lf 16443547845) (lf 16443547845)) (node (lf 9445872513900345000124) (lf 140751984590928) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11142328850567594852390) (lf 105564391079976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551661581) (lf 9298276005921082507318) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930667) (lf 129754720993288) (lf 68727060930667) (lf 68727060930667)) (lf 3424537))) (node (node (node (lf 107763146588293) (lf 3178857) (lf 107763146588293) (lf 107763146588293)) (node (lf 135801968320663) (lf 139653010145376) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509769) (lf 118757658394632) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577880243) (lf 972859988790345750) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675913) (lf 15033172003) (lf 1543675913) (lf 1543675913)) (node (lf 4362592287) (lf 8265006128515753967656) (lf 4362592287) (lf 4362592287)) (node (lf 15101321433) (lf 138001058676774) (lf 15101321433) (lf 15101321433)) (node (lf 66528440393833) (lf 1044942878038360132) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 22542605918217) (lf 1116998271643877440) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503909063) (lf 9150503890549486485550) (lf 15503909063) (lf 15503909063)) (node (lf 16577798375) (lf 140754334449752) (lf 16577798375) (lf 16577798375)) (node (lf 9408965512754617893054) (lf 1153051262549065832) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1974447) (lf 123156845821996) (lf 1974447) (lf 1974447)) (node (lf 53331750395977) (lf 8855446067257749012544) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 17180524552) (lf 139104127639725) (lf 139104127639725)) (lf 3326247))) (node (node (node (lf 2751537159) (lf 3228021) (lf 2751537159) (lf 2751537159)) (node (lf 1116998273120780468) (lf 7527055295275178770462) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 104576584825608356753915930) (lf 138001863180300) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443662517) (lf 1044936279626416164) (lf 16443662517) (lf 16443662517))) (node (node (lf 14966579351) (lf 819744752982736926) (lf 14966579351) (lf 14966579351)) (node (lf 17114325167) (lf 9371864816135868874792) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 16845832272) (lf 1925349) (lf 1925349)) (node (lf 136905775325369) (lf 140753059119208) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1044936279962468516) (lf 1135019269370642508) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874309) (lf 7896107282434980642868) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 140754334679156) (lf 66528037642281) (lf 66528037642281)) (lf 141303956250849)) (node (node (lf 16308953267) (lf 100067638165556) (lf 16308953267) (lf 16308953267)) (node (lf 16443449541) (lf 9371954905720602493000) (lf 16443449541) (lf 16443449541)) (node (lf 9298240007367613317292) (lf 140748494503948) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3391803))) (node (node (node (lf 1215997190170861574) (lf 3416479) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1548467) (lf 8265060166213724373022) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 137998642053140) (lf 1810525) (lf 1810525)) (node (lf 69827109511223) (lf 1153040262869221412) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 29140078370853) (lf 783718705078321192) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248559289) (lf 8855256905078282829868) (lf 17248559289) (lf 17248559289)) (node (lf 7852597349) (lf 138001863278660) (lf 7852597349) (lf 7852597349)) (node (lf 1040507) (lf 8781623064364780814404) (lf 1040507) (lf 1040507))) (node (node (lf 11068532857727317475340) (lf 95668115193886) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118760746303684) (lf 9150485880549023481910) (lf 118760746303684) (lf 118760746303684)) (node (lf 9150666052579048063176) (lf 101166075904008) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3449251)) (node (node (lf 134702591025317) (lf 136351656640566) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 9372026965513663807564) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114718443) (lf 747687700647411726) (lf 17114718443) (lf 17114718443)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p28992 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ff67378e690ffa428473750ab81de14ec09450a98a863f1a850d09d214239dc29b9014a14f0f84851c31b1cc942868508e53214608d472d50a5a13a4052851c54301ee054c09c50a18092427484ad09500c9427601580272139427e03280bf0056427670e83e11cc9426e0139014a1270c14077853b02520cd410a83f70d6d1ff67368e5b211a39b48498e5307ba1b7411b906b04c603140718f9d1c390f76734853b01de39b40248e772116200c3fe882510ee1ef43c3812900ca085410c80c5005638bc70e8e6501063e7405c80df07ba105a84cc2372119425e401907b024d42563c787e1100a1cca849ce6d0a86424672d908f9f8e42360618e2ea1170c1429b83f90669422636b8e78a10f06a47e05085898e112a841c3df1ce941de83b844aa103031470e507f87c6387283ec2fb04c541ee41287bca0f311b41d35077898e39e283ac5450e5e40bc839c4ef0c1141c6836856aa0df0ccc836d005107d41ae0ae8e5aa0d30c0c285831a883f1cbc73c4331860a0cc220ec41d08d6107a833c3cd0835419631c851f09f1418e10c8050a0c30d1c1ba856b0a0239926edc029004a376a82fc53707fe0cd2124c8250f19091e12382870491417628986e70b0901460778050a0b71eec82cc8670f39415e2068344a0ab002405a40518a5e014409442138c721b5435b420f842609fc1075053819a1bfc24b82cd0e523d5406c4f93894e0cdc20b4f8780b63e1a5adc4ad0bf21cda57dc2df1f252bde05d8b5b05522bda05dc2a3053e0a8457d40b788ce118416d873a802b02ec00a80b687cb1a741f25051857e12647f9504f87160ed22efc0830129176e2ef84df0bb54136142827d0e8a1cf2825c8830f8f21643e350498a5a15aa823c8770ffa1cca822c1630341410e291811c84631644304422b846208ac14d504185ae090281fc083016940f626e903b89be1822767cecb1d9e183476650358fc221123e2d0350f8940e628d8f7c820b03b40178179020940de38287030ecd1ae67ba829b0c7e078a35ac6b509d21ae281ac87f111904ee2a6813aa067087c818c88f0fb321cc3ec502f8a8a1cbc359502d8e0a3dd2815c6b30d6208fc20c5029879e190a813c0f902da0082812c72f0c11408e62786c1187d405602490148e6714ec199c305066506ae0d587330c114086182805506691ece3d98861909a218280fc0f70a9213e280ec7b70f0d406e25183b4a03321e43c450178f6e20fa80ac3050666404e03287fd10ee1e1a808c36d06a630ea31ec4f90e0e18f423e500f8a7a1602806c0ed0f6a0422805c4450ed921f615e82e88efb21f43be8829096d21c644086c90eff1dfc438500985461c3a803c30306311eb63d6900590ee1ff2801c46908f60ea2800c0ed02091c3e37e870e8e1b1bf43864fff8dfa0a9c3874ffd860614041af83188f631e543d84ffb830e0a6a7fcc50106c615aa7fbc6710e3d3fd625882e10e793fce7f184b69fe3123418e83a89fdf1c1425486ad0e753fb606682c5013603627f5c2bd1f6d3fa6336865b09f13f9e15485b30e253f9625c8fe385da3f8641788310fd51c8638282d5094a1d4c39d8545055e122c39085910ee93f762528fdc9fbf1c0c24786630e45214e24285ab10a53f7638287531fb70b5439e4fd9880a3f5e40c87a49fab12443904fd387221c2425685ff0e7a0a242cd47758e061c7c39086390a3213e23b9c0070eea1dca7e8c7050d261cec23586429f9f12e43958fcd9ea6209a7e5c8730f3d3f2616f873e9f8f03dc119815502713f1628181049f8703dc0a8823302710f9616d873887b70f6c1f2847c9f8303dc2a18153026d3efe34884cd0ad53ef624683aa9f7719ac37c4fb983b2090a7dbc2a305d93ed604180b88e7f1c1439f4fb3861603d401e80209f630f3423e4faf891a11f23bdc77b10c53eb60d388408f5f148c01e832a834f21e43d7406b81a601aa0d1c1a703460a6a7d5cf8106353ea62448f9b87160ea23d0cf9b0f413e9e28e85d89f4b1c1409d85490a9a1cfa7d1c54d02713e8607b813a9f3f02140594f9d810602ca7cdc88b104d3e6627786749f2f12341f64f959f0612e27c9c705095a181c39e4f9181ee153c09d4f8f879a0fca7c6c7f50f2b219c3ca484b90ce212a7c5c7030e413e2643c87f29f0f153c09c4815911620527c2c87f0f893e0e7ad8828903720c440d48198efe20623dac7f9104a1ed240fc7f310f2207a7a8c4db1ea21fc239cc7050e713e063f9887910813dfe32482a70e213df62c885d69ef7215c30b458989ba1aca2c3c58709ba1622444c5450d65215e444888b10a11e063c088569ef33d4c43d4f7784960a3c0d74f7581f203ec14d4f738e060ad42e987229ee3157c30c4f6f85763d7a7b6cf6105d13dae0f887e50fa321fc3e84f69861e0c4423e4f678546287a7b2c16b05620a6a7b1c6fd0c920ba43878f619eb61f923c2c785102a1012595c2bd05762caa7afc1d3043d20d63d687b790ee1eda3f6cf4d05e11e0e3c187ec8ee31dc441a84da8f9b21643e647c991161f227aec3cd07dd214e30b871310a63d6e43f887c9eb31f8c7abc88b0f413d5644987a990621ea27a9c88b11113d4643b88349e9f0bb47a6c88911161f8a178c2f104ce0bba25ec0cd09320afc06c44bb897a113425d4f4b85760bba7a4c59b052a11f27a3c3910765) (q (ReplayFast.packedGroup 6 0x18cc36086908337139c2c0412b9cde360484e84230462396c0d68e531cd214ec865815d1c02025c0778305008232ac65482fb04ca098c84c81d9042a08bc851808b03f6032414d879f10e621543f3882b033604ac86387b88337108c7378cab032a066c0ce8e730a7a188c2cc8609095a1cec263861905de12ec5df50a38a7603bc18290cd02561ee43df88790fc21fcc40283dd1ce614f4311858109f6145485150cd832a0674739853d0c4616040e7851305620842847ce6d1cd2422c1ee8e771ce614fc311908ea19706b402e50c9894613220d6cd8100ae38bc0d69088a17742ec1ee41ad80ae38bc72d81550a8639a40208017213a1bc405f8e1d035a0c1411a82d19cee432482f41ad860a32ac654826104c604d40fa81fb05a20a6c0d68e7307ba43263ff90c790f21fcc860c531214d08c61188d8087eb03dc7c343f187e2118c1fa50bf8ef6194285ec333217701ec82c8800a17314fc2c050b388e611b420b50b18fe621e402a90bc8a630f841f185311cc942960fd8264a13308dc131509383f607d414d509187160ee27a8c58d1ea1423e2c085870a2a0dfa841c5150b0141f60ae9082a0af1504186837920ad41ee27584ed004141ae114829aa08f0c1410c905f2156402e83d88029f8f145485c4865894e11f23fec3030635134673983dd8a660cca118ce6f0462411c1ee813d09f613442a090c310ca1602268cfc71cee0f743fe8e531cb6011c09e84cb1cd21344848853d1ce6431c09e8e5b09a218a42c3837b1cca142c73a8e7905fa402a268ce77008e13ec26884cb1ce214142838e751cca426429e8e7307be39b48458803104a1ef4860821520f93fee10082609f8f0f7472d813d09f6132c655853f211e16042c28e710c5a188c28285071cea399431c837b06ee39b473490bf04261acc2548fdb04c51ff61ee813d09f6150c2c085851cb63f1c71787fd10cb399428390b11ce11ff61bd908887bb411c1ee45318a1639d2267c69309f10f7626790bb099639a429885430a7e394c85283dc8a63133c27d906b10c9133e73885071cca133c83590c2899f39c42838e650a0a39d473484cf0a8614fc72983df07b9133e0248e710a0e39942828e7507be39b46ed878f0fc220148458e770c72133c265878f0f1a1f8441288050f7a0cd484983f707f61ff472942319cde14c4118453786ee160a298d0470a62144409e85370a8242ca29bc531211e39dc09e8e69009214dc84884e70a8614f47298e731cb63fec863ce6d2116200c41287bd20fa03bc10a90c1825606747004ffb827a396c83e86290b0e0dec732909d01de39dc29b8049060a14446558ca9042a43040ca82d702561ee43df88790fc21fcc402831920be0e5471785d90452063c7fd50c1a18239e2862c879106e136a860ccab19520bf40e78265031e061c0ec829b05b6131c3b5500b8e2a402a848c511027a42ca847c511027a14fc432c6290b0114c6823853090c700ac834864d0ef71dec3fc468f90ee2192298c5310a8239c409e90c11cda430c732802b218a39dc8488e53008e396c347908f0b02144c73a86c10c6641a43fc882510c619440f282608d1f39dc29c80ef060639b410a908f0b02137c2898e750d8218cc83487f9104a20ec3de886b09b604ac347858d032a1c943048e72a12314c48609090a18b04f47368e5b018638bc11b907ca18715041bb85150b094306298813d06f2420e84785868a6314c4823d0ad1cb514c67348049060a39c409e8e5b0a62394c077853b208e14f429f8e731cee163403090831cda422c06287ff1c3a21e417d883704ca136c10086331ce9420e738853d1ce6163429f8e770a7603bc18287330ffe21e441b87f309b6428c3199082a08f04f42988e530a76411c736907d217f012410a80c3018a38bc70e823705f639dc132908b07f208044018e75104a1b04319886b0d21411e84e85311ca6012484c85151cca411c182831aa17b1ffc3995047a08e1fc284cc581211f18b473c453180920c1407b85431f8e04e471782351cee417c3ff88790fe614c4844c0c31cd914c6182909d017e429c70e42319cde32ac29890890a82426473690bb1cb61bb436e8e77211e394c07780470a72376c3c688250f7a04a409380c3018a08540ca8e2f1c3a3e7406e80df0e7638040ce8e730c5208c2847c541211d42ee72d86290a8214440ae8580a1730ddc2bf50b7846a04e284cc54106f242e428890baa11339bc85b8e53213242e484483dca1731bc472d50999cd2396c85c8027213a387473683dd2132030c717906b1f3a038c13150b79cde150c85b8e5b0de23f1c8468e6ca16f39bc2a185310a2242dc72d50bba16215fa85cc53b202942de0aa90b38b0242c63138e788ffb1adc11f8e2e8a6339bc3fe85311ca6011c72d8ddb215a42cc3c488790fe642c40ae8acea16b105484650b38f1221e43f990b321630ddc8588e64a167150435e90b11cca14540ae8584a1630c0c8574ddb9bb60192857c02b063514c67388531212339b42a09090a15b1bb473c50a182e60a6a80cd0190fe5427e01590688a6315041868379068a10342058e2f1cee011484f878f0f1a1f84412884f0f7a14c472980ef0a72086409445318a820c341bc8345081639dc2988e5b0de20554567453181ee1af472d8155026e161c0ca860b0bfa39cc2c685310bdd) (ReplayFast.packedGroup 6 0x78e07d81e2822b03d408a40e1819e0382391c7030e450cae185832a847f015c11f4d81895a39ba655c54b1f8d32a602b90a890db0b6c7f7486b8e0a3fd2422c05b1f211ebe18587ae906f12447b947f9851e0a24121432f8a5a0c14838832e8f7f1dac33187688f7b1c643b441298a5e03bc16881288f3b11941dc478d8c1a1592318c5910ba917be3f087be85ef0e2c1d542d1a02e15aa11fc0f7047e3e8a109d06f0ad104ae836856880c311cc21040419b02010409e8e5b00c201248638e6880c3010409e8d810256396c0a18e5300c2084c8468e6c8427360409580411cb632a4655813d0286394c030805b0a9e04e417b90c11c5e0c3405f8e1d03f6099421e90cc80c304ac6c080410286394c07b8e5b027a39a4182852d06b601841fb83351002219c3ce82131c3a0b4473680c31c5e08cc02b8f9d02660354700819500fd0b466c0812b0082396c1098e1d1cd214b4182835b00c20fdc19a8803104a21ac0a18e53027a0bec2f78e7705a20f8c73a86330d22085473c84d18dde098a168c0411cb604f435e90ca8427360409580410286394c72d82131f8638ba030c12b1b0239a41ad80410286394c07b8e5b027a018411980570266134440088670f3a04ac6c080410286394c09e805701ee396c11981331c02065400a80d500fd01866c08e2f211204ac6c080410286394c71782131c3a39a41ad83051cb604f403082fb05a217be11a86df04c5162e07b82350a9a04d2298c09900f10c6e1c583b2827303dc09c8137044e068a109c0bf1b01011607b90ac80833604095804106ce39941b78e6d07c2396c6c0812b00820dbc736835b1cd20d1c022840d1cf21bbc84240458bde3602020cd810636394c023812b0636394c29790dd008201147368d810b1614c470e86311cca084c42188250f1a376a318c12b060614040158fab1ff1162e09586c3216a39da18dd0dd1cb601147368d8102a2423218cc3030a020c6a109c12b21a615aa020c0451cda36040958e5b04260c640208e770a5618c43de80590b163ed4729821501de011c09487bf0fc2211486a47bd8c6204ac0208e770a56084c0228e6d1b0239a4024908b100620944218ff921ae434473246319b0201148408e6c8b17054486040418632396c6c082370a6238747da804100b243647344531808a39b40628d80863338bc0228e6d01863602109ce5b008a39b46c0812b0d7a1b0c3628e771cea39e431c83191ca614bc02380c31c5e08dc109902f0a9639cc73490971c01107e18290ce8633153411a8212808b360409590dd06320fdc205840d1cee38bc0228e5b0a62162c86d841e8b17085410c8e5302a20fd2298c12b1b020c6486e840b1cee10343188e2e883f14ac4364319a1ba360472d8319008e431c0a88e528633396c86e8d810256107c71783190f7a162c73b852b0a6242723f9c0ef033a049a298c05902563ed410a82331ca603bc09487bf0fc22114298856a8f7b0c646c0812b0b1639dc35f8e7507c642722c5c31921ba107c71780591cb6360411b8fb521390c6686e841f1c5e016472d8d8102561e243c7878d215e21e43f088251ca620dc3f988450f7a03bc2978129042a3ed470e80270ff239dc830812b0cf61afc73c8e7521be04ac18185010632136c2b483950b16182c2d08e710a32415a3fcc12b0a963f1c10983751cea399427f87fc883f04ac7c38e530a5e107c73b90630f7e1f8442287f920c343842b547f9883e39dc6c0812b0c631afc73a80bf20fd107e7c38e531b02396c86e80bf1c3a152c36f812b0a5e41dc1ba8e6506061404015907d0dbe04ac29780ef214e1fe4412883b0f7a049c02882150d6a1adc20f86311ce6179426d4f879b02396c86e830d01ee016c2a78151068a3e1c1ba80bf046a399470e90611ced42be3c488790fe643741868d810256016c2a7834506ea39941818501215d41860159060a1cb03bc09450e189fe438284ed09d1c393f0e02b8fc30a920eda871c1510466098a84bc0ef07ba067484b50dda1ba39a2870ce750a02437e1ef8e64a1bb360402490d9a1b2436e3f0878f1bb504ee02b80f7047e04ea268c1a909a14366402812b1f7f14b4199486d908a21b47df508da182423286bc4ff0d8a412286acff90ad63994869c4ff21a30fa473a50c181ee4302867c3fb066943362248344a18f011c86380f71ca5432e09586bf1cea39e410082ff04c9431e02380451ca638bc860c2331f0d42de296906ea15b153485b50a38b2611f284ec02700c9423e42188250f1a0192830c12b0a560dd47328303068e0f8c8608e750ff21afc412884320c141f609583e10a6239942b4830300563eaa82bc7150ba940d63c790350ad13f2681a878e9cdf181c7e4412b9cde396c856812a9f9f016482b4fc7861a016420a8344877700ec19583e70775213e24b8fce9093188c2c147dd90f221221ddc38b08f90ede1db846d07751e7e2858650825704ac72d479990ee1e62095ce6f02560d1c83e45ef9c3a02fc71743af8bde1efc3f0884e85df222c3ee827a846312341d7412b9cde08c409580591c5e360472d82ef0de24222177ce5b1b020164717908906f241f20d6c5411f8d04ae7378e5b215a39bc1188e69035a394c29d8d811cb60104865815d025639b484780c51006387441282fb10d6099413190990402085473b8e7507f2))) (q (q (ReplayFast.packedGroup 6 0x15a4874c6111e49439e0ce9084825714a409550e18a2a435a298c5311b9d43760ad8517218f07f408d41398272057477243178a1e401a09ccdfb00e23d046e78f25062e3ccc1b590e11dca01c409c90c721aa430a18bc139062d431e7928dfb1b9e3c141188361218d42ee86a8ee4827304e47428f25068e373c6fd802521ba01c47a080650f123e247a290ed1e093d162878f728273373c6fd80712176439c79290e91e0a42ec09c85171b9e37ec01290dd00e20e640328789038e3e242c090070a163d143708f42a1d342ec09c85171bf601c47a08dcf21d243ac876c37721c33c5c299c53321c143ae0e38582a1d342ec6fd80711b9e439e29385411e2e43860129014a11b15042c141398a2e0464004908d02723aca86fc1d90489423628b8119007238a401e8f05022e373c6fd80251dca1dcc0ff88011e863c5c285908ca1bb373c86dc0431c2d3f767ee8786a1b315041bb905ca19714547824793a03a049a18bcf871e8901c67a080710f263cf486583171bf5432e09e90bb8ee63b92856cf330de23b9218bc7931e7a008c004813d1b9e04e4759813f1d0a00f401c8f051c52200478b83171e4942960628f328b0b150437883790b0920066e780bf018a39347e78f328273150c6e78d531aa242b472680bf01863b947148f3302720bec37890a48f27002409e8dcf028605147598ee51d0a00f401c8f051c5237ec1b387931e2e01244008e4d046604cc0ca8e1700ce42ea400c0bf1b9d1e4e6e78ee502863acc09e90c1017e3932038cf411bf61e4c03847739b9e200479986f10ee6432c78b48019b9e0dac792479380c6373a3b9cdcf21863c14298c3611e4901c66e78025027a354c6a8805f00e23cf41798e8501da04fc7598ee50a8632a470b8e4d00ce02fc0618e291e660f8417d86f11e0a099418181fb0272016c78b83dd0ffe20043b990590a610bce09e8517023604641588ee5030a1e4c7268dcf1aa635440fe81f31c520a6c06282f3045e3ccc37882628f27373c05f8ee503fa38a2038cdcf004a04f46a98d51028605147598ee51d0a436402d80571e2e393470b80bf00ce0f7471487ff03fa1e4c08a817700e143660fc813909ba046c08c81f3030a068c14d822d026507e60c581f90229435e1bb832aa1ab1bb47a250d38a9e04da868c11b023207e4867c185053543366e790cb86aa3c92863c399158d42d68038f810ad142c628b811890cb0f3443250af891a0bda856cca91dc93e9629e8fa4a157143c80087b50ff942a6291811aa14f148c08c509d820e3a1284bc4a72121423685887fca11300dc3fe4f8d9f1a01d2842c52f0286049a840c2d90489107e029841ea0ff035407548218c6641a434888210fed41f625b8777105141de0ec8208a0df0fa4105417383be38ba03fc17309f101f623584730771000e03f800300f94196238847b0769418627385d4a0bf12bc070505b812a415e33583eaa09b0354823c4b301d5410e29e85110c3a1602817c3971ff93e8e7d183c8862f0e648588316a057144c29f86d10b0140a61c583a6a0170b6c14d4fb5846e3ed27fbc6e304c93fd643390c89fdf13f430985649fcf08a405c433384020faa095c3330c2204aa7eed0050e653f6e27e86130ad13f561c58ff0811302440444e6f806239ba7e3cf8106293f1604f833480f712bc16c80e0800f001c03d4fc38a2a0caa7c3c6eb1f0d3eae3db8124806b00d48344fa58c4215fa003d059000d3e8e40987f49f23146c17b4f878c5a161a7bfc4b101c10e3e1c7806a9eef0b5c7bb4f738732401a7a4c6e507e539e67c487fc9cef3d5c06c4e758a0215a2739c547068939c68058e5a9cdf0e647fe4e6d8a360caa734c46b08e60ed2732c1bf0b05222e03d905b024d21fe23583ee90f306a42a4813690cf118443348778946413a439c54f068921a62a0834490cf11941da43bb86160eea431c54d205504e60a8813890b30d9443148538dfa214a426c0f71f49211e3848f48907b0d5c86b483b8616419241cc055208d20c6182905e835718940d5482f81da3f12412c6fd1fcd208e3818ff68e431c847ee40d7819a035a06dc0cd01b504260768108820f03b4083431586060c5218bc303062d036606680d8824b03bc0924335860a0cd2093c0ef024d1c9e37f87268e5b1bfc39647298dfe1ca23f7c6fd1efd1c4637e87108e271bf4389472b8dfe1caa3edc7ef0fb51eae3f787aa901f20c441747e19062203a3cbc7e10f2d1e3e3f0878e8ef320943bc4803904a200a404c85910111f0642c87c08fa721cc3e9477790fe1dda13dc87f04f5203643f880c8b1f222c2c7445f9116117a3eac88b0fa9208642688689027219c40941d790f2075a3c9c8790f251dbe43b876e8b1f211c2c744db907a136a3efc83b09b51f3e41c84da88bf208422f47779046117a13dc7df04f5075e3e781d6800f1ddc003476f8ede001a3bcc779000d0f7602783dc9cb701548554e5381ea410a717c70720510416284810496b71c145ad473380aa1cca70ec4a5209938063818fd49bb71c147ed408981a20222321c7070c8505d607c81748e6f1c1439b473b8e0a1cea39ec7050e7904de07b8136826b03dc09a411d81ea047208dc0f50235045e07a8116823303d408c413381ee04ca2cdc7090b351c7e381871e8e3b1c0c38e471b8e061c6a1a2c30d0689) (ReplayFast.packedGroup 6 0xcd2199c0d108d211dc1998094a28f14ac361856aa28b131c17f80eaa0f7198c38f485981a2034c83d450b8a1621628a1c355202940368069006a283031469b513f88d211dc1f6513d873e0d9c803513ba00e40640325139986a00f46145137857e0baa411c48f0566208a89ac1ff022d44ce28d851907d544c624190dca25f0bac3ec87e6a25b1c242cbc59708f944ae049866b07e144a605380ad00410476103811ca24f170c2dc84f8a24b197433784f8a247125c7428fcd096d2ef624a849717793a161638e8484d711cc236841a83071e8425b417f830609ac0bf51219ea6444c2f083bc80c3129c03083bca0a70f34253833708763e4c20c8677012e414a169c2d305c21daa781cef71b760d3c7854e8186c20d7c6e64dad9df236b41b68f029caf0d041db4181854206026c2cd851d02050c72b411d8a4204725adc2df110b1a6c254873a904b1d2434d8b5a8fa7120444288248f8f1d3c2fd82df0e7907be32482a90b5a1c3c44088830fa61f1c0f7511f9e9a1ca288ec54d0269446e24187eea2330abc7c55117995621cc12151158bd2444e166849f0e5544462af86cea21f147408c507389d241ca886c4850e25442e28e8116a2131a7439d41ef81fe05f413b81eea20f058c43d88830f921f1c3c0819f02fa050430a510599560eda742c4971d0906060b18180a207121441251018eae43fe332871ea1fb178439545c5872601aa2ddc5c50b7613e2844c49b211143ee1608728a1f3206c202509b856a426a878c5e90e5543be0ec820ca1ab198c86a50ed9eda1c42875c677012e091a874c49f1d65437617490db9ec21c4a86ac2b50eae4346245871e8fc31f841d050cd843e40c68188728a197157c36650bb8fb21e9284dc48b213542b62a48134a14b3d4c395509d8f0621d284dc75b1f91422633e8728a0970f3420c5035867e13e27bdc5e91ef53f262e48f8a910b221440784b49ef73dec3954f8da09605f252ec2cb059a29727a1cf5b0fdd3cf61e683ea9e6716cc5214f178d921dfc4474f058d1a1ca2772c09f043d3ace1638e858cfe1ca2726c5430269206e40d88928fc31f844424e298a42045a70bc8810efe1b3a6fdc3130741373e1f78d5387d6200601d8e6c8ee700e408a4537886a14c60318dc087f7025c33b824487cf145c08b4319822e045426e8009026d0bce28a853682b7144c29e86210dc2160209cc4a50e7501c66e781391d6601c40ad813f05e600e4742415b9dca0c646e78e170086056c782802b00ca092442187870f6e04e475983fb21ca08541f38f3d0a0215ac35e853105f6097a298cee50632373c70b804302b63c1401580650f12069c03881e503fa42721f3c1391d66373c70b80430632056c782802b00ca1e1c3db83fb21ca08547728789034e3e240388f4107ce057474282610a1e079408343fb8632373c70b804302b63c1401580650f123e2426587fc87cf373c01586e720d23d0a18cc15b0a623c12179c07102723acc6e7813f02863a1477290dd1e79056e6fd807102723acc70b8dcf02b63cf40a1852f07d23d0c27f82f31e660dbc36290f71f9215aa179c3e100e1056e6e7802500e200ec09c8eb307c23ccc0ad8f170a760d6480a813f05e63a120adc51500e200ec86b838b00e2145401d83e70756435a038c0711dc9009e01383650ff901c67148dcf214a373c05f8e1702b63cf46e78027008604e4759814321de0194297909b1e2e01c43c48f891c9a01642068e7306ea0c620adcdcf10023c5c09c8eb302b63a1409f80271c2e010c0ae90cd00ca1dcc03886230f0e40143c48f8902723acc1fd87331e2d0fee6e780271aa613ec28a83fa9aa701c429e900f0b061b9c1bb8f4320d23c120adc0710a2e056c3118d529e8300e486e4f258a1e42226a9d0d5201d18ee004811a8b3318ec0f143fb8ffa3c12198c0390a42081c08d422d8fca0baa113c503206907e60ba829a827301c42a48e171b9e354c6a881a9027204f409b81350026002419886231e7a05147728e85045a089c0fc829b030a16640ba433180e206a42a4813d026e016c78b81351b9e0cc426f8609095a0b6c39d83fb1e7a432c28b85151d0a3c140148ee505fa073c0bb8f251bf60e640338f8d1e890fee03881a90a9204f409b8009026a373c6a98d51028a3b94742822705fa07e486781ce866301c40d48549027a04dc00481351b9e354c6a883311e7a05147728e85045a089c8684331827a01c485d900e827301c40d485491c2e04e479e908702a6188c02d8057026a3c5c72690cb1e821e243c381a7200a436c8078f171b9e385c021833107f642b286dc0710c46373c27d84df0a2e182474284ad05b600a4800873b02ee3b9417e81cea197373c1a3834f2196160a09cce171b9e04e48768f419b9e43dc6fd41399b9e385c0218ee51b9e1e1c8028071035215240a8813700b63c5c1ad8fbe80e33d0403881391e7a43c48748e8521b6140c29490eaa1b7373c421824921b543de012804300c90c6618c8f04a1d343ec124884321e23d0409c8f3d0a5201c487c8f050a4600f4874856909fe43da874cf41027243a479e50fb9b9e436e86d90f11b9e37ec012807100c943e63c48f8921e2373c6fd802502720c6479e50f79dca3d0c87ac15703fe046a879c02500c940d681a8064a1e304e479e90ef9b9e43b61b68f24a1d7)) (q (ReplayFast.packedGroup 6 0x139c80185d8833714440c68117017a18a42c086650167400c2ed40a1803218a4288813d0a7e318c2c088590da2132c01c8076804700643148511027a11ec141847108d2008c2c8853d2086458c05088590dce1bb438f85d5076a0ddc7cd40a18a7a1644314851105060a4407a84cb031a00e400881170bae454c892820c804700640228511016604f43c58d391ab6132c0c680bd19de008c08b8d09226a07941b28d5922ba18cc3608cb08033028409e8019016634e402280c3193233ba00cc54310f206a400c805722b204d2050c4710bc23252022c6290a2204f402285430b021b9402280a1184e015c8439168814304f4022854308f611c405083f5026a06a41de40a1827a025c2888629008a150c2c0828b052245441224045816630fc0508c2722ca02846138c2d016630fc3148511027a0a54238828b052211dc199885918c6106c1258c530a7208641fe8b8f008a24c48b38c4b0e7e2e4c2f481af1659011609e86290a22318c62980b3004600ec61a80450d1e2e447fd9022814330b409e80a103362164199c0390995066e05986290a2204f4068847108ee033c6318f4118a630a429c8795042a066c61a8333008a00dc00480b507ee105c2a085810d1f1af43738821189d066e10a813d0a22318c62985391e8230a461f80d10076066c04a8c4f2046079428686330ca2217434782510d2206b41fc8c388f2b11c423b80cf1f3a005402c8416814302cc09e846908ee028405e885903360fba372c6ed18ad066e09e847b08e21b9c86c9043076502f601e84ca814302cc89f4077827a0a0c1488859041a06341f34045816630fc09e834706961e5461c402780a202cc09e80d1019e066c03b80fd0a3a132c0c68039226a0024011811703ca009c0229139188630fc6128c4f0a020d8c3fe86c50fee2184060879f184e18cc8a58c52808b011405080c5190502860a180c518f1011669981431989009e02880770a3a04f40c6811703ca066c89a80b3099600f401c8009017a011405086e51926323c63b8c91193a326c3618501004e18cc85f46e5818602fc64040a1987e30940608c2680ef04f423d847118e601dc05040bd81a211c423b80cf00ae08fc11990c1082e02f20cdc19b194230c20cdc0b3027a132c01c8c3118f6031467040b3827a11ec1418469052202cc656851d0996063401c803d022e0ea4106819b196632120cdc629188e1b940cd4c85990a30c2659c47b195a04f4265800908e20282656c0b3186204f4059885908f611c4650893306f20ed242cccad186102ce09e80b310b214442c29167229d216609e80b30012132c03bc47b08e201dc639478b99a204fc65943e3997204fc66b40b3827a0344141846901a61e2c1f1818d1f6644d4801916b0bb602cc38f43e38f1604f41418469199218a437885870b020dec27388592006175401f80b307c61c7a664cc73027a21e48b44c9588f60ee23c5c13d09ba137c28d85110a3a400c6398137037e02cc0da878a98e732546398c42997b1ab41254cb18ef61e7a656ccbd027e3292650cce5028a329264acc95199204fc6564c95828605146504c8599ca050c65e4c73985a050461449338c52150c8b1493181a2034c49889330041318e36e90b8988f18a428885d88f2b18a4288908c8f170a0c23485db0bb2146438f44cb831a443a113c52121e9048e03987950f1501460288d228167033c8a240a190f20ee2028cc6300a231ca040c13f00c901460288c4680ef016c1da405199d6014423d84710772054423d84710352434c1da4051804a010c033847b08d20eac66680ef016632540289173027e33ac6588f410a2e32140508081000e0c141818d171aa23412028cccd0086019c4458d4b00ee43dc80e805080ef11ec23483ab068e0d541b6836106d6345c6a08d051a6e145486b80091ce6188c21e81ac80a3019c0218ccd1116352c0598c95004a43dc3c4878704923e24802807710861ccc68b812321ca014429c8d4100e2132c6754123832a009423d846907560854091821919d601c42658d411cde34146a88cb1044e140c305856b1aaa1af483a4d5188d211dc0ab87af007a148c1ba84d3a1ea046c0fe83ee8997151c311815d0dba0bcc2c08d0509f63dca059cccd004a010c269914121ee1e243c38f89200a1ccc68b84cb0f6e439410a80b28997132c29785391a82354465583771ee634128a0c35506da0dac68b8d411f9e34da059c787200a034406787331a2e0164059488b833a14d444544d3999a11ec238813d22e604fc6758cb11e82145c64283b90c46403c3789140814304f40ce8d4b0c46403c3768d5480ef03bc3cc87b7024e049403b84d301421dba113c13f06da14bc11340db893e036a8b9cccd028635028b8c4fd028615a28b7c5651f0239ba8b6cf5905d5434e02d90d2a2d7187c8b4c47b08e20ee2874c49f21d23d547f6453386aa14ca8b3c017003214f48a95165818230928acc5910a920a2c148851122b2410c80f86970489458e2888582a2c30c341d9515f8c4e16028aecd0919de41a489a8d58993332a464c515b8caa190a8acc0f702aa454a8abc0cf01d545561bc83eca2a7144414884770b22410c27c86e70dba190a7cccf990bad1ec63d88074823b00e408e51518dae315a8a7c47b08e20eca85ec04f2179453601d85dea29708dc05951498092) (ReplayFast.packedGroup 6 0x475616c8242a3a7016405c4d0983b234228e8c20b0a3a4072063c7a51f96031a8e7d08911261ea461251cd8eba208a858c2cb0f9242c28e5c59d215d472616082ec83330b0c7a987d503320bba8e3c43d1eb9471625580e0848b1a7412251c3872e0c5a8e0c2cb0bd206828dfc55d0c3546f62579090a3770b241658a92a36f0b548db51b988ea119c1f651b78ea2348a8cbc53d232d30a624e8c28a35317fc8d451b5866e10628d9c703165a21ac25885451ed146c604b8c4ea35f1d1c41151ad8a9218228d5c4ad0e7a1cec2ff8d38a353180c89251a78a861602873c677012e439a7c8cf910f493f9e19c83b68cb30f4c34a8659204516ee2dd8fe709f1469611f8d4aa347181c0d74f5590d6352c36c876c972b0b3424f8f5522252e365ca867d171946861a68daea33f0764120519d8c420eda8c8c2b12321466e335820aa333403c2c091978a7e1cfa8cac337094e0eca8b0d1611b25464e28885131e49464608885130415463e2f083b6a27f178489f48218aba1862267c4ad1042133c39e518d893a0b3463b80a31ea9462e165908883ef07dc14d518986023a6a8c3c16f1fcd46160908d88a307076434e8242a30316ac5d5517f8a8a41cc359517d8fb208828bdd0ad223a1ce28bcc08b042145de34e8b2ca2eb2cf40908b84a2e7126c6594f6585ba3d928b8c09b043d45ae25382db0d5a45428b4d0ad22c9459e24f8fec80c3015c030441da23a211409980570839459642283b6a2c3361c0a08dcca2bf0b843a48d22a2bb0aec175484d89620b84426510da21a2e5a8acc2a30e21454e356873ea2a317e439f514f88b61ca28a5c7e305e1451615089bea28317243aa8930833306643934cd78562335c10443a390d617c41d1418183020a847c2822ca27f19dc39f5139866e0dfa7b4cf690ee944d614481929a4717e46915131895a4242887c5c71c0144365748121169544162f090f58cee352a878c337076d439e63d8f559eaa03621fdcc7b07f6036286cc4af21af17f484850cf81f63f622fdc5fb10d505ae303816aa1831c240b7829a8cd30ac40888669041542fe2f09096a163085c0cf50ab8d3a410a853c5ad02c605f284fc1110cd2083a691c4ad0e7908763a483e4833309dc0cc821c986b348c61a508d80ae04da7a2c1111e89421e15f916d1849298615e82bf14c142162be90b0909b213402b80e0a103027c0645043895a1cea820c28f0502082a537cb8d013a29ba811c1dd0c854076105820d007204627ffc5ad16213fee0ee86591fa106c62428a2482d70b7c6a5816b189e06c411f81ae9fcf0e442cd4fd983b600827d9c6690de93e56246831d074f0e9c1f54f919f96032a69cc6ab1a713dfe23983b29ef7152c35b407f9eea01fc14d4f73857e0aec5374b2f857a0aec5974f6d83ba0a6a7b1c30b061a0df27a2c3210ce614927a0c4e109ba1ada792ccd704213c1614d8f7502de13e273cc30f22c1394e02b884c9ab745b47f64d59856207cc867401b803602e241ac835020d355613b819e9aa3025c10f4d4b89620b8439f4d4183e6064a69cc6a709f134de3a48afa99c311246704d238d3a360268bc5e110d5342616c829a9a0b028c677c49d01b10e9e23983a699d716ac8864ce1863a0fc237dc4490df504c627c86970262090a66bc28f03251a860fb81928d2f1a5c35084f899a3074410645f38be617dc27c4ccd83b24202664c4a70771213e37f884e8d1f0d4c347488b809a222a022c62b00893316297917099730a8c898412b86a604aa659c2cb21e130fe1c58c3e8f1b14a43c646e589fe1b92348c50d0d2132c602390e6995b00bc7a24ca1806e42aa380c0851fcd163e380858e83af03cc0eb4c7b893e31ea63bc2c718ed3276251909092630acc4984821895a208264dc48905ed0f8e29083e2862f00dc18b493382a624ca64cc52122690bce2a082f290630d9484f405380a620c264ac2a31ec5324e7b68ffe989f12bc6274c91807a429a439c05b10e5323e01e8e52990b0b347ab8f53093e31ec06c8677012e106a641c481078612e2640c8870f063faa63dc2cd0e5131e6096904098ef126c7824c6389360b0433e911f05e1314e25282db0e75313e16e80e09897125c25b4c3f9f220ea261cc4ad05c21cfc8828270986b1db457d4c31813612f2616c0af00f530a67ec80d8842f3d4c395872708b6085c1774c27877211942644c25893a027406c4b93896e3f343944b8f85823dea596c4b105c21cea4aacfe1097124c6332871c924b17e443548218c061a6439b47b58ba63802267c5ff09f10e9634c84ce87470b84258886b0e7617d4267427185c23dfa111c3a3074a11f2110c22304e208823cfc04721091e567c48f248f1b13f43c6478b891a0e2c43246e58a561afc2b5469183d6041a347c05502550f8e0ab9134877b055c10642d1806e39e2093c2d1024d0cce492860712a9066e287803703350a5601b850f2001066e80387b5200102ce238828b052211dc32187150e7502867ca871280ef094400a40278a221bb48af401980a2006401340458e2a008e17e87648033028423880190a82008c2f0847b07650066022801900ee21643148511027a160437683e280ef00643148511027a0a0c23484cb031a00e405e819b00ee0a542c086ed0e3e02ca14ac6290a220a520cdc511031a02f4314819b052b)))) (q (q (q (ReplayFast.packedGroup 6 0x35fe72a8d7f028205146c44d7f9afe050c7284e559cbe3a5409f8d9c9b0739ec6c18141028a36326c1cd830286395273dce7b1b8204fc7544e33857a21ba716c28f05020842700cf5722951f4e1df87d29aef120c2408bb099171cfc7b68f7a96933d5c7f64a939eea3f6414d4a8f9ec20bc2477c1211d2121be15190ec8faf16cc65c47a788963f9c1dc83b70d6e11cc1ba865f07e51b1e40784ba8caf10cc366401b885210cc5dc40138026006a06bc2c9019a035a329c6570ca51ae61e091be8ccf0b04234cf4f21110ab6247922684c33d3c659425385820afc54941ef93d2071423481c904a62bec2568ddb0bfe180c0719273055a28e416a873b0cee09844d386b90d4a07bc157898d0d8e28ec3338b4a83df0b5439d8677134e49cc3d387d70d8e07ba3ebc2d50e761c1454746c78fae28f235cc2d522f61c1400a8a6f11de0abc35c44698392094c57d84ad1bb617fc07182d5055a45ec39d8705110a0be400a8a6f0cee11a435cc2fb191638cc6bb86b9027e04547164469949e2ad493a8ae0855b094c256910910da28e40e48afb1bb617fc30180e305aa1cec33b870516920ab44d3898d0d8e1c2c234924f243d1b1e51d855f147a1924363886f1eae27545178d55859230925a4ca390392094c2569109134e2d2415788ee9693072412984ad1bb617fc3018a3922120b5439d89a70e0a23bc547c4691eea487a0f7caf5169607bc5a448ef947628f40f789be8f4f23b44778a55151e1f0c548472da3e622420cbd1670f4e1f342f481211aaa065a129c9e904a6038c0e281bb147228fc4c689fb137e1cb44ea425384a627a2234c469245e00623e1c48f1fd21c7a129ca3f0376071407181c9147226344ea89bf134e127c0b180ff054a094c51e82af1c0205f491087c284a7269c4df80ff03de499c1298a3a832f0b3404d8196a077403c29e903aa4cf16b493347d78dfa0b244fd89bf22e2074c92987d6a3df10bc04e91db18493de66598f7919d5065e8f7916681af3d5c3ea82ef01ae065c10d472d8bd2127c06681d3058e1bfc9298163111a1e8c396525b879a32123e5cf790e251cb63e5872d24b6067a35cc00b001a05d435c4a879c7229be5438a6ea4ab0b1492a527d8a223df233ac5210ce946065df9181178149ee1709177110a02e293cc23704bd49de11d9276a1530aec85446618b9e198438e4e299c52442c38d5277810a18fc0f1527583a6301e1628c06a4e703344c652719e9e31da937cf6110f92a3e52781ef151d49b615a907a86870d0c02e526b828236ea934c4ab20cd481e714910b191e1dcc90352679dce442c73152659eae3092063c2c7093e026c06380d8a4c70abc83d52518b5a49420f8c29f03e149862d68c94a4bf14bc29a8614a4bb129c642525b843203628a7c0af189d06667a986ff229e066292cc29f05d948d615187129d673d4c91a845b1d65495e34a83d3082d18f62a5863ca4ab1e943ec9170a4a7058c152827aa4a31924387517183a645c28e7c3910bb1439e16691ce98f33d6c675412d85ae04b4166849f18f2439c12141e79f0a09ec0f3817ca4033ffc5fb8b210b5e30527ffd2010b563ffa900d201163d1ed615a87b4a49f3dd415a8972a49b0ad414d524b85b612b492285ff0e7d49262df85cf1a71491e1708705019e3dd49238f8aa46f1a6c91b52478b7e46ca840c42f2101491625684f91a72180c39f52438c820f540f15203859a480a8fbc1df04851e76230879c8c870b048fb43d787ae190a920c2911c5d48fe14f91c8a46b074c91a523d866e0e0a91dc2a719d541ee247907aa47313743045033813e40ca91bc43d20cd48d637f867f0331036e06d87e2a4670aec1608b98a4633d4c88985e1035d48be2ce9118a45b198438d515385b6454a915c54109f148a624885c705ed489e331871aa44b1d0c49252238e8245da910cf531965487e2478f689c0316742d78e011449487660b8a2ea4371d3439d50ab85b642aa90cc2db0d3a1d348215217823e067a819c2c70d1a40cc63b4f998a323e6290ac517023544be0ef91178cae38ba06dcf5701b5199e324855f1dd6199c76f50bb8156445a292c3250a4942a68978f6e9a0b188c4354c17858a3412605c03d2151301e051849d043e42ec06c4b8d81fe398a333c5130ce9194e33384f88bf71d0c2fd464f8c9e2e345cc464f8c9e305c3418c0a8c9f19fc3468c06899b194c266864ea4270a840be43bd877a0842908c2b323a21c8a907c2b300224494906c20d0072082a905c49f059a0362904c2b30ce2123c39140db859a036a7cbc32701263e5a903c48d075a11cc1f9520587f61f8a901c2eb1eb2459a900c5b317e547fe1c5860707710e3e0b8838ea3fb145c289820ea3f70cdc8fcc4a720952a1e04f809b150d13be27784e70d6d21d628c85d68fb71f6c43a51f79e9e1caa8fac1710b8947ce3c08614a3e30e4443251efa176086a8ecc20923b204628f6c51d0bad428638490a08c0b180430284f8a3d70f3421d91e9891a0c741f551e78a22160427385d6814b02ac05280209edb1c1c7b64fb1891a3ec23cac7951081479617084b10e7e478e1388415076d3b963418ee4a3c3206c20051df9e9a477615082eca3b71e947e580c8a06b0ee41db839120690fee24f82cd1eae3d4c1fd510985b644228ecc2090a4208328ebc6770841) (ReplayFast.packedGroup 6 0x31c77385ab074e2f42063c6770dae1b4436e84fb0ae6145c28885151e7a1b6c063900d20f21a8c34e8b5f05460b045b3894712920ba47618eeb1dce398c3f186470b56167c7a983170e4e1fc42f3877096cf1b5c36d86d10dba15cc2888515018e3cf483c86771ffd2d7e5b38fff16bd41e677385ab074e2e8a806c1e509f63b0c7738e630b5616b401b900c9fff0b0424d911f244d2b3636d8acc9e7b15cc2b88a1b161b1b5c36d86dd0a2a2b3695a8ed8818f145428885730dba1b4436d86d7159a2c349598a1f1e7a4acc07480e300c610c42168c0915221a8c34d83f1172e306404580c69e7b018c6cd4b0da57a2c3428a85110ae215cc36e86d10db61b5c0e292b3074e3cf407492009e7b3b642188a1a9cc311cc23283ea9633367c730813f1d2d2c3636b86dd0a223b9c36b86db1ffe1b442b985110a2a4adc2d681c520f22c6458784291e7a2c3295fc48d07d52c66218842d1e7a2c627ffd2b70ae215cc95e80e90b5a16ac7ff81c508622c2a7ffc1c51ffd4af628886dd25771b5c77352b990e61a8c1fa52b78dba1b6c36b8ed8a56b368c1b28ec2959b1b5c36d86d10dba15cc2b885110a2a15d495b8acd074f12341d34acd81d24ae456692b515c94ae695c85ab1dcd4ae656392b515ad4ade36885110dae15d42b986dd0db603a49598ad115d24ad62188ed8954f16bc5535079891241e42644f3d891a3cf2959c2af0e394ac621984ba99270a7c2d68c92a267026c16281829ebb121c21c8f5c9a830ac41478d40a14744cc2ea870921454abe0e9903281b7036c17852ab85464a2e7f18c4a90e321c48ac50db854616b486d91dca4cf199494952638c2e1e0441651f38b8e45928dfd1bf05d51d76157875d221d46fe36387eaa3071d6493151658eaa0ab2852c5cd0cda1c8a6cbc2cd21112b0e3a3886c8fa7125421384b68d23365c1db463b85962e4a09ac1350266137431d46618f060bc21ebc25123050116371804484d70ad433041b1890606c2019c0330d2107860f083d6842f0b1c10b40a189060282103c1c7214a081c102862b04d612cc1289266884b0c8c044802084d718940e581bf040e429413186ef0db21b8c3aa862d0c56081403e9023076e0c3494d879d04c612cc17b80eb019e12bc1dc8391072605d43e9929721260ae406e826b084a0e1419d8ac3085222ea805c429127110968bd90bb05e246fc3f28f5b084a402c1df9103143d402e21489bc884b288c2128a148fa712cc07584af07720e441db830d00fa1e748b2900b1b0622743e98fe7070a0c8427c47d3a2f61f4c72a890d05e23fcc3f58497101e288456f83bf097542ee2188a04a14b0bfc103c1c7040d3f6615d8cb8840f18941034bbb8d46105a598c497214a12da55ccac5156246345264207837e072c316862b039a081490484b30ece1e7417b80eb040e2ae43ce807d076e0c3425783b907260cec1c290d3192235fc44e8ac38cd60c8c7ec83ee957312cc2248766921b0b0415e82bb1661081e25980eb095e0ee43b383b721a601f43ce92af040d1f4e5628ac3153a2ae455d84970fa5081e486809117761be4103928a977745ec211843d2176474c82f82b9177639547f9849723e52eee8bd8bbd096e209c4148f532556284c4f98c7717754abe259866b0ecd4ab66d4835f1b814aae7ad8a072553440c4db52a7895e0ee2952c4970932125454552a388de0ed2950c3df04194a7e15f8c24a53b015c81f529b88de11e41dc5299894e10627bfc46b1efd3b1602c83448f431e8425c4ebf8a9e13e26cbccc9068936560a2813f1d450d366ca834d1b2d16ee75f834f1d8905be27c816f0b7508b63898f5b058208b285dc1d905b242ec8cf490d88e6119448683f2a52f11cc23283eea52b0dd41f9528ba51632ac82f529385661c8a8dfce551fca125c8df50a5a14a209a948c49721f54a3e11f807b22394a361c983b4a5170a1c13e820a826f42b409b82d90156417a944c49705823f92943c4bb250b3f84178528388920e0a940c2c1109d49fe2378479076549d600681db01224762939c093021e00fa933d2090ecd02261e88088a2cf07748b3524f86ce3bd2684c0cf1a1148be2e49208a44f0a8c8e452218a3a177290fd10313b547de2198bcea063144c28b820a92ab125c4aa4225a06208928f9c2f10fd6203c25b91bf892a28da7bdc67f13f139e615991250e452e4e24b8b92840b072c1024e338592060a645c0f501ee057a486c7af041d1e9e195800f09f108163a187510e9217e425684b3212245ec31681bf038e38cc7bd85f9095a0ee41c9839108f6119423983b71cf23f9c21d833b06ea05d486984ad0bf21d0c3a8874901d6352c1388c8b213208140498091040600846bf889c840b17e425687a707e639ec3228673040a13e46bf890c9c6717e42569091037e071c7bd917b208e0edc19d8fe7095a0ee4232847320160e441c990d31cf2352c1389099070a35fc1918e3307de024444e80209c67191441d890d91fe243471989028113076c04442078f5e081a8bdc483090228aa8b3c65f1c5d43b6219842908622f5a805cc91040f0fb410383ea9fb302440104f0585623c127bdcc39208d3a567848f1906b636e273dc2db0d4e47da72fc39f1615395615082a31389322e6c487310816322a3d0c7a101b1060e24c818301b1362638281d92015)) (q (ReplayFast.packedGroup 6 0x39c41a3836d06de136429d8555028633fc07a85231d7e330a29dc6bd0ab2156c35f853b1dd634a22adc46f061a03d4233870908f20a64291863d1a55156635e87070e0a34042ac8faf1a19156635e86bf19b63bac685455599fe2b442a38d2715a2149c08685590ace15522acc7af072a0434648817710821f742ac858d0c1a16d22acc10d0aab02f469244d99ce233fc0868c0b0dd207fc7ed44d79ce210541a3810d188a30dc6488c0b0f5e135c2ad84fd09fe15542ac8c4918a2172c3358aec89af39c461b8ad10a8e3134237830d01ea119c38484790532148c31e8c55068e1ebc1ca810d181607946488177082a311442e84d709b230f41b4861118820f7c62886bf0ca2217c42585b51f89217607a8e71186e148c75f8c2f15a2151c626846f061a119c3848479053218f462a8415188a30f40778ad10a4e043460581e506d231041ef8c510d7e18cc328885d0ee216347e2c0bd189139c67e28e70a06f1d8c62c4e719ce2105607a851708293c5638387050a963c52738ce7118893f161b38fc48107020c010829708f201aa817c02b205d3afe3848707061a3afa810c3e1254104360a7810c82af1c1c382854d0d6104360ab810ca01b1c1c38286df1f5d3bae38387031dd53ffe61e836918813f161af8c3c9f5f152c20586b09e7b1b147fc46e989fe34a233ac7070e0607fc37486749dd707fc33a42ff85fe40da68acd1506aa3482738c3611a4132c638387050d621acc1fb8215107131be33e8d60959b3bac68e48399ce216da20ac7090e0e0c34915411d86b6012485b410d986632fc0868cdb15a2047466e85410a8e339c6788faf15a2151c678854119ce105441f87b7196231ba29dc6bf159a2c3220acad10a82339c20a836d19bd047608e815919cd04766198cbf008e0d6c08e90b7082b3314109cced1e7a18ac67d410d997e043466e815919ce1404619834f0a76011c09e8213023b182c79e8ced0c26337a086c7090e0e03d4186810d19ce145c915410d997e03d408e8c33008e105467a8539061a04f41b3810d0a8e33c441c8e751f5f182c3068f3d19d920e61b3802b008e423a086c539186600ac09e87090e0e03d427c851d021a33b47d788411f1240bc66f4415861a04f438484790e0e0a6423784670e0a32ac20a854b0c7a0d1c35d86b109f615d410a86bd0252339a08ec13d0e0e0a343828293048205646198cbf19ce3234297811d19ea20e47ff8cdb201a3f1466e854b01861aec2058ce2a01b140438387051cea15ac30586bd1e7a22248068cec9f8b14bc023883f0f6e40147e28e5a9fff2b442a28cf108de03d418584670e1211e414c85230c7a3374619815919ce04f48108fff19e5408627f868f19bd3ffe0618fdb87be338a41cc36706b6336c66e854b15a104766198cbf191a0564673813d050a0a4c83187b7107e20e408e836f06ce338c66d83e12542323a08ec6e519e6047405f8c7c907305646738cbf027a323483187b7107e14bc619818d107233b41b68fda9f5f1c1c381850106ce15ac37286bd0cea33ca41cc15919ce32fc09e8c8d20c61edc41f87b91f1214bc619818d19da31747ff8cdb10720dbc1ad8ce319ba0f7c7d78cf319e21afc2b3483989fa32fc64690630f6e20fc33b852f107215a47d7900d8c1a33c27ffc02509fa44f27eec39f200d3cf638487031e793ebe2a38ad119fd3cf60c691ec9e2b102c35d456789fa18342b34eeb9a1e0d3c62c4839997e323466e883919e93b663468cf49d8f3b1c6208d13069e3402763cec7186e0d6467e4ec786960d9461d488b80ce222a712c36919bd2d9e3618cf496bf337402a8cbe961b1b0c6714ad18e121c1c07a830b0a4613e218ac505072e0c52566c3df19e5251e1e185ab014120c6297856a900b0afc14f81d305ce035c3f147fb98961fde7f0915c8f670b0424192aa8f2f17a4427477b857e12647f247338566122c88046d185aa486a26ac38b1f5d0c5e18b84d51e2a0d5478f44d586b20dac78643179b8e36fc1a88db68233046436e86d70db63b641a38da306b23b1c655831682331b7436b8da30db61b5c36e8ed9062e046436e86d709aa3b1c1bb8caa89ab1b5c36e86d109aa3a6a368c153047d135608c86dd0dae3f7426a88050e6513563cb8e091da213546f440818052020226ac02521ee019c09e813f1cc6324405e81771dce0e7403a41198dae1b7436d8ed91b46046418bc0c31c71046636b86dd1d861b6c76c86d11dd6368c41887fb0f1e1fc4802802b062e031c26a837f0afa0c3402c823f1d36011c032813f018a398c71280f50072020c08c8021030a17122cfc03907e113566558ec70b3e054c26a45b78a7640822cfc23f09ab1ccc74d43178dba1b5c5664109878a0f0456b40c7961a031a080c7b30211031e06385750a2215cc36b8101055a2b42080c6d70dba145c73186d70da21b7428b8515018e0c5c08080ff018e145428884fb0dba1b4436b86bd1dd63b0c77387fd0fea1fdc42588610c9a13542db83971da10c5e27d86bd1dd63b0c7318037099a1dec3fe40c78dae1b7428b85110a2a3cf40638ec31dce398c2d585ad0335031e0638f3d0dae1b7428b85110a2a15d47618ee71cc616ac18b87f1200a167c1d38e9a8b3f0fd488e8e091d8e06a41ee8ee8874f04fc6d140c79e7a1b5c36d86d10dba15cc28885150d3a) (ReplayFast.packedGroup 6 0xd2e1a5834e8ab312b4368434f861a0c2c1a78da91b620d246dc434f861a0c2c1a7835506c23bc21a7c30d06163bd41a78f088aab126416287a089a70a8c3fb84ba8697134c186830b0695152e1b391a08a770db46d2434b869636941a88da686970d741a58dae89a70d9426940f181e203cc13d4533861a0c3c25783b48a4710cc214896a876717e41d94507861a0c3c1da44ff861e0c2c24683a889af10a44a544d3861a0c2c1b583591ddd10561a385110a7e04642bf43c78a8614547328fc086f7010c1b6806486eb140c2b44315855216b424187128063141c018410982122b941df8ad8844f164491c85d48427084c5738c130ac22f6a109c21315ca157456542138abe158c5ec412b9f16122c07540398a9620ea000c03919be00041e3410d8d3e105a000c12b021a0004605828505264082095c2ff007234c205ecb0d16ce34ea01ec2511f7500e6086800100720c5401e80bd1a3100f601e80010aaa0dd41e3403d862a084a01cc3150002043405e8c4919da0c54000810d017a3194012855515a2149c26b83c706f6350c01c8d4d0a92333c0a190148073043400080bd062a15541e3837b1a8611242918039190e00f4113812b028602fc6678c9705f6438a095c0490a6604ac27f8c6685ff131c17f431580022b4420a80010aaa0c5426985590ab614ec1c1455b888a0e0a29dc7030e0a112481b44d38002155418a8375078e30ca18ac31500020f1c2698ad119ce105620a8d1289a70c540008ad10aa6134c19c838289a7155400043c78002148c01e810d08ce11d4269431580022b4408687030e0a0c541bd8375078e15242ac853b250611143b185650ab61ba46a445658c2635222adcad9073a31a22acc001021a13f60e38c90878f000418a837524fd0c562ce800108f2119c1d587ae80030434738800100b619d214cc4330f6500062b28e71082a13f400084d70532340c0158507072e401c3fa881319ce1c0c38283c7079212cc3058d4905fa1da214cc56509fa000426b8613053233042978143008e331441f87b721ca317c10a8e71082a156c26b810d0e0a2b1c56f838508463c542ac8d0d15b61a342218ad4853300042b286131ce213f426b902f1f1221046628cbf0532334c3628fef062a1afc663900d19a91b162958cd5201a13622b2c0010aca3b1c683839918c915962ad856510be341a2b2ce71082a156c2b2885f1a85159627e802b1ce2105400086c5070a156c08687050a023ff43f88f890f6e21042b28adf1d8e14042b28e7109fa135c3c68ccf0a5e011c41890e5042a19fc78a80708f1b14042b28e7109ae03d475f85211a9e1b94038900d19d9159673884fd0002156c26b810d0286217c6768ccf0532403402d88791a9e01c46a6852b0d7e18442b246c59ce2105427e855b09ae043423c8ac710be350c0a18ccf0a9e016c43c869089fb13f461e8415187513f661e8c3b0ab613f442f8c488ceb21e494d4315862a1b147c488411fdd13f633a830d0002135c08687090e0e03d46228c4d186e13f42a3839709f21484628878d0ffa3f1c7f747fd988a14bc617805b10f11e3635f86c518aa31048068c328ceb000426b8c45186e308473787f51026183c68a463d8dda16021fac6c519e50a6608683310ce900d68348f811e7900062ad800110be3492000ccdf187a344420a8d21193234a47b18cff09ae043401a8cc307ea016c11a8d2b000221e469340018a5618cc28083030b1a1e344208f89218a00043fe4035987a344420a8d21193234a47b18c6119fe140418184d708ce11d4077852f006a137414c8d270b1a1e3442090c50c6634ac80683ea85331054690850109ae0a644208f8919f90a6629787090e0a159430581b50c1100d620a8d210a5e03bc2808303061a135c086870908f21c1c14c846f08ce03d431e803909f234ac63f85470c6600d47a88d26993304341988d0a8ceb19d48dc4c61987a344420a8d210ab6135c6308fbf1a4a3ebc64c8d289f5f3ebc66f4fbf8e121c0c9104faf9ec633fc381839f1f5e30047df86ef1a613efe32284d89f5f33fc28080311f1221043c68d27073e191423384751a623ebc37783ea9f5f2c4c2d6862517f53d8e35f86c51a56337c8068d1e9933043464c8cde9e931bbc3b24eeb8a5a14048b74ec78ab6217a738c479254534561ce83c890bf1c24381851d10bd013e0278fbe9a2714f493f4c5f873a317a685d1b90cea337a67ec03118c130f62378479065a0ed2566d01f0765217e0c685dc90bb0c043b2403180623f72425c5791ec50bfe37782fe8d671c1c382854d046a1aca3eec7090e0a06a48d646e98286336201cc039218d172e18087688acf352435f8d5e89b311d423383ea89af0d1c26c87af09ae159c1aa834f19fd159e61e8349186d135e1a384d90f5e135c61d8cfd06c234422adc47908ce0ea226cc4d70ace3b1c26c810d068e156c2c386eb1599159e2b384d707c216d62da8c3b1a220dac689456789b20d1c08685670ab6161a2dac5b5187a0d4462045b586aa0d6468f455b821a11e4233855b19220ea22b3c4d909ae043423384750ace302c7a48ec68acf0a14233829308ea19ac1f786f10419156e23c84670b960eaa26cc4d909ae345462244d989ae404461e835b1a21135e26b8e71082a0d1c26c8d030aab1ebc29dc10d08f2119c05e83aa89b3))) (q (q (ReplayFast.packedGroup 6 0x4438480331a3a012469f805519b2152407b83570aa611bc23a8d61082e0fe43618bd70ca61bca02ac357000232ec281814100aa03b46b0914720da422a076c055000232ec0a083570a5a140c2a28cb10d7a20c4094883f042a401419a404998b233ec02486df0d6633640cd80331a3a000465d850306b632c42a28d5d00a71a3c6984049833600cc68e80011976358462c802900920d6c0768c9f2026014a076c0331a3a31641ad8001197600a46b0819b0a5a140c2a9830501da1c0c382815119b2047482483750ace041c30582150432396c41c8d570f7217bc33e8679034e136c5f585a7105d041e0198d1d06b6000465d80290a5a140c382829707fa1a0c08391490f5a40021fec8390cfa2e0a083c1770aa6159c35e835b000232ec014852d0a060c1407687030d0619ec8a487ff1006069c8628843020e169c1ba81e51aae182c7cc42978e061c145f5867f170108660008cbb0e121c0c43a817707be32846874151800232ec28180331a3a33ec382823302a20d6c2968ad315661a3433f90712291066e0008cbb0183051462c4033875a030469f819b006635247e783e1193e322405f8c58806700cc698836d18b100ce0608d3f033623746b0800119760f7c1f08d5f19121b947d68032833708646348d311a1e000465d870908f2119c3818399052e0ea40cd8ac702ee072c42785dc8433343c62c83611a6103060608d0f04320d746984219802223746b080c1043235242a087090e0e0ff447384f887fb108c23384750a260faa10cc0011976343c29586c306c61e547fc40c191ee15046a488e311ba23dc2a78541124235846a486c319b2108c237828d052611d464f841b04960ff410c8b910182235c37948f7884623746b08001197611bc23a88f71a92140c47d9147107e1edc4998c9f0836418c4398cd89267237447b88fb124331640008cbb1ac2352428191471082069c014810703ca03148a68c8891f723dc4718d4891ef004438487070a2a13e44738d3106d63162473ccfb02ba2412472d0c320ba0faa471c3691a61237662c8cab193e33ec80680c31a7d235e1f48c88866b1514383870511121aec1fb833506ae04646a443ad8022000465d87090e0e31640a2813f1a92336407b8543126613e428a8d0f1a620d8414bcd0f1aae000465d829708f20a142338c6903260eb40bc8e5e918b0f3421c83ea91730a3c14082089137161c29f80c70b05213e2ed851b0751212e38187050dd61d923e5c7030e0a3d220bfc0ff02fd1e5e0069054873f1e5c1cf8def072e37aa1cfc39d073e3bd23cbcf1b1bea0e6477e477d937e16bc51c45fd8cfa43ea2b4cf57253d14ee2418c3a8a67129439b452385b61cf2112c1d30449135e16784d68a0f09347dc44ff892e32ca27ac2cb0f2d12d625a8e8489c71d1c6ed44d7849a437a249c2cd18490ece8b0813f028a3ac2186cdbf027e3a9a008c011061a0eda1a5c77d0e250c3e1a9853a802300442b488c480230d2c00884ff11720c3c1d985e1109e0b3416580e309c50d2e27f88b9061e0ecc24b849309710c3e29983b309fe178418784d7128a239c1a582cd084622e459844d780220c3c2fe83b3092e17841868481077e239452e91131662224c21187a901b2025c8fc84d6861f0ecc27f80110bc217f418788e711ba12041658b310846212c21988f6861f0ecc27f80110bc20c341879113059a224c3d483b5094e13d45988481188113d6211884b0a450ece00883b311ad13c694284b6892700442f088271ea6124a275c2c7109d138e2fe88dc897b1f2c88944938e560b0416585fd12410c2e15f91dc80232f6c27f830d061e406c18588c512be14cc00884230bc2226c46b83ff859a2cc2199ce811b590c2e27884eb0a0e128c46284a709261184304853300221784185830101d50c2e21184f109c60ffc199907b056a176445c871b0da60c2a1ffc4f109c644640d985d8866713ac27a86b1061612044b088e712b6439c4ab430b861a12dc4138f571ea60c2c4bc896106660f0c786430b9662444c185433392f2250c4b088fb12e212f41e183ff1e510c4615990fe86170b0447140118a660c34185837f0bc200442b488c5069623944a88499129e209c7a9831122260b24199494f8696253c2b488c5061e0c2c6418945189211fc1d44c49886612da188cf531eae15a4462830d061e0c4424c80d92226025c94c83b5095a30944b84011861a0c2c188886700220fb2620cc2512ad007e24885d68023007c008830b0622416a61ec2a319d530ee1518ff2986f0a7c8ae4c2188523fca609c48322652f6e256850697b331e43f24b678e8242aa586c35b1b4d1b6e37586db16592b7e17280ea95b310a404e818295ab08146914ad185c22212565cf431051257e241848112bd0ece186830f095a0eca45cc481117125ae05a8246929712b430483b68e3b0ad42e4871c8b770ad47e4434d869a16ec6ce485f8e8e07ba41dcf61226d204e84e86ce8ffb0a7c84347f585821fd23fbc2a3210d1e36155866b0f190836159820c848b076416d8244869b0d341ad83671d791fd614f84688f433be41cf8df28f1b0764126820c8ec70a8c8ae424183b2093416782408dd30b2c59846c585822e4a1ebc2db07ad12d67e684b48ceb122c2528745099115a6186830f20351596245855b894213221a7c4a908f9) (ReplayFast.packedGroup 6 0x48e033812321ed031e273825103b213a426e80c6807315147c5859100710d6e34e8c52869716442a38032866b41ec8b2827f04fa3f4439c85f501790cbe151913685ff127c1668f530e56178464e42d1895a0e442ff83b8852f1adc6c486b0802300443d3429580221092149c0111e0905be008816e850b004473c42498022433a11ac0111525089600887c284330044329421580224922052c0110149069e0089244833700449254157802218120aac011235105460089034826300442f941298022133a08ec011235501fe008807e820f00441d14105802234e2076c0110749031e00881308187004434b40c1802244a205ec011224d020e008912480cb0044813405b8022407a029c0111fd1013e0088720807300443ba4033802213e2010c011004100c60e581bf038e182c78e80311e6218a47968039006639f46488eff1b8a37dc1af81431d563b5c869858b07c63c4c79c8f370d7e3baa01ccdc51e5a3c747098df706da43dc3c4878704923e2480288431cde013c77f8f131922434c73e8eab0a5e0dd2018cf1d0396071c70980391b8a00c473e80291bee0e74033805280ab12a434d87368063324477f8df706c200c480c90f680a705e43d881048073072c0df81c700723cb43168f3a80733c740198e7d19223bfc6e2835f028640bc75587f121a640140278f12806705146e24023804600cc23c846f0e061c1401a8625077100de2418497069500d626385ca80470154011870900ca03dc01a8037017a047401c8052806f00dc09e803500ca01542a9802300b6020c37c92b91ce1020e00880f70e1211e4383846f0a3e3afc566405b81da287201bc011006a008c03280f701823afc28f80ed00aa04740008293050a082c2a980370df22d94063803b00b611d4439846f0106106a01bc023018200dc6558c8d018630ca060c023020e004402a85030046019402980ed0e0e1c2407b80350182147c27c854d006e33d466e83f9065d030600880550a06008c0328053006e00d407680f7023e154c00087090e0e0a142378705052611d410580c10a3613e4293854d0ad6105c37c883f17ae2b3c5f48b65200a126c0978cdd083e2dfc1fc82c7044903060118ced00460154281806500a603b466e90491082069c0828c5c806f008c67140358046338c076806500aa008c01a810719b6014c66e8037028a30ca029c70708de1c1423a86bd10c602f201bc50300a6412201ac0230002329c03280f71d7e03b402a8023006613ec66d8c33006e051406080350c5618946768cdf19e20e5c29490b4806b00dc06084fb0e062f8c3ee8cf10a5200d473a90b519e6210428c81a719da16cc14a40c18c161f7467885290c1a00d4676851919e5019602a80230182019208ec3f519c50196011805500ca154c000815f134101960008065194d03b60118055018338946714065828232fa02ac02318660154019862d00ca0c0442540658046000465380550066008c0768153027a047409481510a8200a43168cf3197e011c060878900c90306008850d0e121c1c3818f89034e41a48008cdb02ee145406084f919da25342d6895282a300a466e8cbf16be4252094c055006618b438187050dc2217208ec02319c60dac66f40ed8c5a3e1c2c3889b0dc203b4083811d0b6a0dac1b082f31a010476233847519c60474093c2f307d5047623a846f082e119c67a8cdd07f22b24061813f07d6323465f8057078d041e0008ca681db0004020862d11363e1c076851505e6160c2a185b5020e04fc65f410785260a342a1824308ea11bc20b870515a62b2476c8ab281db18b42c386e11f0e1362063c001194e33cc0f58c7c8183144431385d680ab008c6734049995a406487940238066015401180492535020692987e480931c0c38282fd0c4a1d943e586bd0dc61b6423c846f076a000438487050a8e18240ca80810092030462a8c2b184630bc2958503009a050409340c18182140c014814501da20fc06387b70f3e330a076c8310ad614ac66a40c7907e210c3db82490f3e0dec63540c18002328c65a8cb702861e7c80b86e4809300046578ccb1a8a31c429c804d188a04fc02440818102348469a836b188902067ff836d06de347a02ac033253618943ee405385a22102011c03300461504376846708ea0bfc0ae88e480931e4c040402380661bb4381870524fe18840114033875a01240198d1d18b20d546984049809235240198d1d19f61c1402983f70182015466c815502ae2b4c6378ace80ab33ec0248d4902ba0152060c6dd0de235841fc8d3e80ab00440248d4900aa357429e805307ee00cc68e800119761c243838705120a2b4c27c84fb0a2a343c16887b91cb6085434686bb1ac1015601985e124fd014e019927f0022014c0248d490066347467d800119761c24383846f08ea14f40ae890509f213ec28a8d0f05a21ffc2db8cd91952108406386b280a701246a48cfb02ba2b22024c0331a3a000465d8503009234fc1ab80531ac20fe4361819b065d014e0008cbb018201546ae80331a3a012469f8cfb01da1acc66c80331a3a01546ae80011976140c02940ed86ae14b40008cbb0a061af42b5883f200a0f7463a4055806634740248d3f06ae14b467d800119761c1c237870508ea015466c854901da218c11a86d50d7631646af83f7028a4524836883c81db)) (q (ReplayFast.packedGroup 6 0x20f6162917090770ad4923411d85b60472083c749020d034e3c5906501a603441a08021064e400a41cc4a9099e1cea271c2af05aa1362212c3cd0876109226cc74709b2138a418c4a721ad20be3a0907a90071d0c88747ff85aa1d3444243a58e8a0e923fdc7032499066633f81988f6300bc3d890008fe30a8444f47ed8a1e00aa31ec4ed09ca18f23eec5e100f907c60e981f0845703e407a822a8fa711cc1d884168f8f0f348da4373865a0dca3d9c2631afd1e261328263056634223bac2c1057a24aa39ac8ad1196234c63188ba88cb1ccc30242f581ee03e4232428d90661e0c7a5422b8ba6064a013c27d01f203d40c984f309da06ac03e83b70eea16740da81c105ea0ae4146828b04fa139407b80f901ea1cd416d87890f66009c2c0876b1afe128c263822f0456106c17887e31eae3d4c3e3889711a6445445047b3921623fc46c890f008b127c3f68cb2804f0ae417a81c1036a16743ba84f309da06ac1db873505b61e2403e879d09ca03dc00b801d008a009c2c186d7066e25aa022c2db05ea0ae427984ed09ca03dc27b80f51afe0114377825105e2360c30287e30ed23d5c7a985d307d6004419b87c70f66236c61289288f8f23c461289648f671ecc8b9842912e91ece4b684ff12c51e2648f8903127a23844a0849f0bd232cc44888930f021ea430a8561126a0cdc3c4473589e613b427280f705c61cd41dc838b0baa1d043a285810f8e247c481893d125e24ec49b87b3127d1f1e27684e50b0203dc07a826305e235fc3f188d9120224247ab8c308f670f0c090855f1d451dd62ce81b5038213cc27681ab05ea0b6417084af01ca0ee41c588a101ee1dd4481893d125e250449d8937078604842f48ea48eeb231c46988b511820f0c5c7849711811cb639691128dbf10cc82846d3890e43222f7c74b110916de3a585ee8b171b7c369820e88d3233c151858b11961dd446982c10b6e11a445d45b78b6e1dd41e684a111a6233c21c82a305820bac3f18c8501ca225a3bac7b311761f4c3ba88a9057616dc46782a305d61f947ad80cf0e0a1e2c45a8ceb0f8e231a3e9c7b3117616dc25288cf0546225c89b87e508720f347ad87cb118e33ac45a87d3089a472c91a47d3a26e1f8c7ab82bf0a3e3fb404b88a90d5a106a3e5c487087212943a784c88f67233c15187b3210e225a3e3c74f12491ece07285b68f5b12943e345b7919e162c46588c1090616dc45d87a7a50a1f4a2dbc8cf0b16232c46084330f66234c15180f701f616dc454877505b61ab444b824b057e025c3d645b7919e162c46588c10b6e229421987b311a61c14241876322661f9444b8f5b019e1aec158889f22061e2c45a45b788661ecc46984830fde1e9c44388970f061dd43b188a88b17233c2c588c70b6e23043e588d30fba22a43d98423086210a445888bb079a1a8c7c947dd892e120c15187630ff61f8c211843108523d4c45888bb21f60f3433b8f928f97230400b801d0e92194c44b82e1165a49ec8bb8885115222ec04f84291c721b7c723465385ca41fa2dbc5b70912111c31345b7916a06fc4508c812206071c44f458b919e1f2c30282a305e21f8c3f28f531eb6162c3299235089a111c0728897057e421c28f88bb012e12842db90668b170bc43f28f5b0fc63d4c7ab80f901ea0ac42c5819304a206d42ce88a9114248d42268cb31fda234c35d88968f97233c460848305460bc43f28f5b19d648d48e588b48f871a6c1fe47b78c5a368a3d6c4990a3d1e9e24182a310761fba3cfcf830fa51e5621991228f2710bc34186c88d77033c35d4789984a24e236ec6dd0f1212c43ba8793089a113c24088a1117622d421982bd05ce1f8c40a904f04e20cb404b84028f271f4c45d478990661e0c17582bd11411dd616c80f701f602bc65e47659eb6446a2f9c4390be51c8624c84330dcb120c25b46dd853e0a8448946d5892e1caa361c6ff02c617a485846c1863a39847f846bf8d92427417846bb8e0a0b847ba46b7881e112a359c2eb213a1b32358c0df209d028615485ad078a028234cc44521911a3e347891d123616ac48b46978e56183c25c468f8d1e25dc2d7895c8d1f16cc2d689588cf703dc00b801d01f602d48ea80b88ca7233c2d6889e8c4f128c3af84c88c1b09542be86f88c0b03a407288a5115a225c223829f0c0a17cc84388ba8c0b0a7c223874b098244dc84388d30fc6496c45d45f3890e156a2f7c4a50bbb121c22384c887c71d5c1f145cb89e6139483d82ad056a17622dbc6770d3631ec46945b58cc6471a20cc417083219dc04b90cc8b4f221c3c192588b3712a491b458b81f603d48cd456b8fc6113473b45678d5a3602232c2d7035d0a2634c8693017a4592140c5b905121cf4230846d1f160a042cd428984fa0a247c584650b350fd635483f48a9b3b543608ee28a5f01644334529a1ce2e82293c4a7066e413a28fd16d01b113ee3f1925889f347e41db80970bc22e52273c429096d136601c873a87ab0f54053841a899f1aa4352803288f3181c8f18d8088cf0a8c86e4425866e4a6220fc3ef229a0faa1fec3cd1f250fd6254873687c7122c86443dda3b603621e3c745075b0acc38f43a5894a122c39d80390e790e8e32488708323180c2ff803280930d8402441898312064414d4375920e246407f892c805700ac1b080472275) (ReplayFast.packedGroup 6 0x13cc10385d7215d0076180801d09a9119615d90da88c3120445687f1118e0f0c3bd8896803b11843a288e7040e009c23288c1039e1d0407582710d760acc38b801d1916097c45686dd1195007610384ed09ca05742bf801d076e1cbc33d846988760ff200ec00f003a02540d68fcf07e11186103802708ca1184234846f88de22b43f8877505d911be3f18f53118e228446984ff01ca2302234c02708d11186013846108d306e444e4461840e009c23080eb09161d5c27984ed0c121394007801d09ee131c1db807d241202541f68011066e1cd2232c46101f203d415a819288c313cc27285d907f3070444e437589e613b41db904f035611bc25684a30f7a3dd2156c93d12760f0c49b4027840e0ab409e8301004e073c1ba82dd05ae03ac1fc875709a90fe609e84ed09ca03dc07a85810f650dd609e8207055a0c0401381cf11ce161407b80f901ea06bc2f08375189e03943b4876b0e060fe47ba863d0dde0a741598d8304b630b423088c11176234a1bac13d09da139407b80f501d622b4234870308ca3dd42c082b304ca35fa013c2ad040e009c180850b036a081c15680270602161427984ed09460dd48488c9b0c12063c8164585827a03dc07a88590c7a31ca285c13d09da139407b80f909ee03ec07a80eb019e417c3fd87690eda1c1414983f90c7a1bbc12d8d83185a11a4230d00b12750fe609e84ed09ca03dc07a8d7f0b061bac36b83fd0cf50dd607b80f901f603d41ba88590ff613521bac13d09e6139407b80f901f603d431e8c730ff617540c982b10c0a0992156c2ad01ea03dc1d984ed040e04f4272838b1fe2160a156c20709e6139415685d5027a081c27684e506ea172c2c043a79d360e9c731437581ee03d41d942ad855a03e407a819304fa0dd415681b5027a081c27984ed01ee03d41d983f905e60edc821860886eb081c15680f501f2064c13e82b107f213b409e84e501ee0ecc2c086050b0606d40e284f3001e00741ba80eb165a0254304807d22aa0eda1fcc4ed027a139407a80f7076604642c0437589da13942c084f308c21e7430481190e750be627284f30bb21c0c3478d56855b04f410384f309da139407b80f5076616042c186bd068e161438582ad188e124431483751cb2398c08c86e70de23a34745871f121618cc29c82f90a16073c7338ddf1c0a06541798067217a39aa1bac6290b0a13b4103813d09ca03d407b83b30b0213cc1568c4709220c4438586bd0b0604fc74d81190dce1bc475d8eb9121618cc2858e9d0a4e0bcc1ba83f91d3d18a62c284ed040e04f427280f501ee0ecc2c084f3055a311c24883110b06361c6d181190de237544858f9b0a4e0bcc1ba83f91b6d0ab62c284e5040e04f427680f501ee0ecc15685808b0b1394103813d01ea03dc1d984f30bae1614347823105ee0bcc433458581ee03d475a8e87027e3742103c789040e23fc0e381bf0c52161448888ed124d1ede07b88fa8f13081c47f80f701ea18a41d982f70c461e722c2c20711fe072c0df84e501ee003c07a86290766239431183b711ee438448c8913027e242c2c28e9a840f0734103875b09ab11a44564207840e0c360e680ea840f23fc0e681c7039603dc07a80cf0f12039418686250c5a4a6c6bf8207056e135412d4207840e2302186c8ff0c5212bc0e581bf09ca03dc00780f50766188c1db909111ee438448c830d1226242c2c28b191d861edc1b08848923303dc07a8e051cb2237c0ce8926922703d407b83b30c4623dc31481c7037e0c3448988e511d22442489c13f06d63ad44248e9c921703dc07a8ead1cfe04fc6e3478991fe03dc007801d01ea18a491487890766188c3ce807d076e3e2c870827d0566417c04a8fcf07d91e2638181cd039603dc07c80f50c5a1d543c48d7e921316cc482c48508cd23fe0e5889c91f73ad47538de302f20e7448b48f781ee03d475b8e89027e374a478c2a9220616cc7c648ed81ee03d446f88e9027e3ad40bc8de291d335ac0bc8dd091bf01046ef839d1d0d18a607b80f50c5618a41d9c3b322c239640a18e8285eb0e2c64e82f5199223b446f88e90d1a4a42473c0f701f20b7c8d148e581ee03d48b08d931aea188c0ce8dd28f6f03dc07a87b71afd238e2438445099123862fc913091bb0ac46c448db812e475a46bcf571ea6482c8758c7a919f0f3421c841a8e6f0f3421e84a7067e0432313c4870c4d156e2488722849342b488e8736847b1d7c2ad4239821e0922025c23d04720a6a003c04b00ce001a424c3972386183c7d144d585b23dd21e7c48f0cc61d548b285c30b721c7c379827f0ada38bc01940b9879e1352006c5130a221c6a004c00d001202e20acc53d0a2e056442448c585522a3c389456b857e47742b590da9177125c32148b1814a313a19ac32107090a263a082890cc60cd242ec6bb10b91f4e23687d2831300040c445fd892e17f22a5c0cf1ec90d7e1af854a84570ad41154699890e1a62140c743050122a630e927c8b6b123c2da43d589560f52283c2cf0a0d229624388c4848b0944122489f892242921adc74b06b5079e15281e690e31c0c7b441978586065a431c6ff2161217606791b282a3129c0a84181857a060210bc6ff042d04de2a4813682df04c40b7484f854a4942425c29f2151069e16d81a69087003c90748418002356241fc2a9214d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140e0718898874b0c2418283a488e31d1441143038942233a17cc30305f222da1b8c7570be50be6285837105f211c427bc02301a50dc61b8830305f2008c1cdc0d3116d0dc617c88bd085a22ca181c30311920e6c1b8874f094a17e4613439b89ee0e6c24383710eb6432227bc30311910e6e07288d511a20e6c24f88988737121444c86ff09ed0dc621c8371073625bc211840101ca23e2238c40111790e6e1cd84c70872108c45e8401124a22621cdc303084610e44b380e5080223ca1b8c42306e2111c21c80e511ea140c4754371888e10e41cd430385f2142c2388423088e10e41818305080225244b483c10aba0dc4330880a88e3142c1ca84708b0b10e433a4401893a10047eb929e88e311c445b88d10da60be445983c10e8a1d5c46a88cd0aba128c1818305073610d41e68371190a201a28fc28b05060852287c2df042911c623882a305f20c0c18388b3116e33ac2d583c10fc1142e072889885f3039417c88988a13027c425450385820c24182849b0cfa478484443a5874a205c20144e58c8a1c4c2ce8f9485f30be4222867509ca2352279c5d3215d139622282f90916432417c8757088a11841cdc8bd0dfe0e6c46642f985f21a6226ac44508c111be859919485f3234426a82f9093e235217cc4f30ec20b9423782f911990e6e182842f0736139217cc44505f2439c04b88bd09421f1a279c4d5115e235415184450982421c45e83cd190a13ca27bc0cd06120c1c22f84f38fc60cba276c2bf0a3d0be637e80cd24162e5487387a30bc20e94267848505f222da272c0cd06120c1c24e842f0eee205c20044d58e9e1114272849d09da0afc15188c9117a0bac3f283cd1eb61354675838b116d13b6392846e89cb1c9423784a5088a0afc15190870a3e22f404b809b20ce1ab445544e38d363e4a26cd1e9116d13568ca872f1f25133e19b88bc88e3121445b446f915e1d4c46a4461866e13e21cdc39b1036365a20ac2db042910061848305013a100a1fcc4ad22a10f7e2a083b687b710cc94343cf937e28f48818a24847b110411e420d83b208321d2c30706121dda1cdc44f089a19f420043978b7a00ca1bac61910ae444a1b3c48b0e450ab616a82af09220ab21a5cd9b027e39721a2c7eb101e1f8c7a982c1092e120c34b8cb886671d2c299431b8b56241217cc4a306350bd629f86d70afd003e00783ce8513003c14442ad801e136214ac00f09c50a1600788388457003c45840d3801e034a112c00f0695064600781908433003c2674039801e00e210ac00f0749031e00780c6840f003c14a416f801e05ba102c00f050906ae0078224834f003c10c419b801e0852052c00f0149055e00781a682ab003c0cd4151801e055a098c00f02a904a600781508247003c098411d801e04a2083c00f02390416007810681f7003c08240f7801e21c2076c00f01d9030e00780c28183003c06040bd801e02f2041c00f0105014e0078052809f003c0274033801e00ca010c00f004103d6281822a80ff1a6c6a54049853e480a013c2051249007e3168d04803b361400e8eaf027e372200ec1450282364200bcfed1eb23d2a008c1632381003e27984e5040e009c00e807f039207040dc800f0022007c2ec401181ee03d411880fb002e256449b8917124e0a8415e82ed0fc61f240248eb500223a1a024c1630b52183c0cf804902f2361c0158e668093377c6b587ed1bd9005e11880f511be1edc008839d072e37b2008ce191ba237f4783804d0091003e008807f0382072400e8027040e13cc272800f01ea005c2ec832b0d32048c46f87b703561a3c7938dd11bfa0ab41cd82f51c32010c87b84670f0e0aec15e8faa85eb25dc1e189728357048c00784e5002e0cac00e8699040e01fc0e082f909e617640dc81c9091e23047c5871b08c209f414183df095e11bc1ed873d07620e0c0ae81a19bd23b441ce8ee6824722d400bd0af00fe070427284f3040e175c38181b90342007427680171faa048c1a28c570f15068627984ed1296413a091c07f038216741c58395002206e40e4802709da005c4918915126a1a440b18181057a0a8417685e1004a1f8c3e481230341004603f81b9003a081c27984ed09ca005c27b8347004606ac008838b091a1a4417b8609095a413c1a2878b051634bc62b873b06da10546a341ab80fe070400e8027040e13cc27281ab0462007e00f8f9a835713cc27280f50bb203ec0d58f071c16399c6f6850902f20e74115c0670f6106ae07a83611b0e35ac4748399122d03ee6f980411c1e3be479380670a1e05e43d087b081f336b41998f2306ce36fa03fc02711390076180801d07f212441c58027040e0bdc03f8903037203e403f802712060fe400e849105ee3e6c10384ed09e606ac14581b90716005c115407f803a0fe42488f9b05ee0e2c10384f309da005c03f81b901f60a2c0d5822b87720dd464e8691095a12bc1bb876b05c6095464540fb80fe06e41fc801d09220bdc1c5820701f31c0c38c8f7508e2033c27984ed077218243a280ea80ff0fe400e849105ee1c641158703004e081c27684e501ee03e427b80fb039e23f447382a1121e0b0417687e305ea01fc91880cf11b10bd601388e7121e0b0400e83f9045623f415082ed0fc63d4c27984ed03560b7416b82f5212e24048c6890687f3009c1fc801d09ca) (ReplayFast.packedGroup 6 0x1082374c5e90dd1212e38491f08c130cdc8328337094e43c441c8e690c111086254872f08410d3e381848f10c9029e382834e80cb417c053829507260192423c4a922a50dfe1c1837f0a2a403a058c33720ca02c44234849866e129c1c19139232e420a357c43b106d1626270858887d339b41f487228163129c41c83b7076a39a421080b10d5e1822423c4a7076e39a483a842090730cdc4334837894e0edc1da90b30722151481248218082366409f8e9086970d2c749481d9dbe368c0a18e9a826713748304061908a42b4099911d00c118268968608868320742538f930682008c14d481d88ea490c14d47df890612045a04341a486105c20d83411f3d1f3e1538a1086c70dbc1b18da687eb180c1fa47c7879a10f482b46a590d62cb435281908f7f0edc43382d10c0604c4102846f0eed1c7633987ce8cab0f3420b805920cd0cf62198c02821b10f432c83cd241219543bb833d0219117e16082bb14e103de22f80f68d3f070c15a83cd036e41ec3df87c68cab10f41e6848f056a198c2da8fdf106e354a2a8c483142109ae21e9269087a1a7c3ef41c38e822b420dbc5c922c905be0db84a70b7609ac38e84630caa05bc091869f0ada0cfc2a8842100ae070c057813290370c8c1be4817866e129c8fd928d0181202e15a848f094e454c2ff860300a6201e39181730eed1fbe15a848f079a129c35286a90e5e1ddc20c87ee8fe3123c1e684a70836105c20f833f0cda196c029819108311fbe02987228f7f1da43df848f083d09ce6a58625165902c62548272815302c405480208d430a3c350424b83b2092a3f6c5d10b8200ca0fbc00103ed1f86781835f161a3bba032c0ad01820194035456f8ade15cc01947c7a4d21f1c7ef47df879a069c2cd87cf864a4afa3e3c5cf0b7e166a3dec1d30437048410d47b78cee18a23d5c3fb104d1e86222867489f73d5c27d479f80a64a5a3c4c59307711e1e3aa85d70c5d1de62408a228eef173c2df80328eeb191409890f50d911dc624084f48edf12047f246f1a2fa223a184ca31062a26f205cc705096202e418446bb8d761bc23b2c48309723e0c881476194663dec51b4753830a062c14d45758dae15d40c88d4a8e7b15ec37a47358ca2218437247198e0e02e203dc2c1057e2a2a003c07b000d1c5e03d876e8de301ec3ef46e780f6431226dc07b09b51b9603d87ce8dbb01ec3b846bb80f61de234cc16d01491a5e16d874f1a451a3e7ad86fd246a1a3c804469185460af417387e50dfa436c2d6816319261a3e22981e6852f3db414b44e589ca1c4233dc7c1029519862418acb0e4118f62af861a826b3a6c09a8e628c67135c94e85068c5349547f6411d8e8209ac08e4627878a208208ec73b0d260472130c2c104c1091e13282468c0b0af47f245d78af221a2096c1d9049e04b21a2c345244d16f622386268b2f0a8c42943d187a2474a142c4a9079a123c381871b1f1619b413e8283050a165c39e41df891e014c38d40b78d3a442423581df016e0f942fa85f1017a48b401941df83be456a2d3c00f0b8616e42cdc69f0d2a00ca281c08b0b6913f61e6925c89b30b048ef8cb2899f0c94814446f87a6408a22fc5931f15020e15a86a90432020c2e781111e490a062f8828088330e442df884686130c940c8909084df12b413742f98bc243c203dc2f900f6230a14ac4ab05290c1e2d3923484f313f46bf407b80f6108c2188433085222cc46688bd079a09e427188d484f3125c37f807b085222f41e68433119a10c4459842306120c1c25383371f26412c33b86a3012e22ac163845f111a223c3ec8f5f114e19ac26c84810eee09e420c445f866e1cac39485e10cee11ba01cc72f00710e9673083a8873716b446243059fc21d8a139c6ad04e6454a14ac0c101c109ce1d8842084df1cec39f85f90ed909b604b859a835749bc881407b85f2230c0d5848311a21c0c24088b700f6034c45e41ab85f2230c0d584970dfe0c24183826d04de038c457426d85f2230c0d5849704d909be1398898835701ec45e82f911860c24182830711aa12a42678899019a12640d588af05aa09bc14a88d10e8e1cec83e8d1b081634f214ac8d500f622f425481ab115e09bc17c88c3099e226424c850284df0be4461847f09060a5446841ab85f2230c46a84cf113201ec45e826f11920e6c46887431a4617e413e828107ea06aa1cdc49908bd09be46a82f9118616f425d88330f06133c44c82f911860afc24c870500f622f4176826f074a12041cd45bd80f622f417c88c307860f1445b85271165133e03d88bd09520be446180e3115e175c2de88c907860f1445b88b3099e413a2dec2e105f2230c2de8825244a2b543f288cd11a21d9445345d781c622bc17c9287118516f6912916b11a21d8c45545038dfa0e9222fc0cd060e0c2437e84830eee20a437243a586120c1c139c0cd20f901ee1d2809d013e025c03d426d86120c1c25b8273104e09bc136845e84eb120c3cf87ee84e70c241838ff304e609d483e43a58b7a0e9424a83050612100c28188af0cc22072200c48f05290e961828309092a100c40e87ab019a100406c920b04ea0e94240848311aa22bc45b88d1055b12b415645cb895a0a522dec2f911850836128820c80f7226403d88aa8443048411042f985f203a445745a9871a00ca285c6770605)) (q (ReplayFast.packedGroup 6 0xfe48234419a50a312a207c2bd057e298a1fcc03f077e0df41fc840f02de0d3c6168b2b143a0efc7b384810742125c510440f87f200fc1df840f244a30b450e84810866288489189f4881f0d3c1fcc03f07860efc25983f90eda286c61690f1083203063528b2d05c20cdc25383b504e20e4c20780c1103615dc42443f9807e0f0c1df8a1b07f230b48788419a2fe11a21fcc03f07860df4616841307f22902209c2bb13f90fe62198337107243c41fc8271012e180c16884a7076a0bac3f38fcb0192022c21d879e87f30a74150829f007227043df89ea877b0a8c51543a188663fca1c3c2bd05822d0a1beca07007e0df41df8a04851f110c147437d940e12cc075803f06260d3e21d84a7066e0ed41c990f123f60304311881a86270f0c506418385f22cc2058c183012e02c2147c3cd094e0cdc2bc8f9324ae0df4190859b02463d1a094c5ab2469042e15089ba81ef19bc32e8123025101fe15e87d680cb1ab4405403fa08e042c01f8c2d00ca1f7c03f88c312aa277203fc9db02de30b44e882a311862f644eb40658216019403f80f70546120c94489c7035628b207bc07f00ca042c01f917b1caa4a24525407f80ca30b4085803f22f639540b7828f01ee2b4403f85e106260d3c3f5880f0976108c21888a714350d3e455876315fd0c4e15e8feb21b6165c3f5880f0976108c21888a7161503de15e88c710fa1f947ad80f714810a3e72a82bd118e05bc5238ad105d61fac40784bb084610c410fc8a7143d05be170821e81ef0c54675889880cb042c01f806501ee071c8bd8c2d02de0a3c24b84b910661e0c462428f851e2e743b187eb101e12ec218830581062f92147c2bd1fd632e43f585ab101e12ec218808317a105be15e82a3118e05bc24b84f509720c145cd416f9806306c2d58cb881ef071c032803f22f6042c616816f148613d45d08f4b0fd6203c25d843117d6020e39b860880cb00fc08582bd185a0b844268065069e0a8c4638083104a1a6c03f85e10bfe180c1e6843d0626069c7c9828f01ee3fac2cb92850fd212ec3c084310c3207042a98ac704b635fa07bc0f724b20e1c50d40f796c62d4c21884d2810709c417084b304de103c041876d0d4a21ac45885e1086203dc5f08597179d0d3e1708065185a0d3c34d83cd087a3e4c4628a1f070f1fac21886c6869f09c417084b304de103c041876d0d4a22c4218843301ee2f9a189c43d0cb244ac1948190851f1ebc2cf410b8216273210fc5f923c60fe2085c03f0216087c5088a13092e26dc3b28a06843f071c085803f1aee22ca085c10b007e281c03f85e1104a0f3421e84e31422283410f90bb0975087e2d59262821700fc616810b1aee2272085c03f0956033c25982e104e209bc209840f01061db4458843108662e9c5d78bcb178a20e42d590a31e4d03de1949138810724942fc8817187100fe01f8083043e042c616890d13ba125c4e8848101ee26c425c82a11fc503de61684ab01ee275c64188330f06043445d410b8216087e041803f185a087c14785a70626125c1a7848113761364513434f89ea23044e04313857a271c5168a03148a0a840b188ab090216bc30287e30fca115c22c845b101a0bbc1d081d3062627c424787c6851f087c25584b3021a10f434f421f807e0af4041821f07b629244e18a29092e0a843b7421f8956020c01f816f0b920f6c5248a2909024a24940829f0bc227b43ce83b700fa106419f820482df0f6c5248a410ee228a2041c0830386042e45e803e810700fc15e92250386033c041834f070e042c15088ab118e1f943f487eb148228a44068781101e16bc24084bb0742186c21184310626154c1c28a1c82170f6c4e14083819e123c1a7883b0fde352c3e98423250d00fe4e68083007e30b40858a0713e6284c4db89e109020b0c37f849702c60a940e988b3113a12e43aa88271a5a0bba085cc2d007e281c24088b3113a1d544504083807e30b404180f7140e120445940f78eaa05ba041ca070902227201fc9cd244a070c041803f04e230b404b8a07015a12ec2198a0e815b209c41687d50f0227cc1618a0d136e278445791051ebd00fe91281c3015a00fc25d40ad884610c42198ba7114e208a01fc0830386209c41587d51f961dfc507843304e2025c61689f30192022c3ba82c3015a0b8415992250e06033c0e783bd03a20a3c0ee821f0b8a19dc11a8d4b02160644194803e81070b840e184ab019e09c461680971ca6020c12f81c101ee12ec38a8b5111de2ab207bc2b508461fc4247834f0d521fbc07b4715904e1f544f9899f05861ef2041c2e100ca024c1708065021e30b40e181c104c60b4466b820f01061c5459648c7886646fa462cfeb1e962802461c9db0ec6272a460c2a1251122f61ed89d89177272c61b89c8916f4aa450848b59422283c88d89e09167283427a8a12913b227450948b1965a09c42078f1e915f16bc30b45a7887a169c8b248ad9d0a3d34455c2a110f906ae15181aa914f0cdc41b48a19262196418885c302461e7240bc337102e467440d489d93e6283c21984b5892e12d244cc3db1625225e59285ab164d223e2f48b3290e347f42c045f7908a3e842fb83b6844b40f411247cf9caa1f3c57b48698db21bbc20d43418db21bbc1a048599bf60fca42bc4a910da0922210c061094e434c8a98549211a) (ReplayFast.packedGroup 6 0x16c4451873484ef0a7c07f921304ee07b2183c4b50b76120416089e7146a071c18385b3137912e6160928a896b125c24084b910661e0c91f89e6841b199410644658d1a43e2112c4490c19031e8818b1a8163119405880c7142505c612886650cd2483406180a521bd031e01f80e30376120451b80c70786277419e8548818f2a5c19e8b4e81631194240803f0966125c11280eb141210a425b88271ea631dc4f98481092e10a425b882d0f02033c16c8a0d078613d44e685d7136e12d42d78a110e06182450780b1056607646848251018e42840b88843045502c64db8a0d096e20b43c089e10372186c30b899f0ac2178407f8a050f3a01f4020844901610efe4db82a5077e267a304c63d0372267a2ebc3c3090213d40da89cc844b038c2eb81bb0902165c4c783c30449175e2408a31078613d40dd89d2884310846754555890227e404d85550b770f0c5184465837e120401f84650c12038c5de8a131412273421482cb0c7612dc59886770d1a20a42f089f31eb60b6425780e10f3a0edc05585d70c461d5400785bb0f0e208c22485c3039621cc08b83b3133d188e5089103038e26da304c481039a284c50489850b2f0b3456c4479a2ca003c2e185b901851196240803f0b2e10cc23c80e31426119450444798b2e11e421992a5096e209c7a9860921ce462c4bf4609839a28222cbc59713b228cc19e899088cb11944e645f981c6284a2cbc0e3141d11e651b89dd067a2652232c67d0c750cf61648ad886270b0415f8a84860b0afc6ad403f88ca00fc189833d060a165c51381b513760bc43f28f5b08f20c5451681c3145511e6189803f067a165c18282dd238a06d45138465068a13ac5154305860a0c4c5034465807e0c4c182859708ca11e41898a2c88cb30b40da8a07145227dc4dd82a11d0a3d348e443118eb20c42209c7211f060c521dfc0ff02f90dce2d78bc686270c4c2cb8479007d0c4e2cb803f05ba30b48e2833d077e0c4c0da83730786104c27583c313820a3c65c8a4286e700fc2cb833d062606d41df82dd238a30b41b9846509d71c0c25580cf079a10f4247866308fa107c1f592670a36473a232c48109d6280c5228465149513ae44b8b011fb22c9a1b9cc2d0902125c16084b910661e0c7a591dd13690c4e19e859701c60c4c2cb80e3142600fc2cb833d036a038c6168481092e12e4416878113e613ac2f08373141a16bc8788a050372186c2b0899e86e712040718c2d092e12e44f984eb0bc220b44048b0921e22c0c21881b9153a0edc2b0806306e512d63b289b6877f0cf42cb80e3185a17e41df84b50786291424089c10542181452045f9890222741e18b79178a1e545e444b5890212d415086090bf22922304c2a109024a2225ac9c7138610cc25a4605892e0b041d045f9918e0aec50145c98e6e069a2cfc48f00a610ec20f90668b370b048ee4597860a411a1f6c9b5220628021dfc1b5007d0cf60df803e860b06ec01f428f8b5e3cca0fcc5b31839060e0e881f8816332443b983ec8107460c8bd403f816227440588183010611fc01f8a2d0b9645ea041c083016200fc0718988810700fc04187ff030602c45164083807e02c42cd8183051e0b2424c84a7060a0cf4219808308021094600809701b21e8c7ad8315038a2c4a182d133060a060c01f84a701620efc5c5840117110efe01f80b1030628b45618a2a860b126425b88291c6602c418289f71eb6446c04b8183016200fc51686ad09ae2792182c0b114510a3e24c8bff0ffe2fec21984b7226638cc4148b87012e3d6c56186ad051e2ff20c1c03f01c602c44c4859b0162289c27f8893101e0c1425d843103050c161e28182851f135c88d8b6a8307414c50a40b1851e0f0c058859b13ad02c614783c3077e00fc2cd80b10ffe0c142cd828f007e038c1e1898f07860efc8298a1a8163166c147803f0306038c1e1859f131e0b242cb83c3016210cc52040b187861204058913310da27f22cfc3c31489060e2cd828f007e038c16583c3077e12042cf81831435167e2198991077e414c50e44b5938612d44da4299866e0a622cdc1cd007d0a3e01f828f05f63b422a4c2251329110e2a4908c88430a9c4c0437d8b5616bc52c434fa07a3e9214ccf531eae129c890920b18f611cc46d428f860200fa112c481131e13d44bf40c185420a8c58a4083886247da01fc03f05320a3c1be822501820e1c04183bd22f60bac3f5880f142a28b42188c4a8533020c1be8225018228ac51682991451030601f84b302de03aa01fd047044a00fc2bc803f044a020c2cd84b30af20cdc73484430eda0302041c0830b4e0d3a1fcc42110ad0fa601d83e8844b0e541fc4203a0e608920fbc20303ed02e606780b889c70ac4350411d895a0472221c44309c5117e15f845e816f1d0c05b40c785ae031a0ccc2c30331020e1fc803f0af2167c041834e8b3f0d3c25981c301d50d3e25980eb07f228a41be83f9069e48941c38c2d13a228b44fb88ad1d0a26ec44a922f0f0649644f2434f807e0fe41a78579942a0f14513434fa08e0d3c2bc859b887615da2bcc3370d5e03021fcc57907f200fc1be859b0b4e0efc0e3859f139e01fc50f459f877e26e22cdc579007e165e1e183bf143515e61fc8443051e1f0c2bbd0f10c1215141fe44d3857a0afc5324457857a0b0415f8a6887f3))) (q (q (ReplayFast.packedGroup 6 0x12da08ec07f015a006c01b8481007e047418382a1090228cc127922502d628c208ec481137a1e9c4e1407f815a006c01b8481007e3954133807f092a10a425b8827105220cc7ab8f5b0f064a7c10d915d07da1a746a586070b4a047203fce5505ca12cc03f89d3137a28d488188870f06457469b8c3513f1099e056801b1caa0b9401b8481007e12cc13382e104de125421484b7105220cc7ad878322ba0fb4161811d037e30d2161c2bd11560e844e1426f85ca12cc1378677090201fc4e98a33146a2bec21983a30eda2b544f342679caa12041278495085212dc41388291eae3d6c94f821a849f262c36f8a32823b487c4d840ad803600dc01f80ad08320b94259824f023a0b84075424f849e0f0c1ed8a32849f071c51840ad8036120401f80ad060e28d20b5c3c307b502b601b801b038e02b42408495085212dc4198783104e3d5c94f82a3128e263c0b58feb13ad02b601f801b038e06d405687e51fd6274a11ac8330f06280461b89ee81630af492c40ad89023d6c51881291469006e00d8037007e02b411a82671412120424a8429096e20b43c08827102a0c240589225141a0f0c1388097115e17841618d4a81630c241598481092a10a425b882b1f9620a44068827102a20bc338848f1046482450787430b3a2c241e180b113e6027c84086830116101422e83cb10b102c641187431612482433882b309620b8438281d91a1216542ec851d0416093c0588a9c861312041844267a08e08d60718037015a006c11a91af006e16c42408429092a12dc4148f5b104e205410d809d077e120456c8267067a12542dd4235815a006c01b91af006e00fc8db82348843440c51a43bf9b02181c161c3b70cee0cb420440ad803600dc240803f0586038c2108a09092a10a425b8827105a20ac40a87811f961dfc4f089b7244a28341e185af04e2025c0568afb1b021d0433b8a0f0812195c31e855d0192032c296808f202902b604b8829136e28342d789e1054a20b43c08f85139a058c45780ad077e186c0be85e10aa603f46a5813b046e057a161c4b3058603aa210c48114120c2624a8429096e20a47ad88b68587006c01b8555090200fc01b91b7058612542108ad9067a099c0dd85ba8587155411ac98b1462126464188291eb60c2451a421b92fa440c4c940278586086a00dc4b50a9607141588037090200fc823801b1412125421484b710563f2c4f9809f04e2004c00481b5038221344cf80c90116009c84f8235030a22e211ac2e1019e1c147b6823500b206441db402785c2033c4208027165a04641d940278dde1bb46c1401b804e00dc82384b105c20ac4240803f0966006c0da81c1109a098c3068495096e209c41586050faa3f2c3bf809f09de1db42eb8aa915820b0c3c986090191175e0e080c90116185c2eb8d7e8c2f063490444ef85c2033c1588b2d10d613bc7a0854500660a5c31c8185208118365db8bb9157a0f0c05892b08c133b94045864519a118165bc8b7b0c1a2ac2013c037004e411a2ebd19710e116c68db80368a9712d401b803f0a9606d42408a09092a10a425b88291eb6175c30485b10b7f1d0493645b18bae120424a8429096e27cc41387d50b6212c417085bf16ae2d641e180b103822ab22dfc09f0b7e1a0c50745d78902125421484b710523d6c2d8915f0bad16fe7af82c31399152e0da84b5090200fc01b854b236e18143a380e3002a16fc4c783c31306027c7204605807e00dc2a591b70c0a038c210c4810852125425b88291eb6263c21089928c0b12042dfc429067a44cc4e54555895a10022a5d1b70aaa038c4c544b5806e1c1425984b503b216fc0d9854b01d516fe0e284b5007e16fc504410f9a12043c0b686048c1b0f0c058460583b219c430682108b7f00dc30286710b7e4822302c60505621c1425986171a12043c0b681d90c1a08241088f550cbe19cc0c84617890216c2306c0930c19043e38282b11a1205b4087860d814a09c2302c2db15a916ee4ed894713ad12d60da8037007e12d42dd8481092a10a425b88291eb612d425880e30c0a488c88487490c132784506923b1421181625a84290902125425b88291eb6038c45a8481092a10a425b882b0efe283c30286450cda196c364867702a9181615a848f0e4616fe2e785bf033605cc0ab45d7916a0ad41408743091e21722ddc0e3141112d624084b5038a16c64c2833d139912d60e28a08816320ac3bf882d0f02157c7b8913f0cad00de01f80b1006e12d22d2c4b710661e0c43e44b5946e10662408307892a10a4278417183b20b6406787fb02da0ac48608170806f02c425a8037016200fc24b83070b4a16c2183c481060e16c43f187eb1ea6203c9488c4b0cee108c21984188b630b048ee89bc8833003c519430780fe06fc4e9407f937a01fc51a4037860e00dc058803f0902106491784970b4a0bc2183c0b1007e071c2408419092e0c1c2d2c7eb101e320c51845498d323332183c2c105d60a8c51a4037816200fc01b8307096b120420cc42908310c1e4f382c1092e120414f923f1fe61fac214880f190628c491f87e31ea64a4433b84970582120414f8ff30846003c2408497053e0b047f984290c0a28ca01bc0b1007e0c1c2408429189620cc3c1923f13de12042148c4b10661e0c91f88291eb61b1434486850cfa0a8c01b87110b4a) (ReplayFast.packedGroup 6 0xb0492c849b0c861f8c3f287e90bc2178c2f38f531f0a1f443e0872903721a144d3827702fe03fc047808d00da484c0b081af023e051c0a4805f0aae1aea064c2a10133275451f826109360322003c1c300de094c00381d904a228fc4c683e523ba0b5c902400784a616bc150898d23ba22fc51f89e90fca127c1f283db1f0a1f4427681b901b602644d3827702fe023c00342f99ed649620e1c06f0e822d9c56f81c3165a19dc3a0882303d727a4517850913f5060e15f89e908ba28ba037ca39137e01bc15085af030648cc17487e90f0228ec35c923305d21f8c7a989fb147e286433f83ed0e4e0be451741839476194c037898d0b5e0bc44fd87e30fd21f9c15d87d50f023f2c3bf86b9143227ec17080cf0e06417c04b82d103d627a41598333145e00240c1842f1dca4204303877503a2022c3ce92930372132c108433385a20cdc8f288390c060e2410285110a360e020c1c9fb145e004c0c18ee483d7074c7af8ee50cee11a4517406f947601bc3298a3f131a318c064cc2d145d01be51c89bf0ca628ec2d782a105b61c0c17887e50fce3e147e5877f00de0acc0ec898d20be3424616809702c228bc0be842f01fa1dd48bc80c880df27a417887e70efe01bc6c081b90ace19dc51789a7085e432a037c2db00de30b44c6406f8b5e0b9417887e90f021ae43f3877f1f961f947c287e30f920a8445f89d5078628bc50c898d057a058c0b4806f085e417c0be82d1012e040c07f80cb0192022c0f586c90d9e0ccc29586790bc2136c45790450f1e0dea22ec4fb1849110e35c8a18883319f478b918a880328fc2fd898c87db0b0493843e593aa28e41edd14504c2127c4c643cb85b63ee486f84430e7d055e15a848f02ae201a0cdc4ad05b60ad439f819b091e1c8c8c38156871317fc0988191043211ba0b6c16d0b8905a61c485e50b4205a42c740a3893a028c3418c0704d213b2146d197051a16021e1ca0b0efa26fc0c089d4877f0acc10a43a3890e0fba1d0c43909f9020615e81d3010222aa1b2d0d3231d0cce24783b700fa3f9c0299295083d0c260ec821080bb0cec02e43078e3e3e2c28c85d90b221e22161c43f22710a3615a85cf0a261c8a127cef71e320d946dd420d893e09820d9c2cb0611030e3a58b5a81071a6c199401b841a030c1598083105e093c1468235003628a45038683013e10a424a8f4b03661f8c2278784849f0b0c00d89f6846b030c127820d8586020c00d803f046a0834183874101c62cb433b8a2313ca27dc2848a06860f08d4041820d09620b0c00d803f060e288c4f289f703a6281c15d8c370fc60e84514421b8436113c89943a18faa3b9211ad17b07420b0c00d828d006e20cc3c180e3140e08d43b189f687430b0c00d803f22f6288c2148989226627da0abc65b0cda055a161c0c301060b0c91184b1003600fc1838a231452281c24a8429074206cc1ed82f108fe113c2bc87e30fce20547e582d104e2025c20280c9080619dc045832d1a960ed473486030726014c052832307e50e863a1828110d62cb407d85f50b86077a183c40101050b0e06184b3041a03ac127d1af010508360618083003600fc511898913ca1ff4503820d08fe172a106c9e50ffa281c3a3833d15f627420ded1b70105030e00d803f0186288c503917b060d06ce21984f08187038c8bd803f0036288c01b88291eb6030c5158989062a0cf44dd81b313a1030e8bd8a27131206f419e89d08107020c00d8a2c8107020c00d803f144627dc05ec429092e0b1c34680c3089e2e4a041c28d049e020c1618703017a006c10680cf05b2062416c8429092e006c1d0847f140e2794331923f053e1fac321880f0bc212ec2bc905f00fa112420f43a1806e20cc3c18a07247e2792106c429092e0e84106808b1312027416683dc8743262450387fd13c9093e04182c3017a006c259876b1046281c51487f513c9062615981d91a12094490486710b2a082c0c48fa6848b123c33892108107038c00d828d048a020c12742c3a2f600fc00d80bd05860e8401b88330f0610a41d183bf05e22ec21dfc3bf068a281a1dfcbad077a12e21d1c0e305850e865f78bf101c60d145d443098bd2441a161d17b00360914146c01b007e288a133c3011c71086e16286831851030e63b809f08c902f600d803f0436030c226877922f628b416080bd104648bc3aa810b14523d3c2fe40bd8582279491f92af0fea1ff43f189f7145226247a982d90eaa45940db86630e5219dc0b980bd039615b44d1910b0dea417c11983b28187086c00d803f04ce288c5168429006e0b0436288330cfa1a343c18a2913ee49643aa89e52282030a133c3bd144628b424a842905823fca10dc21b0036099a137c8230c564822133c0e3140d086e10d801b04ce09140418a0684cf086c00d8a2d049f28a48738988848b28b42cb8988843700fc00d81cd175105ae1f283d708860912094c4490de5030e1598665126209440ec85c30b724744061873c823b027c3418f5e818f0ac406782d904a20764877920d0416430433481f701861522056c66b0df501fe09480c6806f1254273401b803600dc240803f015a01fc08e874105122bec855816b0542086c24a8429096e20cc3c188ab22ba272a10dc2a1090227e4518915d07861fa43bd87811316345c457416b937a26d424a8429051a)) (q (ReplayFast.packedGroup 6 0x1c07085db031e061c0e2829b0452096a005c1db003e0a3413981bf039607340e38271051208fc003802f050e49dc11f82e1019e1c140038d7f022e045426f800b05a705d415b829a805f08648af802e851b187c315886a8513076c13882730396073411b825a850f2ba455085b315ad0a160e683aa83b703ac18080eb039a07ba048c1db01210a061408363049d0a061ae836906d636aa10ccedb1b3e050c74b420596e616ac5b841f19b763a541ab8dae83bb4ab46dc41db95d22b5c2d58ae4838700ec195410da402367c7668de71db6043474b8c8f02863b041cc8ad6821b35fc0868ae9154206de56b819b15c904365838bab16aa2afc07f810c833712141cd41838eda3b9a0b8c059016905a66de8f2106de3c6a08ecb351782058c478402f954200bc56b410f96e62be45b48b2903562d52086c10d008100be57485b3005d04366c2839d1bb237740a18d6282032eac5df83c1174902065ee8b0f16c22df459d8ba50dfa0202070c1c10396176a048cae9157e2b5c55582bd120901ae7318edf028a368a017cae9157e2abc5558ae7057a3252003c00709e600ba032ced71c4603146d0402f800e06d408e80e300ca208c0038065023a043c904848f0cca05c415a8187031a060c0178211041e0a1c0ed86ef0dda0fbc94b83f108d601ac73680e1004201641c1402f800e019408e810f02e24824080848f0e8205a44d389fb005e1bbc3768091108a42b40869283100104367bf90568123001c08e816900ca043c0b887410202269c4fd92090cca00bc0fa86d91c5e1ddc0678703030e424c04882b5031a060c08e80dd000e0d0c0b68020805f48240c686650d7a079415a81770e16082c0e881dd0eee04340178845223a150c7dd844907c20d345e9903317bd04361bd812120662d12080c4ab021900be74c8de11ca21434266802f0201060e2478665012616d4108820f00120a1c377887f01c1043e0328823000e0194917811d0ed612c41698169000e01940878263109a123c904828d031a35fc4d3410f8ed604740038065056a1c0c08741698382001a08ec007038a03aa032c007038a001c0da8a0b13d2001c08e81b7023a019400385bf147e1bfc35e829f165e28e44ea925904c217a43f187e508b6126c7a987d101e21c9c4fd8a25145e1a1c34581690a06074c14f870b03e207b428686e510c2193208ec007038e019483f898d091e04740328a3913aa097c00382b50ed628fc7c585e9031a070477489a7215a0e9a08ec4af091e2cbc4ea829f147221f43f487810fc6033c00382b5107604741e6884b0fde352c30180530b3e1c8c2ce8a3b0886289208ec7d5147627ec08e8a2e80cb01940e3800682af30b48b98bb480cb282c0ab8065147202664ea872505e21f8c7a991730132070c5364099853e02644c6415780ca282c51c804513a901965058065091e001c4c68a3f1076066c2ff86030e5e055a032c0070306019451f41eb8ba60bda05bc75d01d5001e4df800703d61d5405b82b320f507ae05b8007239a282c05b8823050228ec0f582a105820bac3f18f5313f619fc39382190bc202dc0038cc9076e1e741c8833f0c560812140c0eb03d630b451d821985820a8417587e31ea6422451741eb800e1d0c51f41998b8e1d0c140880303be09f42fa87390a7e18ba05bc007039a26fc4f48a0b01d602dc00381990b4e0a244fd8a2f147e1a340f5419993f6066416e85fb03a60aec06a8a3b08020e243fa867f0fc628bc3ea8d51238906660e982a5057628ec4ea88ab0fc61f547728a2f0432066451f42198e860a0459682850b8608621c4d23f147d0a163a18284816f001c0e680b6838730b45b640b7800e06fc50589bf0712116400380b713d2117492c88ab038511763f28f85000e269c07f91650b3a484c0b189d487130e240758007244a28fa1b2c36522250e260758725185a0e2222cc1cb000d0f4e25383d2883309340ec90310b02469c29f850683cf19140f3859d0ab50dee5a68b9902422baa003c37b01c6001a1f2c42f08310dee4c6800706f60f6e180882286f70dec1ed800703de1d6451d90e913f50dee1bd8a3e87b7001c1ed824583b20912120c097112209043e6921687b7001c1d5c30103dd001e0038a0a86f70dec8d780ea848b09340e4824486f7001c42f8a0a800f001c56f83ab06f60f6c51243d38716425c23e83d302a10f6e2488703035f0b7406981ae87a312bc8488203209d0f0e33891ea87572b7c0038a2509220dec115cc2d095e313c1c583b90156413c73991f51f360c7c1154389947e28bc6318a3a86f72b7c0038a2509220dec059c4af071602cc1dc437b95be001c51284910171062651f8183093e0622106cbf914fe083459e433385d221f40e1c2c1169906be25780cf0716417c23e83d11cd102e605c8f9a831342fc3954161894e425c059d04f04060bda053c4a909220e2c84882d1075630fc0c8821907a602cc0534039913e12b4248909105a2180c01c819100a6490438c4147895a47fa06dd21d13f5032638f8f8b0a32041a037cc3f02a9001e51c8007137d01b624f8016800f01bc1ca82a10386001c919806d147e27ec17483ed0fc628bc36189d509d6313a036c2a1147e263490189fa80bf1f8c22c8b48800f001c16c80cf038601bc1ca8703019230b40c485af054222fc51f89e9145e) (ReplayFast.packedGroup 6 0x25627f89fd18ee28c2048c44909c902362f091bc810b149c27b4081890627ba03ac67d172501ce05e8b9e80df125415d82a309063082004c285001101ae0a18dfe801300245054069a15e1c643f6402f871612347de90391f3500b618e802d1fe100264f48007001228f2016c38d046221d436040259f3612b481c9090801300240178025005a06d4021804b891a02ca021c48d017100b60178009008606e451c89bf05e21f947ad87e90f021f043e88f85053e0e542d6884f0e1e28ec4d388bf0c8a191c32580ff04ee05fc0be808b005a059c0b28ce100e628643c885610dba497c0a44025805e00940e081b9008728e44df869113a900960128253131a0a7c17687e31ea60624004402580d20024012802f000e010c3b6810709c213742e8800a8087002434e848d225e01ba012c00900d206d40bb8f73053e0ba43f287d10dfa00bc1ca800700d61db412e8de919ee03c46d18e09004a019c02180750f221c5c0ea808d00960be40f688570c9603f41d387b080d706d47b9829f05d21f8c7ab86fd13aa263406d89fb04da2012034c02f0012051c0e7404b84b60054543402b819e00aa017c0eb019e0024015c48d095e1c64848861f099e048a005c2311f7a0c942d44009800e0024005802b005e07140dd81c915422ba45578ad715562b9457582a51ef2127c0718a4e805f002c004800700d60024003800b005600bc0da81b924022a845748abf15ae2bac152804a805f0024003800b005602440e08007240200bc5888bf71756030459e83870666058c34787e4805f001c0348bc1017600bc1994069800e480403482a7090a0434389887b110e1e0c1998b07166a2efc5e186c316ed01a605580e08057002c0048007005601a40e281bb16422be45888af5163e2c8c1538f79093e038c52a406980160024003806900d72dcc5b48b5516ea0a8c2428205045901a6005802b0012001c03481b524022c845888b23160e0a9c0254069827a002c00480070ed2073c03580fd031a0204042809504b604d403491748103001c3b480811dcd01ae005800900d62894034c00700d228f2042d181053e0ccc3f28f5b01c202646758a3880d7001c3b480811dce02040038769044e01ac28885d50b264a9c0804081827a001c12d810101aa020408680851755020600380811781043615384850e2621ec4438f530f060ccc59a8bbf02ae2f0a080c0e1015629fc5d58b3d17e601145fc40e1983230545e08a91008a2d2a055c2a7090a1c4c43d88871ea61e0c1998b35177e2f0c88a8a78813308345f94095800e460406a808100d202165f9809917f1020606a80071832026460a40698b5628e2015c00b0012001c0bb85db240200ac0dd806901022dcc5b48b2916e22dd415481b32205020600381772402176c07f83011d0d01a609e831903de0f9c17e82188057001c0bb92010bb604f43b48ee704b600ac74380ff16e62da45aa8b7515ee012e242822c805704f43b983e71c563cfc6e880bf0286393c1198eb48017071c0e681cb037e00ac003800a805706fc0e681c70012001c0158b2115f22c1c153804a805706fc0e681c7000e043c0df81cd038e0024003802b054a012e19987e51eb60f3a017c7e51eb6001c1e7402b960e03fc583811d1755004e14081dc80172ba45508abf15ae06ac5554009800e076c0058013001207240e081b901c2480401581530306001c900802f1cf615d48bb402f9b3e3b340c18ce90db615f476a836b010100ae0ed800b0012072400381c101c206e400982710962033c382802b109a04bc09d80af165a1db416882b7009605d403483b510e6069c112402b800e480409e815f191e367c76d8de71d9a3a5c7608501073200aa004c1db01c6004c0ed800b04e212c41708007005e06d40488085232e42340558101001239ec04a85170321025617083a70eda1b5c3fc824304fe064a004c00703b6002c042810104e200bc05581b509620b848cb908d0122004c0868b2d0eda1bac04a8c0b242a056489c8008812b001c596876d0d7a2c64410834b022a0fdc1ea811313aa27ec04a803b024246147478e5100c610dc40f91c2822b00242ef811393aa27ec0909185018a387a086c1db002609c417080cf0e0a49dc3978753074d04064358d4b0dae1db2055c2e1019e1c140c781870a220a6c2ea92770b22352a042c00703b6002c01781b50122004c13880850156040409d88791a9504060ed82710016004c0178007036a024404282e1019e1c146bf8e7b0ea649dc0b6815502260292042c1b504e20b840678705000e21346bf8753010a49dc0f18599165a13843b6811b0df210f4004402f83b6002c0098271000e176c90081cf005e04341f38b1915d22a840db8abe805f06a48d2401383b6002c1388007002607140e08f5504ca096c8bb80af01561b8c37786ed02da02940178e7310ce39a420f402f86460e12009c02f03b6002c13880e3022a06e40ae80071eaa480425882e1019e1c1408b8b2d0eda1bbc12a82d10f9e004c1fe88370fa6104423e847f143205a40808b2f21ba28f2009c2b70dde1b8c38280090026177c0ba829b010a1c040f1852f0c820fba08bc0071eaa0b84067870524ee08dc397927915a2004c7e982d2822b076c005827105c2033c38280071eaa073c0d2825b056e41aa017c1db001609c417080cf0e0a)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc4f8801b072a03444e3808f019b029c51b408f88660b2424c80cd067a355404e91ef08a2113c3d187a51eae30a404792531f9620643bf88270d0207a406584032222450c25d40ab822a264a02dc7490d3a016a054c0a9083502060558080807312b401c810d2121046e15f81428103411c04081470035020608d808082d727642af899882370ab400d4081846a01cc08d804b016602044c0833d026a279a08dc11b02d6038c3ff874d1316126425690ab0da21edc4fc416b81c605ac08d8235026a05f65198661131505ae08d8a35026a08d208dc0e302d6120c01b91b702d6120c0be88291eb60c5408d81c51361046e4148f5b236e0cf40e2811a82fb275c19e898e82d708d44ed80e3085212544c982c9067a0274612844f0f4a12b440c8403065a413a02dc2db043a05ac1eb8ffb0be215ec7d9805a82d30ae46914153819e12344258737079a10f413581a7083d04060c7810102fa05a424181530006066419e81bf016506668db8a6a831f04040be8429092a063c0b4c15302d2040400189ee82a704040be8153000606640d281cd16b90696080817d0906000c2cb81cd14d506662148495031f120c25b88271eae000c94f898082a704040be80030036054c8f989ee82a7000c4c089f121ce27b2080c1cd020104164c8833d13b1040682380e302020a9c2418429092a12dc4148f5b0e221914389859d031e079400d8199020a072c2b881530a49066608084830852125425b88330f0609d45079259057a06fc4ec418f8202120c0be81cd02ff05fc0c1c429092a12dc41987830b2e48fc4c241018036238408041698332006a080c101003605a40e6818282d3040424a801b053e1ff40b48a4b132606260468642830747cc508417f94261ff44ca4101820204545238a4b21ce038c4c941018202284452387f51495040600d817d09e60404152817f1426421c4ca417f82fe439c3fe8a0e82ff26143fa899082fb00ac00d4101820226da0b4d1f30035059e7a9836511ad05965318a67187a297a034c4ad091a42bc61f85c101da4244301819100d20a4488b4161891e0fbc1f483ea82bf49647b0911a81a328b42798a4a808f1a3406840298052011a06dc42f01b5056615e819e82af0aac20c415588460a02000c0010ea5054e0e39206822f0afc08b407383ca01ca0a8c13d04f1053e2d9837282870af453341258b5a301208bc2cd05922cda086c2830e32064419285cd046104064e187f5138d03fe08b89cc81bf28a488189c281a31bc463b4095912e2c5a001c4b30006079403981bb01d5011e023813f106a0492001c01b03ca01cc001848d019e12bc38c80a1012a11d401184490e3902d61aa8f0e812b05448de4093a062407201fc1e10065000e071801b03ca01cc86c801b016a00fc0f28073036a024c259876d072a03540678195012a38546fc8d3f1e3e034462780df00b246f405080031ce6118c3cd8799068e3e2440883c901fe3cd4118861306ee3cba07fcd3f044622a47808e6f1e5d03463588c4e812b00b48764093816a00fc2598fd5089500fe0f2807305ba033c255803f238a0e3c14a809503ca01cc01f81b5081a06e406880231f62123417b8093064e0e3443a8f8e81a30c7c11891e7070102d600d870303ca01cc24880a1845606ba04ac3cd1f2d01ce0508429020202cc0258073012a02d40a1878c816b10a404e82c9067a113c61486770906006c03980ff0ab2280405e8a4a812b040402580b3014201cc04a9219003603fc21483f70f1a18cc09786770c76265204ac101009602cc0508095130602f44ca4095a36e01cc00d80ff025e07140a9407388520aac1fb81550592027419e844f185219dc03982cf03b209340a184d70a0e1e5c02b80b501a208240008753029e4762039c42902aa0b2404e833d089e30a433b848300360fdc2598015012a1d740ab810d00e6307a086c10d0a51055e16a87511c8e1cec225846d1fe1025619e848302ae208c3a382c9184a1ea444983f7012a280c0868a4882af28040868a4682ab07340e283db025e054e01b88291eb6046a0a4c2fb04cd050e04582c9092a02741ee40a18202073408081c5009602cc080813b1316006c24c8143146226f451a80a11faa285a0a1c2c901fe12445198a31137a058c2e58a3721d217a427f89f904822e5208dc11b131d04ee042803e826b1c1406940918862024450b412f8906264a091c4831469047651b84d91379046e4be83151325029e24880a702c1045e8c189da822b1d740de410f9eb6472c38940b39392012c0878101039a08d407f80b312fe045421489d3046a10c433591eb139d04564ed8483093212dc08b882704ae0b3c0ec83fb13b902ce11a80ff0ffe1d340e281c902d6045c211802d0165043e0258101021e276411a875d236e25fc08a89db13ba0b3c0ec824d0f561c8208bc97f13b6304c4e5410f8096043c0804113a17e0ffa087c9d912fe044c08b81c5021e276a08bc235092207ac1228115939643a44ee411392fe044c0e2810e822746bc4ed410f93ae104c4d8410d813a10cc10d41018096411a07fc491062103c61d383e71039038634182210fb61b3206dc09f0d061012060c2510d3a0f2a03ac42700e902e616584ff21122902025c01b0086012a059c4290165012e015804a816710c459c40ab8086006a04cc0630295) (ReplayFast.packedGroup 6 0x96e12789b702aa1d6c41189b30cea17cc4e387f51379094e0aa824f136e108c2f98445137a26e404e929f0f4a3f2c06580630396265a127c0e902a909160aa84a50e9644244da82c5253e3d5c3f1832f138a1ccc92c89b283f306ec08941258716128c43b82030771025604a81f90b5e04920fcc1f917fd09064dd85ad145508d61be8a530b5a2a0a119c9c1051e289a037c43d00de129c8e390670caa3e72118ce170e1908b60ff8ff68457079c0aa81130356054a0f4c1e903ba1d8c0d24229831e05fc3b18198844b434c2a19169076e160c855903c826704cc8b1410f821e04840ed42238b02403c7f3421d8562464a10dcd7f025d000e0018a608433000c1bd400980060022003c003000d084e0018212841b000c537420980064802102c003246507be00191ba83db000c88641eb800630520f4c00317ed079e0018a3c83c7000c5fa41e1800627ea0eec0031709076e0018b7683ab000c5cb41bd800628ba0dbc00317d906ce0018bb4835f000c60441a9800626320d3c003151906960018baa8333000c57e418f80062c820c1c00314a905fe0018b0682fb000c570417380062ad20b0c003157d057e0018ae882ab000c4df41538006282a0a1c003147d04ee0018a188273000c512413580062baa097c003134d048e0018ad6823b000c572411580062cf2089c00313a9043e0018b34821b000c51c410580062a42080c003178503fe0018bf8819b000c60c40c38b120bd2055c50b18f5012600189fb01d2039402489f31306030c06689ca8093000c50189fb01d203944c180ab009227e44ef90e70e6627fa055c00313f6128407280e913e6117c5018101015603fa080c00313f6039407489f308be280c22080ff800627fc4fd80e51306439c4fc80e913e61c0c21c80d3079a13f423087e324b244dc4ef829d0ce20582078cc850fba444a06ac00313f6439c4fc804513fa03463ad85f2819b035417280eb01a226d445587e31eae4a7c4fc8585019a2802068c0d505ca03ac0668a01056a426c3a2812b13fa1ed42ce89f70b7e19d44ff82f10fc61fa47ab8781253e1ae44fc843f13e9033615184a5210e44dc4fc87e50872121c7ad8135099227dc3a78c3d13f9030e0da80d505ca03ac16f84a5057e26d48ee87e30fca3d5c7ad929f13f2030c06683bf1402440c8ff89f6819b27fc3d689fd136a0b944ef825f24c2280428787451c3a06a40dc80f1133902f64ca929f146d02de02c838081531ab405440b38a2218c2055c48b0eae1322053c7070e1200ca050c2df027102461e08852811f43f48484081a27e1852038c15d0b0d01be42585c880971534038401380260554025824f06c23bea025c36d249d00de001864e803716b42d58b048007000c01b804b00de024400d406f806e27ac047803700de27bc040834513e10246080883113cd01be01b806f011f02ac4f0406f806e012c00d81b513661244381808113e20b048ee87e301423d5c7a989810daa30942f0909713cd00de01b84310852006c0378085142d01be7ea801a806f012c0dd8037011e01bc04884970036029c16380bd010a28d429d8a08814f125c50089f3058214ea048c091017a04ec00d849100961c0c050898a8123006c2488703009602844c1406f811e02044ca85f90122020452580371406023c4ca801b00de0aec0af8a3702a62922048c08f00361244381804b0102029a047c0370036023c04880b30906280405e810c816744cc2cb80b313f102460478037209a460c24c8081016e04ec04840b7a55e439c4ff4049816e27e40248a08816f4abc3fe89f2812327e43b08628811f00dc02581b50932020450189c701360a9427681bb142500de02581bb016e00dc025808f209a453c0978090811f033405b80370246023c50440cd8036123405b8037009603341158081025e05fa066c7fd0aa2165a05cc05302e502de02581bb00361244025822b208d02ce089801a8123023c4c24037803602040488a4b016e0a9c241801b006e043c41440918102024450980ab8376012a048c08100361c0c04880d3146d0246040804b003612443fe8090814f02844ca409184562652047c29f097101ce50e9183143d012e025807280eb48a40534073811e25fc04780730122006c04280750202262a03ac483131e262c21486e880e7023c039898109662b7c00d808f010a264c279809105961bfc03a8453131626144be80ab055e460c0b1899101720f940f3888c80eb024404780b32306023c4c58091059601d408240b3830629da048c08f01022652047c08f012202cc24180cc8167023c04880b3003602144e987fd21ce03fc4ec40cd803602141668ad913a50246047808113b9023e066808f00e603442418597003602144f382a70036120c2cb817d039a2824640809120a1034604780cd00e6120c2cb801b01a227ac4f384f50a4e0f144f140d18906165c00d82a7010a28c42f491cb097903360478483067a006c04080b7810a28da047c01b011e0404086801b096602da047c08f00360334068810d810a28d2068c4990e06006c069801b09e60e2c0408a31023a13fc2f48a091122460c3c08a330c4e3fc450b40cd80e6355404e87a9172a224c2f480b913d6290c8c187fd1419023e00d8081149648a40408a4b00e627c400d808f1492460c50987fd0199023e0408a451496)) (q (ReplayFast.packedGroup 6 0x8400084c7031606140c680e5038e07040da81c5016a019450885ab00a202fc3a580911daa367c12280c518163884507833103ee1cc402540bf933e284c4c280b38bd216ac5ca872d013a158450284d5141101963ab83670cea08b4290833100ca267c05985530ac2157c0448ba7179a178426a8b95013a2ee2059c0b3016f3b6c765839d1bc901963228a4d14f629f42af83e50bd229dc032815b247a3b4c21a8a72816b03f405a875706ce19d432280b712f60bc43f487c1014a26444c3899507ca15dc4c540b78cea03f417880450fc61fa47ab87c1135e029405e8577144102d605682bd063603f44d682bd05e21f8c7ab8c250fd21f0418d80a5043e28d2059c2230b0d02b615e831b1325029e516911513110296031856102990006010800109461772000c0010da60082000c021006e08e426181c5031a071c0e084450b0e029413281ff03fa07cc13183f308ee000411780f91342029c2af8a1c814f39246e680bf1c4d02962c380a501f2068456340a581f228742af8ede81133b3c0448ee10c263b72048c74b04b5022676780890c223b6a044c60f1d9d01ae0358d731c0e04fc701406b80d635bc0a08d6c80d70514035407d80ba0d4c6e04069808236549358d8a80bb07c401f836906a236ca01fc36d06d602d201bc02109120e540e381c1036a07140bb8877193a128c7d48c9b187e434c2a3820305e606342e08191014e3f5438c806901a631cc76280fb04c631b462d8ce501ea3292010c021038e06d40e290af01d6010c1e840218012001c0e381c1036a0714075803f0ed2024401080ab006e03e43d7805d04263c8c6e6806302110176158866b0de6031c21e83e122d208441d981d1026a05cc819817c806f071c0e28009036a070407580210156001c01f87690266161c112866b018e04841258ea71b7e3c9c0f680630b560472010c1c5036a07040e380090122459c003803f0ed203ac0b691570562008401b805d0cd611242b7807d0dee16446a090c080bb088c81d867300f900de0e28009036a07040e380eb02da008482f8091000e00fc3b4805d06460a540528089006e098c77640898cd604a202ec1c5001206d40e081c701d605b4010905f000e00fc3b49157070202dc86982150165008616c80dd22d2022402e820724e60082048c03f038a00240da81c1038e03ac0b6928f015a0b6406e80c1084a024435a844925060e1419d82068183001c3b480ab113603e43d780b3876604ba056c007038e071401f8769001206d40e080eb095e455c82f80ad004602ac655889b076e39a40d38317207a0eec3d7858b0d6d02b60e28009036a07040e380eb20be4a3c003803f0ed212bc0b691570562024405683b721e23f9c1dc833b01da0e4410a85d50066064c10d86391f6a38b2056c227207a41cc2a280a7052608ec6a080ad11110246815807d023240ea03ec3b700fa1e741bc8126807f071400481b50382071c0759157000e0b441708271012200fc4358b2d0c06030408880ed0ae60874059909909c6093a060c107018200ca076c1c522ae00241588f45066a061c224843b052d030615886930c7218fc1318001041500fe003876d018219ac224813725060cd491e833923a603b401f41378232459c2b74091838a00240da81c1038e03ac13882e105a205b400380ab1872178409b8603048e1db40f4872f22ce0484019811104960244099821d0dda138c33440918122004c0f88329052a3b12125c3c1021902463b684230dde02446bf811c848f2cb4655889b034e0c5c3d786b707c2162a060c76d0ed212b406041eb854607aa0f4c76d07ae1da2048c3c103d2018c0b0809102bd07a66cc8db909a236fa090c123022a289c0ee81e900c61584090867b0fd107c60f88e9506de0d6478540fb85b603ec125824684bb0ac4184425b84c62374132425384fa44d20d3c1a70fc20d7c187424fa32242e2122cec11d9a0e646f34239888a1eba10ac23900010246151809083d72f6419741a78fc2069c1b083491b65069e6d583551de5028e5068a4114621af412280a3000e069c3fb81ea8147091410a89fd1482028c4c74215848a29044c782bf253e3d5c3d487e3112642245228215065e290a10ac2db042a0a74843424581ca04320c7c7e3079a10e4642415589160f1a096c48b075902ae072813a8133001c0c7400f801e25f40728154801f055400780e9136d003e12289c3049e271c05589b321ce43a44de89b5001e270402289b105ae04b44cb855f05e21f8c3f48f571ea61f049058c7b012e19dc1258299023e02644dc400f9386093c4e390e7137a055421c800e849f270c0aa825b137a093c4e0874f04a5096e15f8155253e421c3d28269053a39543ec8ee5082a26d2127c1550e0a096c3a289c5065e1f947ad8c3d01a626ea122c155048a26f412789c70e96096a127c24f015626ca122c2450ffa271c12789b284b717cc0aa40ab893e0a7c15f81550ffa496427689bd0fc6025c7a980aa849f093c4e0849f02aa1ccc72a8261060a26c44da82d704a207641fd914a80bf026c178805f1009094e129800e849f003c0aa875f04a5003e12789b702aa121c12d89c3047a26f404e929f0f4a1f6412e8733001e11e44d986771ede26d212ece55210d096e12789b7057e055412d8e55210e0bac4de87e309420f3464287cb138d) (ReplayFast.packedGroup 6 0x453c05789cf0bd2142c39340b3827602a40688a1e815b013c510813b01ce281416092590fc61f5414f867f1d663dbc8d889ce809f04ec05a80a9143e04ec0278a050e8a1af415f80ad13c60a7c92c87fd0fc6285c3ea886d13ea097c0e9809b107a33e433b80d70142273a056c0a9143e11c409d40a9827602a40748a04815302b409d80e5130e12840548a210e163d9c0c79136815304ec05489f5015a21b4072874f130e286c19787e51eb630f405940ad8276285c3fb80b4815302b409d80a914361d3c05589870fee17cc50b40ad8276288405680b581ca261a056c70b1ece480a054c0ab130e02a43f18f57182e285c05680b3810a2852054c0ab130e3fac05481b5139d02b615d831a81530c2c4dc40a785822422048c75b0ac9023e15182a902fd01f61908e6080bb00540a4403f83e2017401f807d1b610236046808f154e2b72047c5ad0b562a7a046ca27154616cc577408b8002073a02ac5350fe5012e24388648093037c52340438012010c013810c808705bc0008027021a010c0df81128087038c0a98c2d028600840218049032a001c72a80e300aa1f8c0f0822b042e023409c4043985a058c02181988093038c0a98c2d032a022c02580071caa01543f28f5b010a06c48ac87130a0a082431a800700aa1f8c3e480f3032a08140f2819f0bc217b42f58e570dca17dc43086510d7a072c024408b800e3954071845b028608ac0c481388097001c72a804b040a038c17787e300ab22ac114404b8dfe1bf4066404381c6054c003804303cd01263b382631d35010e0038e550286003c0b188ab03561f8c09c808d10c500ee2e68396806f30fc7be82f6804f038c0a98001001e00ec0108027057a436c01080430361009e08981b5001e00dc013803b8042050c160859b21b61f8c22681b11ea612bc047403781c6054a013c02101c6001c3058c35028e06d40a9860b041206c491a88870f061d8c0f04021800e079a00ccabb175e161c29b8ba2800300ec01b802101ca07040da81c5003200044cf89a3133226b44bd82c90635000600c803b000200dc01080e5038e07040da81c50092009c4e68a0714222614251804b0e961772025c0b31425009e013808b009611040f589db008a292c3a5888500aa1a6c1fa82530c620ff48b185190de5022e220898913a20114516874b110a1a6c42b83f504a60ff48b183b2804f009c4c48a23077a421a013c027009702b44bf4027857e07ac4ed8a35008a309404e908714961e94134835b0fb2009c5004049803200ec0008037004203940e381c1036a012c17887e30fca3d5c7ad804900ca30f44c9929f146901964c4929f1445012617887e70efe1f947ad87e31ea6019461e89d11452029c2f983cd087220dc1fc83370b0e012450a406593b6264c52380450abe292c03286cd0cee022c263843f10ae161c1d9408b80ca0ff450f85870a6101965238423086a287c19b837f21e1012e00c803b000200dc01080e5038e07040da81c5139a281c5088985141e16ac242855f00ca28242f9843900950196164809d23de10bc070808b046227cc322864904ba2782025c83721a60cdc2c38a05078201a200cc03b000200dc01080e5038e07040da81c50032131c26087570e8a019402589cd140e26145078a130abe17a48738375141215dc1e08a0480970bc43f187e91ea61e04025898912fe26444ca855f0bd245cc30c898b078215dc4c3404b85e21f8c7a98f57253e012c4e980f113b9012e17887e31eae011452480bd0aee20dc2c3804b144101964cf899912f601144d74019856a0084245803b01ca07040da81c50e3e00644cf899912f6128c264842300ca43544d540658c8a1afc0228677135e14cc6298131133a017c4cd4019804217cc15a802109161c7c322803b01ca06d40e28065012200644e68a09141e0b24612855f21ce10bc3d28a130efe0324365868313e500660e2802101ca00ec15a848b0e3e191403280910256167400c8187000207040da80a513a6011451b84a30192096c12483a6814b0afc7008c24812326144c8898b0abe0bc4217881280cb4354010403b8002008407281c7038206d40e2803b131e283403285f3014628c43999087053e27aa032c9a901ca263c26387570e8a29040518a450aee13e450d85870097434c024c4351b0500ee0e3802101ca263c0e281b50382071c010803713ae289c00082c9148626a450682a3090a0cbc84387e3146212840b685f3098e20dc43790d30c8a13f41e688a51eba2914179803b0e9635fc05482628003071c0da800113ae00dc0e380010316063401080e5038206d40e28a0d0092131c025875706ce19d4116898f1482291417890e90fc6059c06a404b804207140da81c1038e039401b818d031600045068049098e263c51382f10fc61f947ab8f5b1aaa290c51882a3090a1c4441b8645066e1ebc45240498256103c3698239131e290c22385f3088a161c7db87e31eae355407c8bd4800300dc01080e5038e07040da81c50002131c02489d1140e03f44d1898905e21f8c3f48f570f8235540528a23114e2852024c0210002062c0c6803701ca071c0e081b5038a012c03280490e8a024415f831b13b5024654781648093115c18d89db0eae0d9c116852102d627644ee897f05e202dc87487e3234e235c0244065809606d40e289cc8097))) (q (q (ReplayFast.packedGroup 6 0x9440fe820103f607d40458e311c96068c0ca850d1c6a00a409f80171571015e02b805902e240fc043866b0745015e00a81d900ee1e5c06085db007e15f4842808b0cd60b5c107903f00ae4aec121403d87ee0284008807301aa027406080df01d200f403b80010bb63b54041c0e901be028403980c101aa000400d8095253e003c7ab87e30b3500f600085db1bae38fc722839d012a020c513403581d20fdc05080d5013a01cc06f80e1006a00fc00880eb0f2e3f0c00080c10bb60e7c51383f70142004403980d5013a037c07480e1006a03ac03b80010182176c764803d012a020e3078b94807b02ec6e14035806a004c2a08ec51c7638fc0738d78806b004400187af090e19ac25184c9006a020c376820e806b00d400a8cab007903a605080730182000400184470cd6039407440eb9c7a38fc06e8d7881d3000c24483a481cb326c0798c9c806b03040728e3f006a3902072c0c101ca390c01a8e4881cb034c6bc80351af9037e05980a08177037478840738002010c06a8073017602d484380a10166000402180d500e602ec04e80df0bc2284c24987a31eb6000405a8043000628346758c9d140d037e0598043172a284a039c073014102ee50880bb210d035605080d5002201cc4c940d581420044021800100061c2c4c789850166265406a802f13110356160831a819f3c6c76a8dc301a6031e0ae8f2a80e701cc00140b38b6e000a050c01101422642052c0010006111401640a1814a01e60218a0e80cf1d140504027804e000a017c02f193901363968ac48023039400140058542058c2f486ff057a47743f187e51ea61f243618f850e4e32cc00881590a72116c02680ef21ca09ec3dc87bb0c6e416403c800500ce075c0c0817b0206168c37340af8466003c2d782408037010c0008a1100362c242d6814f144d02b60018085018e3272055c2a1001d029e05e8f22805700ac6e4409995b62bc45798aa5014e2b02049c0cd01be1b32047c0151c71009624480251935009e2518026810b049464d4061894211045dd405d8d2a0cdc91e856f0c023d1a02dcdef1aca03546f840558b1a015429a819d075d011e2c380cf00c63672021c0e9000500ae6dd839d1ad1009e848861f1935008621f83371fe9007e07680cf0c5a3702004c5af000f02f400f4003804200240e5810d004e07240dc80070002000c50881050236395417680850fc615a40d74003801207240a980090396043401381b9000600040108113001e0aa4246800705da436c3f1844d1ea632cc17b8f9b028603cc89840218012072c0868027039206e40038001041200840bf8099000606c42334021800e079c01381b102a6000c86d401f819a186a004c021000200240e681bf008e00ac00f8007045500ae0158008803f06fc0e6800103c60694085811510fa1f8c3ea8815003e03fc3338043036d007e09181bf022a007c1388273012e19dc11f822103ba02bc11b81b702a210bc055832d0159011e010830d001300240fc80468013065404582fb032a016c045810d004e0174004810d004e0654045805b00ba04bc030819501160c0440e4009879a0004004808b00b6001c72685870876023c16a84a92332145c38e8511025e082458c405b8012022c155810d004e00040ab824d059e49d402d80930166467c0b880ac8167002404580010556093402d815721a602b2049c08b0012055c05680130816434c283405b83b2324483790768043002400080210096016c15582570cd610f404781d90d46024c01e408f83f20734086802703de06ec0038001083a03ac05980b5011d03ae10c9188816b0aa4007408f821a17a40138007010a04bc10481b1097a1c4c883818280b7008402180ea8043016c0478021021a009c02ec20d00b902ce0af81d5032e0412047c021021a009c00480070002016c0fc82ab03b20944335878d041618cc07e869d001e079c0d48143107e1f1488a405b8042011e05a810c8043002400081cd037e00840758153000e094402d802b016500860e680eb008e00040e68021011e03dc3a480f503c103de0f08001039a0084047892501eb06f41f68142808f06fc0e6816103b606cc087809f008e457c08040f38c3e40e2078c0bd019a3c62027c561009d03b621a804e81cf0d8402740e386d6013a070c42d009d037e215804e81bb0d5402740d786a2013a06ac36f009d034e1b6804e81a30da402740cf8ac6013a066c55d009d0326310834e81871b5c06140b989d202e202ac04d00a9031e0988155000d0306399800680ff121403f40bf84fa4342041c5150385012e05f85ef0516020c220869b0e0a1f4c02540bf80861ffc075400d8a7a122c263800d097e11142bf861d0e36077c1ec912c8027004c1c2804e80e7128c03940bd8782013a05bcfa507be15fa05ac02701d5018e031804e807f0e0c01f804e816739540f381390286003c0d882c10b664372056c381034e013a055c40908aa101a054c0f7025901ce3ab85dc809f02a402780ab00e62812055c0ab130e02a450f813b009e287439989e3053e421c1b88a16809f04ec05a80ad142e013c8738a20815b04ec074804f144202b44c3813b140a0bc41d087e2815b04ec0548a1f019e02b4245870308720f3433892090f16373a056c04f144204ec0738a050582278c92c87e31ea602cc50d80ad13ea) (ReplayFast.packedGroup 6 0x370c6de8dc901ae0bcc6da4021802e000c011847308f60e4c1c8802f03720004003800d0bb600a400c84a10022008401a83b105e6022443486d90dc601bc128841e806b012c2508061082e030c01f402f8002001c00685db002e00a400c80110086022c41b8175027a0cdc0178021006a033c76680e31b3d00d6025825904aa0adc171834080430084002402f800e003400080ae8047000c80d833700460004003800d0bb621940578050805b3cac78d80d31b850036001800109120e2c07283a8800f00a400c801700061c0c2458757000e00340178c3f0a4e00d405b80ed019a34ca006c003000e00a43ab848b0e0600640218005027a022c293813d00c6013c2c38c430069001e00180290e8a1d5c2458019002e12840088001079a001c00680ab06260bc43f187e70efe00b400a80ed019a00dc35986cf0cee191420f8302805b300c6428a80801b0034003c3cd000600a43a287570032005c250801100860004016800f130a284c50785af190a21442308006805b0064000800f0b5e000c0148757079a1d1417887e90f0200e40168a488073000c014875705e21fa43c087e30032000400785af002e12840088c85132200b600a8006801b000c0148757001a0062010c0ed019a3b540388f2a8033010c50680010156004400c80170006003c4c791370fc61f947ad8021144e440c1f18a428043012c17f8a448033005c00184a1002200041e6801900420bc43f1898f135232140dc8a450cea00b40178a26803304f400c8a410086099400a80468033005c00180010042006427b83cd090e289c01b802d85e2290c01687e4806f48243388dce80330f3400880170006128400082f10fc61f9400c8a27005a290c33a898f190a2912016cf5b2206003a010c043141900661e1802c801b182c00a8003001a06e400c85870042131c031804f1b99003630580110086022c017813d001a29d200cc60b0086005401180030372161c0108063009e310c00c8489006b30fc1e940218022010c0068a4c802b0054001400d8006182c0068015887e43c419b802106fe06e441b400d806a000c305800501da03342438439079a17cc00680bd006e01c4764400d800a03b400184a10086000455d81b9106e00343a285db0036031c76a400d8046005400683b1019234cc23e4037817a033407884c71e4500d600280030912182c021802f212e149c17b81b9028e1784066859d009900160218005141d00a62f98002800b002c0018005006e00e4014803b03961d3c01a403b800a290201cc01114a2072c54a4037837e06e45764029800a00a424f82bf0016000c178806d0fc63d5c7a980d918f6025c33b803703960c0c60640378016010c000800301162b8c55b802702ce0264132875b015100d62f98ae28053306c0e58af2800b00d40148037007206e40024039956e01b45794005806e00a401a800b000a2e440368c10806f00a40058011151229440dc800480530004007803500220a840148a47073611344c8830513fd00a60148585000500a601a860b00160044000800315c62a2458e8b910372026c5a3856b00be303c5b78745005200da01ac00b146600e4001800510da1d14002801109a6182c0008003004a00d2002c011000200ec5328a57000a2a6201dc2f10fc6000c1d08a48807306e44d540378006128c000848b05660c1a01ac0ab05da1f947ad8048805f0004001808500ea0092014c0030946122400080ad006e424200bc439000500565d9888f144d00366e28f1d01a6039c06e8f2d1dfe06b4789400b8016000c2de8001001a02ac84380030002010c008800b039606fc006802707ee005c0148697002a098c71c809f130500a64c8802f1329005e3a7875b13260a8c84382a3002e199c52d8a6903562a1200bca6514ae06ac540400d801a005c873800b0006010c014874f142500a600b8003001a002c0df81cb008600d42228039005205a461240298016000c2228017085e003404e81cb00861e947e58029133d00e6217809d022e2b1467780631f2100d63698002802f002c00185bd00f1002e00b8001001600bc873800c805f02ac333400d8022010c4c2400b8022010c0068985001a002c01780350022000400789930336262201ac00d0022265400184a50022002c4c9802f0002003c2d6801705e20e6c3f187e90fce113422788150f021dfc06d898305b602940668081012500be008898e801b000400680ab210d00a603180ca801b00040058043142202d400b842f0d7a0fdc0018a13001e028c25285ad001a0ae416489cd0372051c4cf8a070abe33ac44088830efe1e0404086cc801b002c0218a110002005c35e83f70146000c05a926510f633ac0178a068017010c00880170052002c50990e71309002e0148003002e1af41fb8011008612943a28035013a028c411803918a6148c35386ab00061d1428f86bd008619d40058445001a281c06680a6801700ec005403984be023a01ac043005200444c240298006004400b80010156421c33389950e8a1af402183f70146003c4118981005226242d787a1000e215442d877f0f06024c058867700ce25fa014c011002e000405590870cce00e44ca40178142000c223803d000600d407480df014201cc06a80110086000404180c10bb6079404e849d07ee014402b8d7b192e031471b8e1b04b2)) (q (ReplayFast.packedGroup 4 0x262c00380110016001400080ab00f60b9c3f18f531eae000c036920b18f6444c02280970cee17844fc89d309460ee41db83911eee02e4439854f00661114029807c802728dc4c58f57146a0bfc03f8064801f0004007400d84ca38a45c64007801600140218a08800b000c00b80070122003400b80030942001c00288e30c5a48f2002c029000e072c0df8003002e18b401f90d30002004c64886250ebe00542ce800500c601ac0348d83003e03446c7802b1b96067459f4005800e072c0df8003002e18b401f90d30c4a1d7c3058001000a03b4018801b003a034c00c8d70803b384402a8ea8803700fc86980131922016c75080411c1a06740bc8a9a802b005c00184a1000e06fc0e58001002a132411e862b0c4a18b4009803f1922434c00e800521e203b401640199ace222c6c64015890e000a003c007000613140144007802e000c01480070586004c00a80b70a26229200ac003000e005c00980290dc22292003c01700061284011847308f60e4c1c8802f000e005402e8f92800f000400b8003004611cc23d8393072200bc0dc8c91000e003400c84a10022010c010823500360234178804f00c61f8c3f48c850f8202540a5804b0c0e211c08f85870f65008600b802308f60e4c1c8802f03720004003800d0bb60064010804f00c6) (ReplayFast.packedGroup 3 0x30002010c0058005090e001c0078009039606fc00886bd134a274c0138a23035628d4137875b001a279a008c0030012002c00285bd14650026002800b002602cc5198017000e003c008800b000a0bc43f187e51eae3d6c00480a508420192004c0070022001400a82f10fd21e043f18f57001e00240328003002e004c0008024802f005400380130166002c0028003002e28cc0768745094a033417887e70efe1b3436786770c8a02fc39d40178f42000a009c013002b002c0028a308027002c0028a3700060004008800b000a001c055807b05ce1f8c3f28f5b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28992 : (runProg 6 (evenMask 217) (s28992,get4 s28992 0) p28992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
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
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h64 h72 h76 h78 h80 h88 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28992 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1349,(R (R Z5136 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2210,Z5814,Z2210,Z2210⟩,⟨(R u103 Z2829 103),(R (R Z7087 u71 71) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u1 Z408 1),Z3876,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),Z5282,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6206,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3007,Z7552,Z3007,Z3007⟩⟩,⟨⟨Z897,Z4266,Z897,Z897⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5453,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2525 49),Z6544,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7753 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z5060 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5670,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2676,(R (R Z6798 u68 68) u104 104),Z2676,Z2676⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1384 u28 28),(R (R Z5156 u14 14) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2241,(R (R Z5956 u68 68) u70 70),Z2241,Z2241⟩,⟨Z2871,(R Z7243 u28 28),Z2871,Z2871⟩⟩,⟨⟨Z524,(R (R Z4134 u14 14) u78 78),Z524,Z524⟩,⟨(R u29 Z1502 29),Z5322,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),Z6350,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3034,(R Z7605 u104 104),Z3034,Z3034⟩⟩,⟨⟨Z941,Z4380,Z941,Z941⟩,⟨(R u106 Z1752 106),Z5501,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2557 113),(R Z6608 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3208,(R Z7803 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R Z1172 u24 24),(R (R Z5078 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1945,Z5707,Z1945,Z1945⟩,⟨Z2737,(R (R Z6835 u28 28) u68 68),Z2737,Z2737⟩,Z3460⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨Z1407,(R (R Z5187 u14 14) u78 78),Z1407,Z1407⟩,⟨Z2274,(R Z6004 u68 68),Z2274,Z2274⟩,⟨(R u113 Z2939 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4170 u14 14) u78 78),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1557 29),Z5370,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2471 80),Z6412,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3055,(R Z7692 u28 28),Z3055,Z3055⟩⟩,⟨⟨Z993,Z4550,Z993,Z993⟩,⟨(R u103 Z1809 103),Z5557,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2604 113),Z6654,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3291,Z7844,Z3291,Z3291⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R (R Z5098 u14 14) u78 78),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2042,Z5745,Z2042,Z2042⟩,⟨Z2770,(R Z6863 u68 68),Z2770,Z2770⟩,Z3512⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3847,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1463 u76 76),Z5230,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2313 109),(R (R Z6072 u70 70) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2983,(R Z7517 u28 28),Z2983,Z2983⟩⟩,⟨⟨(R Z776 u71 71),Z4210,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u93 Z1595 93),Z5403,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),(R Z6506 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3089,(R Z7723 u28 28),Z3089,Z3089⟩⟩,⟨⟨Z1042,Z4620,Z1042,Z1042⟩,⟨Z1831,Z5612,Z1831,Z1831⟩,⟨Z2647,(R Z6712 u64 64),Z2647,Z2647⟩,Z3309⟩,⟨⟨(R u93 Z1299 93),(R (R Z5116 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2177 106),Z5783,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2787,(R (R Z6960 u28 28) u70 70),Z2787,Z2787⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1354,(R (R Z5142 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2214,Z5855,Z2214,Z2214⟩,⟨Z2835,(R (R (R Z7127 u28 28) u64 64) u71 71),Z2835,Z2835⟩⟩,⟨⟨Z455,Z3880,Z455,Z455⟩,⟨(R u93 Z1490 93),Z5300,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),(R Z6232 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3016,(R Z7563 u64 64),Z3016,Z3016⟩⟩,⟨⟨Z908,Z4294,Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5460,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z6554,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7769 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1128,(R (R Z5064 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u45 Z1879 45),Z5678,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2680,(R (R Z6807 u28 28) u68 68),Z2680,Z2680⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1389,(R (R Z5162 u14 14) u78 78),Z1389,Z1389⟩,⟨(R u12 Z2249 12),(R Z5974 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u88 Z2879 88),Z7285,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z554,(R (R Z4142 u14 14) u78 78),Z554,Z554⟩,⟨(R u29 Z1509 29),Z5329,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2420 109),(R Z6370 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3042,Z7612,Z3042,Z3042⟩⟩,⟨⟨Z960,Z4398,Z960,Z960⟩,⟨(R u106 Z1758 106),Z5516,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2576 49),(R Z6620 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3234 u64 64),(R (R Z7817 u64 64) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u88 Z1181 88),(R (R Z5084 u14 14) u78 78),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5719,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2747,(R Z6841 u68 68),Z2747,Z2747⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1411,(R (R Z5191 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u106 Z2282 106),(R Z6012 u68 68),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z2959,(R Z7387 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4175 u14 14) u78 78),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1567 29),Z5376,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2482 u104 104),Z6426,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7705 u28 28) u104 104),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4567,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1819,Z5578,Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R Z6672 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3295⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R (R Z5102 u14 14) u78 78),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5749,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2775,(R Z6869 u68 68),Z2775,Z2775⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3855,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1469 29),Z5234,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),(R (R Z6100 u64 64) u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2987,(R Z7531 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4230,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5410,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6513 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3094,(R (R Z7729 u28 28) u64 64),Z3094,Z3094⟩⟩,⟨⟨(R u29 Z1057 29),Z4683,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1835,Z5620,Z1835,Z1835⟩,⟨Z2651,(R (R Z6725 u68 68) u70 70),Z2651,Z2651⟩,Z3314⟩,⟨⟨Z1317,(R (R Z5122 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u106 Z2182 106),Z5787,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2796,(R (R (R Z6991 u28 28) u64 64) u70 70),Z2796,Z2796⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1358,(R (R Z5146 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2230,Z5861,Z2230,Z2230⟩,⟨Z2846,(R Z7152 u71 71),Z2846,Z2846⟩⟩,⟨⟨(R u106 Z495 106),Z3884,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1494 93),Z5305,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2363 109),Z6266,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3023,(R (R Z7580 u28 28) u104 104),Z3023,Z3023⟩⟩,⟨⟨Z927,Z4314,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5476,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6572 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3181 u64 64),Z7777,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1139,(R (R Z5070 u14 14) u78 78),Z1139,Z1139⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5695,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2708 113),(R Z6813 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1393,(R (R Z5179 u14 14) u78 78),Z1393,Z1393⟩,⟨(R u12 Z2260 12),(R (R Z5986 u28 28) u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2893,Z7315,Z2893,Z2893⟩⟩,⟨⟨Z558,(R (R Z4150 u14 14) u78 78),Z558,Z558⟩,⟨(R u93 Z1531 93),Z5352,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2424 109),Z6382,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3046,(R Z7622 u64 64),Z3046,Z3046⟩⟩,⟨⟨Z980,Z4490,Z980,Z980⟩,⟨(R Z1787 u39 39),Z5531,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2586 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3244,Z7823,Z3244,Z3244⟩⟩,⟨⟨(R u88 Z1228 88),(R (R Z5088 u14 14) u78 78),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u103 Z2015 103),Z5723,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2751,(R Z6849 u68 68),Z2751,Z2751⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3826,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1443,Z5205,Z1443,Z1443⟩,⟨(R u45 Z2300 45),(R Z6020 u68 68),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2970 u42 42),(R Z7490 u28 28),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4183 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),Z5380,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),Z6434,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3080,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u88 Z1020 88),Z4580,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1823,Z5587,Z1823,Z1823⟩,⟨Z2626,Z6682,Z2626,Z2626⟩,Z3299⟩,⟨⟨Z1254,(R (R Z5106 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5760,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2779,(R (R Z6877 u64 64) u68 68),Z2779,Z2779⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z3860,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u29 Z1473 29),Z5257,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R Z6148 u71 71),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u106 Z2991 106),(R Z7541 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4238,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5415,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6520 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3098,Z7734,Z3098,Z3098⟩⟩,⟨⟨(R u93 Z1082 93),Z4692,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1839,Z5643,Z1839,Z1839⟩,⟨Z2665,(R (R Z6741 u68 68) u71 71),Z2665,Z2665⟩,Z3318⟩,⟨⟨(R Z1330 u28 28),(R (R Z5126 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2186 106),Z5805,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2815,(R (R Z7010 u70 70) u104 104),Z2815,Z2815⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1380,(R (R Z5152 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2237,Z5868,Z2237,Z2237⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7166 u64 64) u71 71),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4123 u14 14) u78 78),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1498 93),Z5311,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z6278,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3030,(R Z7585 u28 28),Z3030,Z3030⟩⟩,⟨⟨Z932,Z4346,Z932,Z932⟩,⟨Z1735,Z5494,Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z6584,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3199,(R Z7797 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z1161,(R (R Z5074 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1937,Z5701,Z1937,Z1937⟩,⟨(R u113 Z2720 113),(R (R (R Z6831 u28 28) u68 68) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3771,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1400,(R (R Z5183 u14 14) u78 78),Z1400,Z1400⟩,⟨(R u106 Z2269 106),(R Z5994 u68 68),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u113 Z2921 113),(R (R Z7352 u28 28) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4156 u14 14) u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1553,Z5363,Z1553,Z1553⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6398 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3050,(R Z7631 u64 64),Z3050,Z3050⟩⟩,⟨⟨Z986,Z4530,Z986,Z986⟩,⟨(R u103 Z1797 103),Z5545,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2590 49),Z6638,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3259,Z7828,Z3259,Z3259⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R (R Z5092 u14 14) u78 78),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),Z5740,(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,⟨Z2762,(R (R Z6856 u68 68) u104 104),Z2762,Z2762⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1454,Z5220,Z1454,Z1454⟩,⟨(R u45 Z2304 45),(R (R Z6028 u64 64) u68 68),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2976,(R Z7500 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R Z747 u16 16),Z4190,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),Z5386,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2502 49),(R Z6448 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3085,(R (R Z7717 u28 28) u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u88 Z1028 88),Z4606,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1827,Z5605,Z1827,Z1827⟩,⟨Z2642,Z6690,Z2642,Z2642⟩,Z3303⟩,⟨⟨(R u93 Z1281 93),(R (R Z5112 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2165 106),Z5779,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2783,(R Z6946 u70 70),Z2783,Z2783⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z3868,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1478 29),Z5263,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2325 109),Z6182,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3002,(R (R Z7545 u64 64) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4251,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5438,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2521 113),(R (R Z6531 u28 28) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3102,(R (R Z7747 u64 64) u104 104),Z3102,Z3102⟩⟩,⟨⟨Z1114,Z4720,Z1114,Z1114⟩,⟨Z1852,Z5659,Z1852,Z1852⟩,⟨Z2671,(R Z6772 u68 68),Z2671,Z2671⟩,Z3325⟩,⟨⟨Z1344,(R (R Z5132 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2197,Z5810,Z2197,Z2197⟩,⟨(R u103 Z2821 103),(R (R Z7021 u64 64) u70 70),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1350,(R (R Z5137 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2211,Z5815,Z2211,Z2211⟩,⟨(R u103 Z2830 103),(R Z7089 u71 71),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z434 65),Z3877,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1487 93),Z5283,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),Z6210,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3009,(R Z7556 u64 64),Z3009,Z3009⟩⟩,⟨⟨Z901,Z4270,Z901,Z901⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5454,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z6548,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7758 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z5061 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R Z1869 u68 68) u104 104),Z5671,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2677,(R Z6799 u68 68),Z2677,Z2677⟩,Z3339⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R Z1385 u28 28),(R (R Z5159 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2242,(R (R Z5960 u68 68) u71 71),Z2242,Z2242⟩,⟨(R u88 Z2873 88),(R Z7244 u28 28),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z531,(R (R Z4137 u14 14) u78 78),Z531,Z531⟩,⟨(R u29 Z1504 29),Z5323,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6352,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3035,(R Z7606 u104 104),Z3035,Z3035⟩⟩,⟨⟨Z954,Z4382,Z954,Z954⟩,⟨(R u106 Z1753 106),Z5502,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2558 113),(R Z6610 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3209,(R (R Z7807 u64 64) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u88 Z1175 88),(R (R Z5079 u14 14) u78 78),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1956,Z5708,Z1956,Z1956⟩,⟨Z2738,(R (R (R Z6838 u28 28) u64 64) u68 68),Z2738,Z2738⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1408,(R (R Z5188 u14 14) u78 78),Z1408,Z1408⟩,⟨Z2276,(R Z6006 u68 68),Z2276,Z2276⟩,⟨Z2942,Z7377,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4171 u14 14) u78 78),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1564 29),Z5371,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2474 80),(R Z6420 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3060,(R (R Z7696 u28 28) u64 64),Z3060,Z3060⟩⟩,⟨⟨Z999,Z4552,Z999,Z999⟩,⟨(R u103 Z1810 103),Z5558,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2605 113),Z6656,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3292,Z7846,Z3292,Z3292⟩⟩,⟨⟨(R u88 Z1240 88),(R (R Z5099 u14 14) u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2044,Z5746,Z2044,Z2044⟩,⟨Z2771,(R Z6864 u68 68),Z2771,Z2771⟩,Z3527⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3848,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1464 u76 76),Z5231,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2314 109),(R Z6082 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u106 Z2984 106),(R (R Z7521 u28 28) u64 64),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4212,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1604,Z5405,Z1604,Z1604⟩,⟨(R u113 Z2509 113),(R Z6508 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3091,(R Z7724 u28 28),Z3091,Z3091⟩⟩,⟨⟨(R u29 Z1044 29),Z4674,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z5613,Z1832,Z1832⟩,⟨Z2648,(R (R Z6717 u68 68) u70 70),Z2648,Z2648⟩,Z3311⟩,⟨⟨Z1304,(R (R Z5117 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u106 Z2178 106),Z5784,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2789,(R (R Z6970 u64 64) u70 70),Z2789,Z2789⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3660,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1355,(R (R Z5143 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2223,Z5856,Z2223,Z2223⟩,⟨Z2840,(R (R Z7136 u64 64) u71 71),Z2840,Z2840⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨(R u93 Z1491 93),Z5302,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2358 109),(R Z6250 u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3017,(R Z7565 u64 64),Z3017,Z3017⟩⟩,⟨⟨Z923,Z4298,Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5464,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z6560,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3158,(R Z7770 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u88 Z1132 88),(R (R Z5067 u14 14) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5679,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2681,(R (R Z6810 u68 68) u104 104),Z2681,Z2681⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1390,(R (R Z5163 u14 14) u78 78),Z1390,Z1390⟩,⟨Z2250,(R Z5976 u68 68),Z2250,Z2250⟩,⟨(R u88 Z2881 88),(R Z7286 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z555,(R (R Z4143 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1527 93),Z5335,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),(R Z6372 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3043,Z7614,Z3043,Z3043⟩⟩,⟨⟨Z962,Z4418,Z962,Z962⟩,⟨Z1761,Z5522,Z1761,Z1761⟩,⟨(R u49 Z2577 49),(R Z6624 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3235 u64 64),Z7818,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u88 Z1183 88),(R (R Z5085 u14 14) u78 78),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5720,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2748,(R Z6842 u68 68),Z2748,Z2748⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1412,(R (R Z5192 u14 14) u78 78),Z1412,Z1412⟩,⟨(R Z2293 u76 76),(R Z6014 u68 68),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2964,Z7389,Z2964,Z2964⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4178 u14 14) u78 78),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1568 29),Z5377,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),Z6428,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3076 u28 28),(R (R Z7706 u28 28) u104 104),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4568,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1820,Z5579,Z1820,Z1820⟩,⟨(R u113 Z2615 113),Z6674,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3296⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R (R Z5103 u14 14) u78 78),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2083,Z5750,Z2083,Z2083⟩,⟨Z2776,(R Z6870 u68 68),Z2776,Z2776⟩,Z3538⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3856,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u29 Z1470 29),Z5236,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R Z6120 u71 71),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u106 Z2988 106),(R Z7538 u64 64),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4231,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5411,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6514 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3095,(R (R Z7731 u28 28) u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u93 Z1070 93),Z4684,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,Z5621,Z1836,Z1836⟩,⟨Z2652,(R (R (R Z6730 u64 64) u68 68) u70 70),Z2652,Z2652⟩,Z3315⟩,⟨⟨Z1327,(R (R Z5123 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u106 Z2183 106),Z5788,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2802,(R Z6994 u70 70),Z2802,Z2802⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1359,(R (R Z5147 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2231,Z5863,Z2231,Z2231⟩,⟨Z2852,(R Z7154 u71 71),Z2852,Z2852⟩⟩,⟨⟨(R u106 Z505 106),Z3885,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1495 93),Z5306,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z6270,Z2382,Z2382⟩,⟨Z3026,(R Z7581 u28 28),Z3026,Z3026⟩⟩,⟨⟨Z928,Z4318,Z928,Z928⟩,⟨Z1712,Z5478,Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z6576,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3182 u64 64),Z7778,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z1146 u70 70),(R (R Z5071 u14 14) u78 78),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5697,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2713 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1394,(R (R Z5180 u14 14) u78 78),Z1394,Z1394⟩,⟨(R u12 Z2261 12),(R (R Z5988 u28 28) u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u49 Z2895 49),(R Z7321 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4151 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1533 93),Z5353,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,Z6386,Z2435,Z2435⟩,⟨Z3047,Z7625,Z3047,Z3047⟩⟩,⟨⟨Z983,Z4492,Z983,Z983⟩,⟨(R Z1788 u39 39),Z5533,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),Z6630,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3246,Z7825,Z3246,Z3246⟩⟩,⟨⟨(R u88 Z1229 88),(R (R Z5089 u14 14) u78 78),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5724,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2754,(R Z6850 u68 68),Z2754,Z2754⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3827,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1446,Z5213,Z1446,Z1446⟩,⟨(R u45 Z2301 45),(R Z6022 u68 68),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2972 u42 42),(R Z7493 u104 104),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4186 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),Z5381,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2497 49),Z6440,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3081,(R Z7712 u28 28),Z3081,Z3081⟩⟩,⟨⟨(R u88 Z1022 88),Z4582,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1824,Z5594,Z1824,Z1824⟩,⟨Z2628,Z6684,Z2628,Z2628⟩,Z3300⟩,⟨⟨(R u29 Z1255 29),(R (R Z5109 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z5774,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2780,(R (R Z6880 u64 64) u68 68),Z2780,Z2780⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z3861,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1475 29),Z5258,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),(R Z6150 u71 71),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u106 Z2992 106),(R Z7542 u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4239,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1637 88),Z5416,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2517 113),(R Z6524 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3099,Z7735,Z3099,Z3099⟩⟩,⟨⟨(R u93 Z1083 93),Z4702,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1843,Z5645,Z1843,Z1843⟩,⟨Z2668,(R (R Z6742 u68 68) u71 71),Z2668,Z2668⟩,Z3319⟩,⟨⟨Z1335,(R (R Z5127 u14 14) u78 78),Z1335,Z1335⟩,⟨(R u106 Z2187 106),Z5807,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u103 Z2816 103),(R (R (R Z7015 u64 64) u70 70) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1381 u28 28),(R (R Z5153 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2238,Z5870,Z2238,Z2238⟩,⟨(R (R Z2866 u24 24) u64 64),Z7183,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4124 u14 14) u78 78),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1499 93),Z5313,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z6282,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3031,(R (R Z7587 u28 28) u64 64),Z3031,Z3031⟩⟩,⟨⟨Z933,Z4354,Z933,Z933⟩,⟨(R Z1736 u42 42),Z5495,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2554 113),(R Z6599 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3205,(R Z7798 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z1165,(R (R Z5075 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1939,Z5702,Z1939,Z1939⟩,⟨Z2731,(R (R Z6832 u28 28) u68 68),Z2731,Z2731⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1402,(R (R Z5184 u14 14) u78 78),Z1402,Z1402⟩,⟨(R u106 Z2270 106),(R Z5996 u68 68),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u113 Z2928 113),Z7355,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4166 u14 14) u78 78),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1554 29),Z5364,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6400 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3051,(R Z7632 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z988,Z4534,Z988,Z988⟩,⟨(R u103 Z1798 103),Z5546,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2591 49),Z6648,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3260,(R Z7829 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R (R Z5093 u14 14) u78 78),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u104 104),Z5741,(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R u103 (R Z2028 u71 71) 103) u104 104)⟩,⟨Z2764,(R (R Z6857 u68 68) u104 104),Z2764,Z2764⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1460 u76 76),Z5221,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2305 45),(R (R Z6058 u28 28) u70 70),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u106 Z2978 106),(R (R Z7514 u28 28) u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z748 u16 16),Z4198,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1592 93),Z5387,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),(R Z6496 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3086,(R Z7718 u28 28),Z3086,Z3086⟩⟩,⟨⟨Z1030,Z4612,Z1030,Z1030⟩,⟨Z1828,Z5606,Z1828,Z1828⟩,⟨Z2644,Z6694,Z2644,Z2644⟩,Z3304⟩,⟨⟨(R u93 Z1286 93),(R (R Z5113 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2170 106),Z5780,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2784,(R (R Z6951 u70 70) u104 104),Z2784,Z2784⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z3873,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1483 29),Z5265,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),(R Z6190 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3003,Z7546,Z3003,Z3003⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4252,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5441,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨Z2522,(R (R Z6532 u28 28) u64 64),Z2522,Z2522⟩,⟨Z3104,Z7748,Z3104,Z3104⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z5057 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1858,Z5660,Z1858,Z1858⟩,⟨Z2672,(R Z6774 u68 68),Z2672,Z2672⟩,Z3326⟩,⟨⟨Z1345,(R (R Z5133 u14 14) u78 78),Z1345,Z1345⟩,⟨Z2198,Z5811,Z2198,Z2198⟩,⟨Z2822,(R Z7029 u70 70),Z2822,Z2822⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1351,(R (R Z5138 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2212,Z5816,Z2212,Z2212⟩,⟨(R u103 Z2832 103),(R (R Z7094 u64 64) u71 71),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1488 93),Z5284,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),Z6214,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3011,Z7559,Z3011,Z3011⟩⟩,⟨⟨Z906,Z4274,Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5455,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),Z6550,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7761,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u88 Z1122 88),(R (R Z5062 u14 14) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5675,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2678,(R Z6801 u68 68),Z2678,Z2678⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1386,(R (R Z5160 u14 14) u78 78),Z1386,Z1386⟩,⟨Z2247,(R Z5962 u68 68),Z2247,Z2247⟩,⟨(R u88 Z2875 88),(R (R Z7247 u28 28) u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z550,(R (R Z4138 u14 14) u78 78),Z550,Z550⟩,⟨(R u29 Z1505 29),Z5324,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),(R Z6358 u28 28),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3037,(R Z7608 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z957,Z4384,Z957,Z957⟩,⟨(R u106 Z1755 106),Z5505,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2574,(R Z6612 u104 104),Z2574,Z2574⟩,⟨Z3211,(R Z7810 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u88 Z1178 88),(R (R Z5082 u14 14) u78 78),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1967,Z5712,Z1967,Z1967⟩,⟨Z2742,(R Z6839 u68 68),Z2742,Z2742⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1409,(R (R Z5189 u14 14) u78 78),Z1409,Z1409⟩,⟨(R u106 Z2279 106),(R Z6008 u68 68),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2946,Z7378,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4172 u14 14) u78 78),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1565 29),Z5372,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2477 80),Z6422,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3066,(R Z7699 u28 28),Z3066,Z3066⟩⟩,⟨⟨Z1005,Z4556,Z1005,Z1005⟩,⟨Z1815,Z5572,Z1815,Z1815⟩,⟨(R u113 Z2612 113),Z6668,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3293,(R Z7848 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R (R Z5100 u14 14) u78 78),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2047,Z5747,Z2047,Z2047⟩,⟨Z2773,(R Z6865 u68 68),Z2773,Z2773⟩,Z3528⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3850,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1465 u76 76),Z5232,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2315 109),(R Z6084 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2985,(R Z7523 u104 104),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4216,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1606,Z5408,Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z6510 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3092,(R Z7725 u28 28),Z3092,Z3092⟩⟩,⟨⟨(R u29 Z1050 29),Z4678,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1833,Z5614,Z1833,Z1833⟩,⟨Z2649,(R (R (R Z6723 u68 68) u70 70) u104 104),Z2649,Z2649⟩,Z3312⟩,⟨⟨Z1307,(R (R Z5118 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u106 Z2179 106),Z5785,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2791,(R (R Z6986 u28 28) u70 70),Z2791,Z2791⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1356,(R (R Z5144 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2224,Z5857,Z2224,Z2224⟩,⟨Z2841,(R (R Z7145 u71 71) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z462 12),Z3882,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1492 93),Z5303,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6252 u28 28),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3018,(R Z7566 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z924,Z4306,Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5467,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),Z6564,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3179 u64 64),(R (R Z7775 u64 64) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u88 Z1134 88),(R (R Z5068 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1905 109),Z5693,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),(R Z6811 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1391,(R (R Z5164 u14 14) u78 78),Z1391,Z1391⟩,⟨(R u12 Z2251 12),(R Z5978 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u88 Z2884 88),(R Z7309 u28 28),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z556,(R (R Z4146 u14 14) u78 78),Z556,Z556⟩,⟨(R u93 Z1528 93),Z5341,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6378,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3044,(R Z7617 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z967,Z4446,Z967,Z967⟩,⟨Z1765,Z5526,Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R (R Z6625 u64 64) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3237,Z7819,Z3237,Z3237⟩⟩,⟨⟨Z1187,(R (R Z5086 u14 14) u78 78),Z1187,Z1187⟩,⟨(R Z1975 u70 70),Z5721,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2749,(R (R Z6847 u64 64) u68 68),Z2749,Z2749⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1440,Z5197,Z1440,Z1440⟩,⟨(R u45 Z2297 45),(R Z6016 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2967 u42 42),Z7390,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4179 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1569 29),Z5378,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2492 49),Z6430,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7707 u28 28) u104 104),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4574,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1821,Z5580,Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3297⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),(R (R Z5104 u14 14) u78 78),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5751,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2777,(R (R Z6873 u64 64) u68 68),Z2777,Z2777⟩,Z3540⟩⟩,⟨⟨⟨Z257,Z3857,Z257,Z257⟩,⟨(R u29 Z1471 29),Z5242,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),(R (R Z6126 u28 28) u71 71),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u106 Z2989 106),(R Z7539 u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4234,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5412,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6516 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3096,(R (R Z7732 u28 28) u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u93 Z1076 93),Z4690,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z5638,Z1837,Z1837⟩,⟨Z2659,(R (R Z6734 u68 68) u71 71),Z2659,Z2659⟩,Z3316⟩,⟨⟨(R Z1328 u28 28),(R (R Z5124 u14 14) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2184 106),Z5802,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2805,(R (R Z7000 u64 64) u70 70),Z2805,Z2805⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1360,(R (R Z5148 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2235,Z5864,Z2235,Z2235⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7157 u64 64) u71 71),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3886,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1496 93),Z5307,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z6274,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3028,(R Z7582 u28 28),Z3028,Z3028⟩⟩,⟨⟨Z930,Z4330,Z930,Z930⟩,⟨(R Z1733 u42 42),Z5479,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2551 113),Z6580,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3195,(R Z7781 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z1148,(R (R Z5072 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1924,Z5699,Z1924,Z1924⟩,⟨(R u113 Z2714 113),(R (R Z6829 u28 28) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1395,(R (R Z5181 u14 14) u78 78),Z1395,Z1395⟩,⟨(R u12 Z2262 12),(R Z5990 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u49 Z2902 49),Z7327,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4154 u14 14) u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1535 93),Z5358,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2456 u64 64),Z6392,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3048,(R Z7626 u64 64),Z3048,Z3048⟩⟩,⟨⟨Z984,Z4514,Z984,Z984⟩,⟨Z1789,Z5537,Z1789,Z1789⟩,⟨(R u49 Z2588 49),Z6632,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3247,(R Z7826 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R (R Z5090 u14 14) u78 78),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u104 104),Z5738,(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104)⟩,⟨Z2757,(R Z6851 u68 68),Z2757,Z2757⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1448,Z5217,Z1448,Z1448⟩,⟨(R u45 Z2302 45),(R Z6024 u68 68),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2973,Z7494,Z2973,Z2973⟩⟩,⟨⟨Z724,(R (R Z4187 u14 14) u78 78),Z724,Z724⟩,⟨(R u93 Z1583 93),Z5384,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2499 49),Z6444,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3082,(R Z7713 u28 28),Z3082,Z3082⟩⟩,⟨⟨Z1024,Z4588,Z1024,Z1024⟩,⟨Z1825,Z5603,Z1825,Z1825⟩,⟨Z2640,(R Z6686 u64 64),Z2640,Z2640⟩,Z3301⟩,⟨⟨(R u29 Z1260 29),(R (R Z5110 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2122 109),Z5775,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2781,(R (R Z6883 u64 64) u68 68),Z2781,Z2781⟩,Z3572⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3864,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1476 29),Z5259,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2323 109),(R (R Z6168 u64 64) u71 71),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2994,(R Z7543 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4243,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1641 88),Z5426,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2518 113),(R Z6528 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3100,(R Z7741 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z1091,Z4706,Z1091,Z1091⟩,⟨Z1846,Z5646,Z1846,Z1846⟩,⟨Z2669,(R (R (R Z6747 u64 64) u68 68) u71 71),Z2669,Z2669⟩,Z3320⟩,⟨⟨Z1336,(R (R Z5128 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u106 Z2188 106),Z5808,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2818,(R Z7017 u70 70),Z2818,Z2818⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3724,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1382 u28 28),(R (R Z5154 u14 14) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2239,Z5871,Z2239,Z2239⟩,⟨Z2867,(R Z7207 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4126 u14 14) u78 78),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1500,Z5316,Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z6286,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3032,(R Z7596 u64 64),Z3032,Z3032⟩⟩,⟨⟨Z934,Z4362,Z934,Z934⟩,⟨(R u106 Z1749 106),Z5496,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2555 113),(R Z6600 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3206,(R Z7799 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z1167,(R (R Z5076 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1940,Z5704,Z1940,Z1940⟩,⟨Z2734,(R (R Z6833 u28 28) u68 68),Z2734,Z2734⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1403,(R (R Z5185 u14 14) u78 78),Z1403,Z1403⟩,⟨(R u106 Z2271 106),(R (R Z6000 u68 68) u104 104),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u113 Z2933 113),Z7363,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z564,(R (R Z4167 u14 14) u78 78),Z564,Z564⟩,⟨(R u29 Z1555 29),Z5367,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6406 u28 28),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3052,(R Z7688 u28 28),Z3052,Z3052⟩⟩,⟨⟨Z989,Z4538,Z989,Z989⟩,⟨Z1799,Z5554,Z1799,Z1799⟩,⟨(R u113 Z2602 113),(R Z6651 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3261,Z7835,Z3261,Z3261⟩⟩,⟨⟨(R u88 Z1236 88),(R (R Z5096 u14 14) u78 78),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u103 (R Z2029 u71 71) 103),Z5742,(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨Z2768,(R (R Z6858 u68 68) u104 104),Z2768,Z2768⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3842,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1461,Z5225,Z1461,Z1461⟩,⟨(R u45 Z2306 45),(R (R Z6060 u28 28) u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2979,(R Z7515 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z756 80),Z4200,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1593 93),Z5388,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),(R Z6500 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3087,(R Z7719 u28 28),Z3087,Z3087⟩⟩,⟨⟨(R u88 Z1033 88),Z4614,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1829,Z5607,Z1829,Z1829⟩,⟨Z2645,(R Z6700 u64 64),Z2645,Z2645⟩,Z3305⟩,⟨⟨(R u93 Z1287 93),(R (R Z5114 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2171 106),Z5781,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2785,(R Z6953 u70 70),Z2785,Z2785⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),Z3874,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1484 93),Z5267,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),(R Z6192 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3005,Z7548,Z3005,Z3005⟩⟩,⟨⟨Z883,Z4254,Z883,Z883⟩,⟨(R u88 Z1650 88),Z5449,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2523 49),Z6536,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7749,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z5058 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1865 u104 104),Z5667,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2674,(R (R Z6778 u64 64) u68 68),Z2674,Z2674⟩,Z3331⟩,⟨⟨Z1347,(R (R Z5134 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2199,Z5812,Z2199,Z2199⟩,⟨(R u103 Z2823 103),(R (R Z7030 u64 64) u70 70),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1353,(R (R Z5139 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2213,Z5854,Z2213,Z2213⟩,⟨(R u103 Z2833 103),(R Z7101 u71 71),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1489 93),Z5298,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6216,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3012,(R Z7560 u64 64),Z3012,Z3012⟩⟩,⟨⟨Z907,Z4290,Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5459,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z6552,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7762 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u88 Z1125 88),(R (R Z5063 u14 14) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1871,Z5676,Z1871,Z1871⟩,⟨Z2679,(R (R Z6805 u64 64) u68 68),Z2679,Z2679⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1388,(R (R Z5161 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2248,(R Z5966 u68 68),Z2248,Z2248⟩,⟨Z2877,(R Z7282 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z551,(R (R Z4139 u14 14) u78 78),Z551,Z551⟩,⟨(R u29 Z1507 29),Z5325,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6360 u28 28),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3038,(R (R Z7611 u64 64) u104 104),Z3038,Z3038⟩⟩,⟨⟨Z959,Z4386,Z959,Z959⟩,⟨(R u106 Z1756 106),Z5508,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2575,(R Z6616 u104 104),Z2575,Z2575⟩,⟨(R Z3233 u64 64),(R (R Z7811 u64 64) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u88 Z1179 88),(R (R Z5083 u14 14) u78 78),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1971 u104 104),Z5714,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2743,(R (R Z6840 u68 68) u104 104),Z2743,Z2743⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3801,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1410,(R (R Z5190 u14 14) u78 78),Z1410,Z1410⟩,⟨(R u106 Z2280 106),(R Z6010 u68 68),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2953,(R Z7382 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4174 u14 14) u78 78),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1566 29),Z5373,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2480 80),Z6424,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7704 u28 28) u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4565,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1818,Z5574,Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R Z6670 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3294⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R (R Z5101 u14 14) u78 78),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5748,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2774,(R (R Z6868 u64 64) u68 68),Z2774,Z2774⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3854,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1468 29),Z5233,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),(R Z6092 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u106 Z2986 106),(R Z7530 u64 64),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u80 Z813 80),Z4220,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5409,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2511 113),(R Z6512 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3093,(R (R Z7726 u28 28) u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u29 Z1051 29),Z4679,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1834,Z5616,Z1834,Z1834⟩,⟨Z2650,(R (R Z6724 u68 68) u70 70),Z2650,Z2650⟩,Z3313⟩,⟨⟨Z1316,(R (R Z5121 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u106 Z2180 106),Z5786,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2792,(R (R Z6987 u28 28) u70 70),Z2792,Z2792⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1357,(R (R Z5145 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2225,Z5860,Z2225,Z2225⟩,⟨Z2843,(R (R (R Z7151 u64 64) u71 71) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z473 12),Z3883,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1493 93),Z5304,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6254,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3021,(R Z7578 u28 28),Z3021,Z3021⟩⟩,⟨⟨Z926,Z4310,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5468,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6568 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3180 u64 64),Z7776,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u88 Z1136 88),(R (R Z5069 u14 14) u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1906 109),Z5694,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2705,(R Z6812 u68 68),Z2705,Z2705⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1392,(R (R Z5178 u14 14) u78 78),Z1392,Z1392⟩,⟨(R u12 Z2252 12),(R Z5980 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z2887 u104 104),(R Z7312 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z557,(R (R Z4147 u14 14) u78 78),Z557,Z557⟩,⟨(R u93 Z1530 93),Z5347,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6380,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3045,Z7618,Z3045,Z3045⟩⟩,⟨⟨Z971,Z4470,Z971,Z971⟩,⟨(R Z1786 u39 39),Z5527,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2579 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3242,(R Z7822 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z1200 u71 71),(R (R Z5087 u14 14) u78 78),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5722,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2750,(R (R Z6848 u68 68) u104 104),Z2750,Z2750⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3825,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1441,Z5203,Z1441,Z1441⟩,⟨(R u45 Z2298 45),(R Z6018 u68 68),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2969 u42 42),(R Z7391 u64 64),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4182 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),Z5379,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2493 49),Z6432,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7708 u28 28) u104 104),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u88 Z1016 88),Z4576,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1822,Z5583,Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z6680,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3298⟩,⟨⟨(R u88 Z1249 88),(R (R Z5105 u14 14) u78 78),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5758,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2778,(R Z6876 u68 68),Z2778,Z2778⟩,Z3555⟩⟩,⟨⟨⟨Z266,Z3858,Z266,Z266⟩,⟨(R u29 Z1472 29),Z5253,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2320 109),(R (R Z6128 u28 28) u71 71),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2990,(R Z7540 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4236,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5413,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6518 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3097,(R Z7733 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u93 Z1077 93),Z4691,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,Z5640,Z1838,Z1838⟩,⟨Z2662,(R (R Z6735 u68 68) u71 71),Z2662,Z2662⟩,Z3317⟩,⟨⟨(R Z1329 u28 28),(R (R Z5125 u14 14) u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2185 106),Z5803,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2810 u39 39),(R (R Z7009 u70 70) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1375,(R (R Z5151 u14 14) u78 78),Z1375,Z1375⟩,⟨Z2236,Z5867,Z2236,Z2236⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7165 u71 71),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4122 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1497 93),Z5309,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z6276,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3029,(R Z7583 u28 28),Z3029,Z3029⟩⟩,⟨⟨Z931,Z4334,Z931,Z931⟩,⟨(R Z1734 u42 42),Z5480,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2552 113),Z6582,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3197,Z7789,Z3197,Z3197⟩⟩,⟨⟨Z1160,(R (R Z5073 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1936,Z5700,Z1936,Z1936⟩,⟨(R u113 Z2719 113),(R (R Z6830 u28 28) u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1396,(R (R Z5182 u14 14) u78 78),Z1396,Z1396⟩,⟨(R Z2263 u42 42),(R Z5992 u68 68),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u49 Z2908 49),(R Z7348 u28 28),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4155 u14 14) u78 78),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1552 u78 78),Z5360,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6396,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3049,(R Z7629 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z985,Z4518,Z985,Z985⟩,⟨(R u103 Z1796 103),Z5541,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2589 49),Z6634,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3258,Z7827,Z3258,Z3258⟩⟩,⟨⟨(R u88 Z1231 88),(R (R Z5091 u14 14) u78 78),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u104 104),Z5739,(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104)⟩,⟨Z2759,(R (R Z6855 u64 64) u68 68),Z2759,Z2759⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1452,Z5219,Z1452,Z1452⟩,⟨(R u45 Z2303 45),(R (R Z6026 u64 64) u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u106 Z2975 106),Z7496,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4188 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1590 93),Z5385,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2500 49),(R Z6446 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3083,(R Z7714 u28 28),Z3083,Z3083⟩⟩,⟨⟨(R u88 Z1026 88),Z4600,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1826,Z5604,Z1826,Z1826⟩,⟨Z2641,(R Z6688 u64 64),Z2641,Z2641⟩,Z3302⟩,⟨⟨Z1278,(R (R Z5111 u14 14) u78 78),Z1278,Z1278⟩,⟨(R u109 Z2128 109),Z5776,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2782,(R Z6925 u70 70),Z2782,Z2782⟩,Z3574⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3866,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1477 29),Z5262,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6170,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2999,(R Z7544 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4244,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1643 88),Z5432,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2519 113),(R (R Z6529 u28 28) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3101,(R Z7742 u104 104),Z3101,Z3101⟩⟩,⟨⟨Z1095,Z4714,Z1095,Z1095⟩,⟨Z1847,Z5658,Z1847,Z1847⟩,⟨Z2670,(R (R Z6768 u28 28) u68 68),Z2670,Z2670⟩,Z3321⟩,⟨⟨Z1341,(R (R Z5129 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2189,Z5809,Z2189,Z2189⟩,⟨(R u103 Z2819 103),(R Z7018 u70 70),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3726,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1383 u28 28),(R (R Z5155 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2240,Z5872,Z2240,Z2240⟩,⟨(R u88 Z2870 88),(R Z7216 u28 28),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4130 u14 14) u78 78),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1501 29),Z5318,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2398 45),(R Z6292 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3033,(R Z7604 u64 64),Z3033,Z3033⟩⟩,⟨⟨Z936,Z4378,Z936,Z936⟩,⟨Z1751,Z5499,Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R Z6604 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3207,(R (R Z7802 u64 64) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R Z1170 u24 24),(R (R Z5077 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1943,Z5705,Z1943,Z1943⟩,⟨Z2736,(R (R Z6834 u28 28) u68 68),Z2736,Z2736⟩,Z3434⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3793,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1406,(R (R Z5186 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2273,(R Z6002 u68 68),Z2273,Z2273⟩,⟨(R u113 Z2934 113),(R Z7370 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4169 u14 14) u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1556 29),Z5368,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2468 80),(R Z6408 u28 28),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3054,(R Z7691 u28 28),Z3054,Z3054⟩⟩,⟨⟨Z992,Z4542,Z992,Z992⟩,⟨(R u103 Z1808 103),Z5556,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2603 113),(R Z6652 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3263,(R Z7836 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),(R (R Z5097 u14 14) u78 78),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2041,Z5743,Z2041,Z2041⟩,⟨Z2769,(R (R (R Z6862 u64 64) u68 68) u104 104),Z2769,Z2769⟩,Z3506⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3845,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R Z1462 u76 76),Z5226,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2312 45),(R Z6064 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u106 Z2982 106),(R Z7516 u28 28),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u80 Z757 80),Z4206,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1594 93),Z5389,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),(R (R Z6504 u28 28) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3088,(R (R Z7722 u28 28) u64 64),Z3088,Z3088⟩⟩,⟨⟨(R Z1039 u68 68),Z4616,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1830,Z5611,Z1830,Z1830⟩,⟨Z2646,(R Z6708 u64 64),Z2646,Z2646⟩,Z3307⟩,⟨⟨(R u93 Z1293 93),(R (R Z5115 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2176 106),Z5782,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2786,(R (R Z6958 u64 64) u70 70),Z2786,Z2786⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u39 39),Z3875,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1485 93),Z5280,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R Z6204 u104 104),Z2329,Z2329⟩,⟨Z3006,(R Z7551 u64 64),Z3006,Z3006⟩⟩,⟨⟨Z894,Z4258,Z894,Z894⟩,⟨(R u80 Z1651 80),Z5450,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2524 49),(R Z6540 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7750,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z1118 u24 24),(R (R Z5059 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5669,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2675,(R (R Z6795 u28 28) u68 68),Z2675,Z2675⟩,Z3333⟩,⟨⟨Z1348,(R (R Z5135 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2209,Z5813,Z2209,Z2209⟩,⟨(R u103 Z2827 103),(R Z7082 u71 71),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28992 ok28992)
