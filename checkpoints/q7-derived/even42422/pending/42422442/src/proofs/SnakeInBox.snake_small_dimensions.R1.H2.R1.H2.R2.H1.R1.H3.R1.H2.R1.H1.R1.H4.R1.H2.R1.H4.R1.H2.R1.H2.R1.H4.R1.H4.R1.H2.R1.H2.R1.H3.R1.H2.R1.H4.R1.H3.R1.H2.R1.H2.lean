import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s17430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1130480481410842632) (lf 57349) (lf 57349)) (lf 64325255864357) (lf 1126021967398977738) (lf 3391797)) (node (node (lf 145140366778372) (lf 1130533261996294212) (lf 145140366778372) (lf 145140366778372)) (lf 8389107757) (lf 7449927751) (lf 1597468)) (node (node (lf 1237127) (lf 7674584206371291693076) (lf 1237127) (lf 1237127)) (lf 57729796874309) (lf 17248919761) (lf 112163272900684)) (node (node (lf 15637733541) (lf 1153056760912593012) (lf 15637733541) (lf 15637733541)) (lf 14027423944) (lf 1711436586065756268) (lf 116560447045686))) (node (node (node (lf 1335443) (lf 1130512367516958732) (lf 1335443) (lf 1335443)) (lf 65424767508519) (lf 193520556818512) (lf 3342663)) (node (node (lf 24740957888523) (lf 1130531063778312272) (lf 24740957888523) (lf 24740957888523)) (lf 17114325167) (lf 1908841) (lf 639043)) (node (node (lf 14563860617) (lf 8707800041680603316260) (lf 14563860617) (lf 14563860617)) (lf 119310502109321) (lf 8389566517) (lf 11677319196)) (node (lf 15772016811) (lf 134704738771141) (lf 9445881521099734106302) (lf 117661166649416))) (node (node (node (lf 11074117765) (lf 1130511268676403222) (lf 11074117765) (lf 11074117765)) (lf 35737953558581) (lf 1892515) (lf 3473761)) (node (node (lf 11745222795) (lf 140754334580840) (lf 11745222795) (lf 11745222795)) (lf 117111747322053) (lf 15906726061) (lf 810742501865848876)) (node (node (lf 1351843) (lf 9076861034940148318264) (lf 1351843) (lf 1351843)) (lf 59928820162629) (lf 2023543) (lf 112161729380396)) (node (lf 1062952877763674252) (lf 12618104422856248573974) (lf 3178761) (lf 14227865684))) (node (node (node (lf 9597689991) (lf 1130538757541249062) (lf 9597689991) (lf 9597689991)) (lf 1564851) (lf 7852564517) (lf 3539321)) (node (node (lf 12147925125) (lf 7674737322161552801800) (lf 12147925125) (lf 12147925125)) (lf 98531217821732469624815622) (lf 13503584176538450182190) (lf 1135006070465912884)) (node (node (lf 8412526040113556504708) (lf 1153035867104346182) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 61028331806791) (lf 1144050110474928310) (lf 138550143057966)) (node (lf 4362461229) (lf 14564384969) (lf 3440925) (lf 138546787123228)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130504670667014152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 93091568025198314593337364) (lf 138553297895628) (lf 3350935)) (node (node (lf 1122437) (lf 140754334285892) (lf 1122437) (lf 1122437)) (lf 16980091053) (lf 6912794663) (lf 13087653934)) (node (node (lf 14429642887) (lf 9076861015148939018260) (lf 14429642887) (lf 14429642887)) (lf 12101532530700077023300) (lf 140753462198480) (lf 117660831105102)) (node (lf 15637880997) (lf 14430150867) (lf 141304224719069) (lf 139650191573046))) (node (node (node (lf 1409359877) (lf 1130537656284774412) (lf 1409359877) (lf 1409359877)) (lf 101717107859607) (lf 843877) (lf 3178833)) (node (node (lf 9887797112474035109892) (lf 1130538760359821392) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 581699) (lf 1908965) (lf 14228676692)) (node (node (lf 1515657) (lf 1153035864822644772) (lf 1515657) (lf 1515657)) (lf 7969930299079227113608) (lf 139104664576181) (lf 13422362652)) (node (lf 3020251149) (lf 9003002018649834406084) (lf 17249067261) (lf 13690847308))) (node (node (node (lf 7231862348606289805445) (lf 1130534358420930582) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12416639157) (lf 1990819) (lf 3309923)) (node (node (lf 1543675923) (lf 1108015258960576620) (lf 1543675923) (lf 1543675923)) (lf 117111747289221) (lf 15906676941) (lf 900827139535339566)) (node (node (lf 1351717) (lf 972891881875308612) (lf 1351717) (lf 1351717)) (lf 12249124497688531386380) (lf 69826975031351) (lf 11543511084)) (node (lf 3154436111) (lf 119311441649815) (lf 3293449) (lf 138552827412566))) (node (node (node (lf 11208351879) (lf 1130517868027969592) (lf 11208351879) (lf 11208351879)) (lf 2056371) (lf 15638241477) (lf 3391869)) (node (node (lf 954862087049461892) (lf 9076861008551869251592) (lf 954862087049461892) (lf 954862087049461892)) (lf 1035945575462789314) (lf 17114718439) (lf 954863182198366262)) (node (node (lf 10847144912192639614982) (lf 1108004269548552272) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 61029271330887) (lf 7986815033) (lf 109963242962996)) (node (lf 3691405331) (lf 680011) (lf 3195173) (lf 810742495222071340)))) (node (node (node (node (lf 1335429) (lf 138003205914632) (lf 1335429) (lf 1335429)) (lf 6936804533563976614036) (lf 8523620447) (lf 3522881)) (node (node (lf 1006739467) (lf 1130533262130511942) (lf 1006739467) (lf 1006739467)) (lf 4362592303) (lf 15638257831) (lf 12215148598)) (node (node (lf 14429642887) (lf 140751985098774) (lf 14429642887) (lf 14429642887)) (lf 119311039013063) (lf 16443662547) (lf 116559172075604)) (node (lf 127554490237064) (lf 14430134419) (lf 9445872513900345000124) (lf 14227767360))) (node (node (node (lf 2483134469) (lf 140754333843470) (lf 2483134469) (lf 2483134469)) (lf 135801968320663) (lf 1892581) (lf 3539285)) (node (node (lf 94567463469188) (lf 138005085618292) (lf 94567463469188) (lf 94567463469188)) (lf 1630403) (lf 16040943819) (lf 1335392)) (node (node (lf 237595) (lf 7674728331454972461094) (lf 237595) (lf 237595)) (lf 8560262142083443753096) (lf 139104664330421) (lf 14362001436)) (node (lf 7315234829) (lf 9003002017000365523092) (lf 3260675) (lf 138552156323916))) (node (node (node (lf 2617319431) (lf 1130504672680280102) (lf 2617319431) (lf 2617319431)) (lf 1007677) (lf 7315726437) (lf 3342697)) (node (node (lf 945853788350218387) (lf 1130538762373087342) (lf 945853788350218387) (lf 945853788350218387)) (lf 8412634141899923931268) (lf 15906480301) (lf 819754099167117364)) (node (node (lf 10773348927598900822020) (lf 9002947964452679057476) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 114912724033677) (lf 140204310323415) (lf 100067235512366)) (node (lf 96218744414351) (lf 135804116066455) (lf 3178773) (lf 139654889193596))) (node (node (node (lf 13356032135) (lf 1130534360702631992) (lf 13356032135) (lf 13356032135)) (lf 4362575925) (lf 15906676901) (lf 3539325)) (node (node (lf 1252030384766599174) (lf 972891878117212172) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 1035945575395639430) (lf 140203773452463) (lf 5235040320)) (node (node (lf 12282290311) (lf 140753864687732) (lf 12282290311) (lf 12282290311)) (lf 100949364644900102929432590) (lf 206715971502136) (lf 117659824472116)) (node (lf 12282388627) (lf 1810635) (lf 3162407) (lf 900814488306450476)))) (node (node (node (node (lf 1597575) (lf 1130537656016338952) (lf 1597575) (lf 1597575)) (lf 9002857884217955877012) (lf 17114587351) (lf 3342661)) (node (node (lf 11476787339) (lf 140750776918086) (lf 11476787339) (lf 11476787339)) (lf 12819292335) (lf 16577781959) (lf 1597504)) (node (node (lf 12416376981) (lf 7674728330355460833316) (lf 12416376981) (lf 12416376981)) (lf 119311039013061) (lf 9224480056519836713138) (lf 1135024762163740739)) (node (lf 11745468587) (lf 1531287650685304900) (lf 14093884496544902398014) (lf 17046683712))) (node (node (node (lf 4630814725) (lf 1130531059751780372) (lf 4630814725) (lf 4630814725)) (lf 9076626847213796245654) (lf 1876131) (lf 3318163)) (node (node (lf 1171471) (lf 1130533264412213352) (lf 1171471) (lf 1171471)) (lf 46734412161093) (lf 68726792429645) (lf 16913031292)) (node (node (lf 1826959) (lf 1153029269094957112) (lf 1826959) (lf 1826959)) (lf 13758980235) (lf 1135041812513849524) (lf 95669054717996)) (node (lf 130303739076749) (lf 65426780905495) (lf 3449251) (lf 786510))) (node (node (node (lf 4764852231) (lf 138003206160422) (lf 4764852231) (lf 4764852231)) (lf 1564861) (lf 7852630117) (lf 3482023)) (node (node (lf 10182981059645083369476) (lf 140754334695542) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 47834058006599) (lf 139104127393965) (lf 954862087988478004)) (node (node (lf 15369412773) (lf 1153049061109858372) (lf 15369412773) (lf 15369412773)) (lf 8707800064226900869260) (lf 1144050111280365782) (lf 11677581358)) (node (lf 1071961176664260774) (lf 9076798002144061472918) (lf 3277079) (lf 95662746484764))) (node (node (node (lf 1188989884648439812) (lf 1130512371275055172) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 4094074925) (lf 1892455) (lf 3506559)) (node (node (lf 1252047979033059334) (lf 7674584203072756809742) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 40136939708425) (lf 16040960209) (lf 963880282359513160)) (node (node (lf 127005875364007) (lf 1153056760107286632) (lf 127005875364007) (lf 127005875364007)) (lf 53331750412361) (lf 2089211) (lf 12214337590)) (node (lf 1482805) (lf 2056415) (lf 3326247) (lf 1135006070465888308))))) (node (node (node (node (node (lf 155653) (lf 1130481580922486792) (lf 155653) (lf 155653)) (lf 64325255864341) (lf 14832804045) (lf 3424565)) (node (node (lf 1122439) (lf 1130534361507938372) (lf 1122439) (lf 1122439)) (lf 8389107741) (lf 7449927719) (lf 11544059948)) (node (node (lf 1499287) (lf 9002839851673342902292) (lf 1499287) (lf 1499287)) (lf 44535120437257) (lf 17248886993) (lf 954875284275494988)) (node (lf 15637880999) (lf 1728595) (lf 1711436586065756220) (lf 117659958689846))) (node (node (node (lf 7158066364012550996100) (lf 1130517865075179532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 65424767508503) (lf 23623114846) (lf 3457353)) (node (node (lf 42333143932939) (lf 1130533262801600592) (lf 42333143932939) (lf 42333143932939)) (lf 2089151) (lf 1621353597059760200) (lf 1597518)) (node (node (lf 1515669) (lf 8781587017975575740452) (lf 1515669) (lf 1515669)) (lf 128107668971721) (lf 7852433461) (lf 12080021532)) (node (lf 15771984011) (lf 119311307415701) (lf 9445881521099733975230) (lf 13422559304))) (node (node (node (lf 13221601413) (lf 1130512368188047382) (lf 13221601413) (lf 13221601413)) (lf 3825655861) (lf 1990891) (lf 3490145)) (node (node (lf 11745222791) (lf 1130534364192292972) (lf 11745222791) (lf 11745222791)) (lf 112713432342661) (lf 139104127639757) (lf 918841537910636588)) (node (node (lf 1368227) (lf 1153055657374416952) (lf 1368227) (lf 1368227)) (lf 44535388872717) (lf 8523800663) (lf 11543363628)) (node (lf 8707709974640019669132) (lf 119311441748167) (lf 3211529) (lf 138552693194836))) (node (node (node (lf 10134560903) (lf 140754334040102) (lf 10134560903) (lf 10134560903)) (lf 1564843) (lf 6778560549) (lf 3187075)) (node (node (lf 14295408773) (lf 8560226073697495678984) (lf 14295408773) (lf 14295408773)) (lf 127008023060679) (lf 13503516619794991923246) (lf 1144013272338382900)) (node (node (lf 10846928735012479320070) (lf 140751985492038) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 44535523106831) (lf 9372058511608756486326) (lf 139649654702126)) (node (lf 20401471532) (lf 14564368585) (lf 3490077) (lf 139646432968732)))) (node (node (node (node (lf 1106053) (lf 1130511267736879112) (lf 1106053) (lf 1106053)) (lf 101716973625493) (lf 1826911) (lf 3375425)) (node (node (lf 13490004101) (lf 1130517868967493702) (lf 13490004101) (lf 13490004101)) (lf 138551150149804) (lf 16040927463) (lf 12080021539)) (node (node (lf 14429905047) (lf 7674584207470803320854) (lf 14429905047) (lf 14429905047)) (lf 114912455614661) (lf 140753462165712) (lf 138546787237955)) (node (lf 15637717129) (lf 16309199059) (lf 139104664527037) (lf 13422362688))) (node (node (node (lf 2483101701) (lf 1130485979371716622) (lf 2483101701) (lf 2483101701)) (lf 135801968418983) (lf 876645) (lf 3244369)) (node (node (lf 9887797121270128132100) (lf 138004280311912) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 614467) (lf 1908937) (lf 14362632278)) (node (node (lf 1777801) (lf 140751985213476) (lf 1777801) (lf 1777801)) (lf 8560226109437932765320) (lf 134706483601589) (lf 13690830876)) (node (lf 59926403964941) (lf 8117540287063797563540) (lf 17249059068) (lf 116561923440716))) (node (node (node (lf 1105927) (lf 1130538756467507222) (lf 1105927) (lf 1105927)) (lf 12416639157) (lf 1597603) (lf 3178857)) (node (node (lf 10134659219) (lf 1130538762238869612) (lf 10134659219) (lf 10134659219)) (lf 125908377182341) (lf 15906676909) (lf 95662746656814)) (node (node (lf 10773132750418740527108) (lf 8560226106682844512324) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 114912724082885) (lf 140204310421719) (lf 138550008840236)) (node (lf 7449468967) (lf 135804250415255) (lf 3326217) (lf 139652339056726))) (node (node (node (lf 13355835527) (lf 138003206307896) (lf 13355835527) (lf 13355835527)) (lf 2056363) (lf 15638241445) (lf 3416479)) (node (node (lf 1237015) (lf 7674512144379207122956) (lf 1237015) (lf 1237015)) (lf 963880284776317062) (lf 16040911023) (lf 963877534855512118)) (node (node (lf 12282355879) (lf 140751985573968) (lf 12282355879) (lf 12282355879)) (lf 61028197523471) (lf 7852597305) (lf 112162266251316)) (node (lf 12282405043) (lf 12765696389844098957338) (lf 3260709) (lf 7379508371979579588652)))) (node (node (node (node (lf 1138823) (lf 1130531058946473992) (lf 1138823) (lf 1138823)) (lf 9002857885867424759972) (lf 6376054863) (lf 3547567)) (node (node (lf 9597722763) (lf 1130534361642156102) (lf 9597722763) (lf 9597722763)) (lf 8523358271) (lf 16577847527) (lf 524323)) (node (node (lf 14429905047) (lf 9076861016248450646038) (lf 14429905047) (lf 14429905047)) (lf 128107132035271) (lf 16443662515) (lf 116561319559252)) (node (lf 1044936279761125512) (lf 16309182611) (lf 9445872513899808129212) (lf 14362001472))) (node (node (node (lf 4630618117) (lf 1130494775867523092) (lf 4630618117) (lf 4630618117)) (lf 7010591510958326464662) (lf 1925349) (lf 3359063)) (node (node (lf 112159649513604) (lf 138005219836022) (lf 112159649513604) (lf 112159649513604)) (lf 1663171) (lf 9224444023324234301610) (lf 786499)) (node (node (lf 1279055281468424212) (lf 1153035864956862502) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 1663051) (lf 134705544077493) (lf 786460)) (node (lf 59926403915789) (lf 9003002018649834291348) (lf 3293443) (lf 139651667968076))) (node (node (node (lf 4764803079) (lf 1130511269750145062) (lf 4764803079) (lf 4764803079)) (lf 516147) (lf 7852597349) (lf 3162479)) (node (node (lf 1220629) (lf 140754334629998) (lf 1220629) (lf 1220629)) (lf 8412670170696942895236) (lf 139104127590605) (lf 819754092724666420)) (node (node (lf 12148121765) (lf 1153035866970128452) (lf 12148121765) (lf 12148121765)) (lf 130305886822541) (lf 140204310323383) (lf 11677466670)) (node (lf 131403384938639) (lf 8191327264458147414166) (lf 3195157) (lf 94562295316508))) (node (node (node (lf 7305658333200028598407) (lf 1130537659237564472) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4362575917) (lf 16443547845) (lf 3359103)) (node (node (lf 1252047976952643590) (lf 8707800028486463782924) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1646665) (lf 1144045712696983726) (lf 138549404860480)) (node (node (lf 15503646887) (lf 140753998905462) (lf 15503646887) (lf 15503646887)) (lf 100949364644899552838074382) (lf 1024123) (lf 12080382004)) (node (lf 16308953267) (lf 2056413) (lf 3211559) (lf 1135001672419377196)))) (node (node (node (node (lf 1204363) (lf 1130538755527983112) (lf 1204363) (lf 1204363)) (lf 9002857885867424645268) (lf 1827031) (lf 3162439)) (node (node (lf 13624270987) (lf 140754334302278) (lf 13624270987) (lf 13624270987)) (lf 1564855) (lf 16577781927) (lf 13423370312)) (node (node (lf 1237129) (lf 7674737337554715590692) (lf 1237129) (lf 1237129)) (lf 128107132035269) (lf 2007157) (lf 1144031966183538774)) (node (lf 11611234443) (lf 1531287650685304852) (lf 14093884496544365527102) (lf 112163608428616))) (node (node (node (lf 11074084997) (lf 1130534358286712852) (lf 11074084997) (lf 11074084997)) (lf 9076653869361651826838) (lf 1925351) (lf 3375457)) (node (node (lf 9961593105863866925062) (lf 1130534363923857512) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 97926681079912863791333380) (lf 68726792233005) (lf 17046683715)) (node (node (lf 122058542596238) (lf 1153035866164822072) (lf 122058542596238) (lf 122058542596238)) (lf 15772246155) (lf 1103514964915290292) (lf 98967589650476)) (node (lf 846771849111306380) (lf 12618104422856248672326) (lf 3514795) (lf 16912449614))) (node (node (node (lf 2617434119) (lf 1130531060959739942) (lf 2617434119) (lf 2617434119)) (lf 1548467) (lf 7315693637) (lf 3252619)) (node (node (lf 12147925139) (lf 7674512142180183867400) (lf 12147925139) (lf 12147925139)) (lf 56630687948871) (lf 9298226494919463764140) (lf 963869287243235380)) (node (node (lf 99517413499013) (lf 9076861041537218084932) (lf 99517413499013) (lf 99517413499013)) (lf 8707854109071898132620) (lf 1144050111280365750) (lf 116559910174766)) (node (lf 1071952929991475342) (lf 9076798001593970114710) (lf 3293463) (lf 109955995140124))) (node (node (node (lf 1188989884648439812) (lf 1130517868833275972) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 4094074909) (lf 7449944167) (lf 3539327)) (node (node (lf 1237139) (lf 1153035863346249742) (lf 1237139) (lf 1237139)) (lf 57729796874311) (lf 17248936169) (lf 963880284506996808)) (node (node (lf 8486322024707295297670) (lf 9076870070726705397868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 53331750395977) (lf 2056435) (lf 109963377180726)) (node (lf 31339638579221) (lf 1728715) (lf 3178801) (lf 7896107283534492270646))))) (node (node (node (node (node (lf 90119) (lf 1130485978969063432) (lf 90119) (lf 90119)) (lf 64324987297813) (lf 16980353237) (lf 3359035)) (node (node (lf 13490004103) (lf 1130537660042870852) (lf 13490004103) (lf 13490004103)) (lf 12685058221) (lf 7986798663) (lf 13087637548)) (node (node (lf 1761431) (lf 8560226080294565445652) (lf 1761431) (lf 1761431)) (lf 57729259970569) (lf 140753462198504) (lf 112163273048140)) (node (lf 15637733513) (lf 5839167571) (lf 1711436586065690684) (lf 12214599734))) (node (node (node (lf 1089541) (lf 138003205947404) (lf 1089541) (lf 1089541)) (lf 65424633159703) (lf 193520556818512) (lf 3457357)) (node (node (lf 42333143932933) (lf 1130534362313244752) (lf 42333143932933) (lf 42333143932933)) (lf 1441187619047702584) (lf 15638257865) (lf 14227767331)) (node (node (lf 1777813) (lf 9002947946860493013028) (lf 1777813) (lf 1777813)) (lf 119311039013001) (lf 68727329169461) (lf 12214255644)) (node (lf 8633859947400709554314) (lf 134704738771093) (lf 9445881521099197104318) (lf 138551887888456))) (node (node (node (lf 13221666949) (lf 138003206029334) (lf 13221666949) (lf 13221666949)) (lf 4362543159) (lf 1925315) (lf 3514795)) (node (node (lf 95667109314694) (lf 1130537662727225452) (lf 95667109314694) (lf 95667109314694)) (lf 117111478853765) (lf 130307900154029) (lf 94563235029036)) (node (node (lf 1400995) (lf 1153056756886061112) (lf 1400995) (lf 1400995)) (lf 59928820162573) (lf 8523800631) (lf 116559775957036)) (node (lf 1062952877763625100) (lf 122610110881991) (lf 3227913) (lf 139652204838996))) (node (node (node (lf 13355786375) (lf 1130511270958104632) (lf 13355786375) (lf 13355786375)) (lf 2056383) (lf 15906709733) (lf 3219847)) (node (node (lf 14295670933) (lf 1153035862943596552) (lf 14295670933) (lf 14295670933)) (lf 118210990497927) (lf 17114718443) (lf 900827140072210486)) (node (node (lf 10847144912193109418018) (lf 9076861042636729712710) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 61028331806735) (lf 7986913385) (lf 100067638165556)) (node (lf 1466419) (lf 119311374647496) (lf 3522845) (lf 139646433083420)))) (node (node (node (node (lf 1138821) (lf 1130512367248523272) (lf 1138821) (lf 1138821)) (lf 134702591025317) (lf 6510338135) (lf 3408193)) (node (node (lf 1646729) (lf 138003206422598) (lf 1646729) (lf 1646729)) (lf 1564735) (lf 16577798375) (lf 12080930868)) (node (node (lf 14429642899) (lf 972878684648570902) (lf 14429642899) (lf 14429642899)) (lf 119310502125765) (lf 140753327947984) (lf 139651063988302)) (node (lf 101166211170440) (lf 14295916691) (lf 9445872513900345131228) (lf 13690830912))) (node (node (node (lf 4630585349) (lf 1130517865209397262) (lf 4630585349) (lf 4630585349)) (lf 135801968418967) (lf 827459) (lf 3391829)) (node (node (lf 112711552835723) (lf 138004548747372) (lf 112711552835723) (lf 112711552835723)) (lf 680003) (lf 7449976939) (lf 14362894422)) (node (node (lf 1777849) (lf 9076861023945032040484) (lf 1777849) (lf 1777849)) (lf 8560262138234951729288) (lf 139104664461525) (lf 639004)) (node (lf 3020201997) (lf 9003002018649834406036) (lf 3162371) (lf 117661435084876))) (node (node (node (lf 1006706695) (lf 140754333909014) (lf 1006706695) (lf 1006706695)) (lf 1515703) (lf 8929278100447367282850) (lf 3211625)) (node (node (lf 12013707411) (lf 140754334613612) (lf 12013707411) (lf 12013707411)) (lf 8412670172896167502018) (lf 16980484301) (lf 1135002774548742190)) (node (node (lf 10773348927599370608674) (lf 8707800059272789360708) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 121510062301381) (lf 140204310421687) (lf 139649520484396)) (node (lf 7449468943) (lf 135804116164807) (lf 3195149) (lf 16912449632))) (node (node (node (lf 11208417415) (lf 1130531062167699512) (lf 11208417415) (lf 11208417415)) (lf 1126004373065187498) (lf 16443613413) (lf 3441021)) (node (node (lf 47832446984211) (lf 7674584201973245181964) (lf 47832446984211) (lf 47832446984211)) (lf 1035937878814244998) (lf 17114718383) (lf 1135007169977540662)) (node (node (lf 11745419399) (lf 9076861048134287851600) (lf 11745419399) (lf 11745419399)) (lf 100948774286038799349235726) (lf 206716105818168) (lf 12080234548)) (node (lf 12148170899) (lf 1827037) (lf 3309861) (lf 9297969755648862617644)))) (node (node (node (node (lf 1204359) (lf 1130533257969762312) (lf 1204359) (lf 1204359)) (lf 9002857885867424759956) (lf 8523604055) (lf 3195205)) (node (node (lf 11476770955) (lf 1130537660177088582) (lf 11476770955) (lf 11476770955)) (lf 8523341879) (lf 16040911047) (lf 1335360)) (node (node (lf 118209782145159) (lf 7674593222366639472676) (lf 118209782145159) (lf 118209782145159)) (lf 128107668906183) (lf 16577880275) (lf 1135023665269669972)) (node (lf 127555698213000) (lf 1744981) (lf 9335178535360133824700) (lf 786496))) (node (node (node (lf 2483200005) (lf 1130511268542185492) (lf 2483200005) (lf 2483200005)) (lf 9076653869361651925158) (lf 1990885) (lf 3391835)) (node (node (lf 112161729912970) (lf 17181638779) (lf 112161729912970) (lf 112161729912970)) (lf 1728707) (lf 1941613) (lf 1597536)) (node (node (lf 1279055281468424204) (lf 140751985229862) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 5302231115) (lf 1135041812513980628) (lf 16912449564)) (node (lf 95119232770189) (lf 1761367) (lf 3350935) (lf 14227767374))) (node (node (node (lf 1543626759) (lf 1130512369261789222) (lf 1543626759) (lf 1543626759)) (lf 1007679) (lf 7047258181) (lf 3285391)) (node (node (lf 29139004465171) (lf 1130538762775740532) (lf 29139004465171) (lf 29139004465171)) (lf 8412670172895966150788) (lf 139104127590573) (lf 98966985769012)) (node (node (lf 15369347237) (lf 1062968272469459012) (lf 15369347237) (lf 15369347237)) (lf 8707854109071898132676) (lf 140204310192311) (lf 109962840309806)) (node (lf 131404458745999) (lf 9076798002144061571222) (lf 3277077) (lf 1135001672419213340))) (node (node (node (lf 1122313) (lf 1130538758749208632) (lf 1122313) (lf 1122313)) (lf 4362575901) (lf 16443547813) (lf 3383707)) (node (node (lf 1252047979033059346) (lf 1062968268711362572) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 44535120453701) (lf 16040960233) (lf 138546787147840)) (node (node (lf 15503515783) (lf 9076861061328427384936) (lf 15503515783) (lf 15503515783)) (lf 1712209) (lf 1040507) (lf 138550545711156)) (node (lf 16308920467) (lf 1827027) (lf 3260711) (lf 7379517380278345973806)))) (node (node (node (node (lf 1335435) (lf 140754333794312) (lf 1335435) (lf 1335435)) (lf 1499191) (lf 2089183) (lf 3227975)) (node (node (lf 909820592747806859) (lf 118761215451216) (lf 909820592747806859) (lf 909820592747806859)) (lf 17114325175) (lf 15503777959) (lf 13691543628)) (node (node (lf 1515671) (lf 972891879727824932) (lf 1515671) (lf 1515671)) (lf 114912455598217) (lf 8389566579) (lf 138549404860512)) (node (lf 15772000427) (lf 119311307530437) (lf 141304358953199) (lf 13422411848))) (node (node (node (lf 13221568645) (lf 140754333892628) (lf 13221568645) (lf 13221568645)) (lf 9076653868811560468630) (lf 1990887) (lf 3408225)) (node (node (lf 1216014783430647818) (lf 1130537662458789992) (lf 1216014783430647818) (lf 1216014783430647818)) (lf 97926681115941660810297348) (lf 16980484331) (lf 17047249022)) (node (node (lf 303139) (lf 140751985377336) (lf 303139) (lf 303139)) (lf 1053954476615417994) (lf 9298262528114529304756) (lf 100067101294636)) (node (lf 1062952877763674276) (lf 12617996332616565440534) (lf 3547567) (lf 17046683726))) (node (node (node (lf 4764917767) (lf 1130533259983028262) (lf 4764917767) (lf 4764917767)) (lf 1548459) (lf 7315693605) (lf 3424633)) (node (node (lf 14295408787) (lf 7674584199774221926408) (lf 14295408787) (lf 14295408787)) (lf 47834057990151) (lf 1957999) (lf 98966986031156)) (node (node (lf 125906229502117) (lf 972891882009526342) (lf 125906229502117) (lf 125906229502117)) (lf 8707854107422429315212) (lf 1144050111280234678) (lf 117659421818926)) (node (lf 1071961176664260750) (lf 119311441764553) (lf 3375389) (lf 5235015708))) (node (node (node (lf 1188989884648439812) (lf 138003206406212) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 8389107765) (lf 7047274567) (lf 1335324)) (node (node (lf 12282159251) (lf 9076861011850404134926) (lf 12282159251) (lf 12282159251)) (lf 44535120453641) (lf 17248936145) (lf 1144024267454660680)) (node (node (lf 12416508069) (lf 9076897092324469669996) (lf 12416508069) (lf 12416508069)) (lf 1513254010252525640) (lf 2056427) (lf 112162400469046)) (node (lf 64324987412501) (lf 2056403) (lf 3244337) (lf 918844280247222336))))) (node (node (node (node (node (lf 155655) (lf 1130494775062216712) (lf 155655) (lf 155655)) (lf 93091568025198314593337380) (lf 16980353229) (lf 3391803)) (node (node (lf 13490004103) (lf 1130538759554515012) (lf 13490004103) (lf 13490004103)) (lf 16980091061) (lf 7986798631) (lf 11678277678)) (node (node (lf 12282159239) (lf 1098997066267262996) (lf 12282159239) (lf 12282159239)) (lf 57729796874249) (lf 130857723298000) (lf 116561319460942)) (node (lf 12416491657) (lf 5839151123) (lf 141304224719085) (lf 138550679928886))) (node (node (node (lf 872488965) (lf 1130531059214909452) (lf 872488965) (lf 872488965)) (lf 135802102669491) (lf 23623114832) (lf 3359055)) (node (node (lf 42334217805837) (lf 1130537660848177232) (lf 42334217805837) (lf 42334217805837)) (lf 565315) (lf 1908967) (lf 14228414548)) (node (node (lf 14564139157) (lf 9076734923155465437220) (lf 14564139157) (lf 14564139157)) (lf 8560262142083443769540) (lf 139104664576213) (lf 524316)) (node (lf 1417261) (lf 134704470204565) (lf 9408965512754617893054) (lf 139651399532616))) (node (node (node (lf 13221798021) (lf 1130531059885998102) (lf 13221798021) (lf 13221798021)) (lf 4362543157) (lf 1990851) (lf 3539297)) (node (node (lf 1204243) (lf 1108015258624950299) (lf 1204243) (lf 1204243)) (lf 125908377247941) (lf 16980484325) (lf 1135001675037114412)) (node (node (lf 1466531) (lf 7674737355146901635140) (lf 1466531) (lf 1466531)) (lf 59928551661581) (lf 7986667575) (lf 117659287601196)) (node (lf 1433647) (lf 135804250415303) (lf 3260681) (lf 14362083414))) (node (node (node (lf 10134610055) (lf 1130512370469748792) (lf 10134610055) (lf 10134610055)) (lf 1466539) (lf 16443580645) (lf 3375485)) (node (node (lf 117110136283269) (lf 140751984984072) (lf 117110136283269) (lf 117110136283269)) (lf 127008023044231) (lf 16040943791) (lf 954863187500105782)) (node (node (lf 10847144907794593103878) (lf 1062968273274765392) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 61028197556295) (lf 7986913337) (lf 12080119860)) (node (lf 3691421747) (lf 778323) (lf 3178789) (lf 6715425585324827770924)))) (node (node (node (node (lf 1204357) (lf 1130517864806744072) (lf 1204357) (lf 1204357)) (lf 134702322458773) (lf 6510338127) (lf 3506497)) (node (node (lf 1138699) (lf 1130531063107223622) (lf 1138699) (lf 1138699)) (lf 4362592311) (lf 15638257863) (lf 13087703092)) (node (node (lf 12282159239) (lf 1153035863883120662) (lf 12282159239) (lf 12282159239)) (lf 128106595147973) (lf 16577896691) (lf 963886879429279828)) (node (lf 127555698213028) (lf 16309215443) (lf 9445872513900345131196) (lf 639040))) (node (node (node (lf 1409392645) (lf 1130531059349127182) (lf 1409392645) (lf 1409392645)) (lf 135802505322663) (lf 106994141370981130044981282) (lf 3424597)) (node (node (lf 112711552835717) (lf 138004682965102) (lf 112711552835717) (lf 112711552835717)) (lf 1614019) (lf 15906726091) (lf 786467)) (node (node (lf 972878684649324680) (lf 972878685722312742) (lf 972878684649324680) (lf 972878684649324680)) (lf 8560262142083443769480) (lf 139104664461493) (lf 14227767324)) (node (lf 7315234853) (lf 9002984002601856041108) (lf 3195139) (lf 13690994764))) (node (node (node (lf 1543577607) (lf 140754334023716) (lf 1543577607) (lf 1543577607)) (lf 1515701) (lf 1876069) (lf 3309929)) (node (node (lf 12013723795) (lf 1130537662861443182) (lf 12013723795) (lf 12013723795)) (lf 7822338331541218279556) (lf 16980484269) (lf 1144009973803499566)) (node (node (lf 10773348923200854310916) (lf 8781587035567761784900) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 130306155323589) (lf 135805995245751) (lf 98967723868206)) (node (lf 61026049777679) (lf 135804653068487) (lf 3162383) (lf 17046683744))) (node (node (node (lf 13355901063) (lf 1130533261190987832) (lf 13355901063) (lf 13355901063)) (lf 1548349) (lf 15906676933) (lf 3506557)) (node (node (lf 47832446984199) (lf 972885281047347212) (lf 47832446984199) (lf 47832446984199)) (lf 8486466154191170060422) (lf 140203773485231) (lf 1144021519950659638)) (node (node (lf 15503581351) (lf 1108015265201700972) (lf 15503581351) (lf 15503581351)) (lf 100949364644900102929465358) (lf 206716105719864) (lf 116560312827956)) (node (lf 16308936883) (lf 1810643) (lf 3326245) (lf 9297978762848117375020)))) (node (node (node (node (lf 1335431) (lf 1130534357481406472) (lf 1335431) (lf 1335431)) (lf 9002839869819446395028) (lf 8523604047) (lf 3293509)) (node (node (lf 13624254603) (lf 1130538759688732742) (lf 13624254603) (lf 13624254603)) (lf 8523341871) (lf 16040911015) (lf 548928)) (node (node (lf 1237141) (lf 7674674287159932289060) (lf 1237141) (lf 1237141)) (lf 119310502125705) (lf 16577880243) (lf 1144030864524427348)) (node (lf 127555698196616) (lf 64327135043605) (lf 2089087) (lf 16912449600))) (node (node (node (lf 4630683653) (lf 1130512368053829652) (lf 4630683653) (lf 4630683653)) (lf 9076653869361651925142) (lf 1876163) (lf 3473755)) (node (node (lf 112161729912964) (lf 17181925592) (lf 112161729912964) (lf 112161729912964)) (lf 1613893) (lf 68726792478797) (lf 16912769148)) (node (node (lf 1237135) (lf 9076861025044543668262) (lf 1237135) (lf 1237135)) (lf 15772262603) (lf 1135041812513980596) (lf 17046683676)) (node (lf 103915460010125) (lf 65426781003847) (lf 3416479) (lf 14362001486))) (node (node (node (lf 2617368583) (lf 1130517866820010022) (lf 2617368583) (lf 2617368583)) (lf 94905178124558540946620442) (lf 7047258149) (lf 3342703)) (node (node (lf 46732801187861) (lf 140754334679156) (lf 46732801187861) (lf 46732801187861)) (lf 1630279) (lf 130307497500845) (lf 918841538447507508)) (node (node (lf 12148056197) (lf 140751985475652) (lf 12148056197) (lf 12148056197)) (lf 8117504253868195217548) (lf 135805189939383) (lf 112161863598126)) (node (lf 855780147877691534) (lf 9076770979996205891734) (lf 3162391) (lf 918829986595848220))) (node (node (node (lf 145136138895364) (lf 140754334187576) (lf 145136138895364) (lf 145136138895364)) (lf 8389140541) (lf 15369543845) (lf 3408255)) (node (node (lf 10256777044238822162438) (lf 9076861010750892507148) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 57729259987013) (lf 17248936173) (lf 918844288233209928)) (node (node (lf 100617059360903) (lf 1153055660595642472) (lf 100617059360903) (lf 100617059360903)) (lf 53331750412365) (lf 2072827) (lf 139650057355316)) (node (lf 8929043885775664726162) (lf 1827019) (lf 3309863) (lf 9371765740242601426990)))) (node (node (node (node (lf 1597579) (lf 1130494775330652172) (lf 1597579) (lf 1597579)) (lf 31339772698647) (lf 193520556818512) (lf 3293511)) (node (node (lf 1155085) (lf 138003206504528) (lf 1155085) (lf 1155085)) (lf 1564847) (lf 9076870068535266164902) (lf 13691805772)) (node (node (lf 1777815) (lf 8560226089090658467876) (lf 1777815) (lf 1777815)) (lf 128107668906181) (lf 8389566549) (lf 11543085084)) (node (lf 11745452171) (lf 121510599237829) (lf 9445881521099734106334) (lf 116561655005256))) (node (node (node (lf 10000375941) (lf 1130504671606538262) (lf 10000375941) (lf 10000375941)) (lf 1515577) (lf 1892547) (lf 3440993)) (node (node (lf 1216014783430647814) (lf 1130538761970434152) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 97926681115943859833552900) (lf 15906726093) (lf 10939269148)) (node (node (lf 319523) (lf 1153049060304551992) (lf 319523) (lf 319523)) (lf 1679437) (lf 1135041811574325428) (lf 11543248940)) (node (lf 1062944631225090188) (lf 12618104422856248672278) (lf 3383707) (lf 117661971955796))) (node (node (node (lf 4765048839) (lf 1130537658029604902) (lf 4765048839) (lf 4765048839)) (lf 2056381) (lf 7852564549) (lf 3449251)) (node (node (lf 117110136283283) (lf 7674728314962298044424) (lf 117110136283283) (lf 117110136283283)) (lf 98531217785703672605851654) (lf 69826438094895) (lf 1135006073083625524)) (node (node (lf 125906229436549) (lf 8560226107782356140102) (lf 125906229436549) (lf 125906229436549)) (lf 8707854109071898083468) (lf 1112522164304265398) (lf 11677728814)) (node (lf 1071961176664227982) (lf 14564384981) (lf 3391773) (lf 116553870213148))) (node (node (node (lf 145140366778374) (lf 1130531062973005892) (lf 145140366778374) (lf 145140366778374)) (lf 4094009373) (lf 7047274535) (lf 548892)) (node (node (lf 14429642899) (lf 7674521155976508391444) (lf 14429642899) (lf 14429642899)) (lf 57729259986953) (lf 17248919785) (lf 1144024269602144328)) (node (node (lf 11208532105) (lf 1153056760375722092) (lf 11208532105) (lf 11208532105)) (lf 14027432137) (lf 2072701) (lf 12214452278)) (node (lf 31339638464533) (lf 2056395) (lf 3309873) (lf 1144031961552699470))))))
set_option maxRecDepth 524288 in
private def p17430 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x172431c85f70a76120c536431f923e0c7c047453b827e29aa256c50f0ab10c7e5248a63063d0ece240836b05bd0c7e18f811f12390c7e48d83b3123a012c48b88dd121612b448a8491055229c418f83e107c601e448c85c30b96199430486150c42293c4938125120214ec492845f072e0af229dc4670a1e14ec29a855f03d60a1c10843b38766246a256c48914cd0ece48e8125076510b610f80ec8767012c48582a911ba29c403e85cb0c12188452789270b82198c2eb85c30cca174c30a8917002e006448080c9076603641ca8a7501e50ece2468a71055207e4101892508ce143c2568537089a12f421643af875e0fbc1d9408f811e298c46e4a7d8362248253dc2af05a517ee2fd85f094f3198c2eb49e7855e010c4f34081827e0202524c12d12390c5624782b1062a292253bc2a9044a293c0768a5f94be187a539c6150cca29ca4f3c35305a10f361e684008c370ac4246831513cd116630d807e845f08ac117826c885b248422d891908b224942168429123a014c538831f074201ec2e586090c420b8453ac3b507c929ce2e18078943f04fc0288081890e287a03fc07f00020202494c2a7005a0af2047c91f1246023a270c2af09c112b628784ac924713fc494408f923e023c491891c94df06841364a69827e121c11281689247123c158831505d9023e490891b123a014c48f8a7100f6047c485808f0b82198c2eb821d024a195e4808597819203c2270c04514dd12b629d839507421382076c13f091205a2047c05314e201ec2e486390bee172c30486570c42170c33285af0552047c4858a4f124e12b448a813f091205a4170816701da071c0e4800911f2023c06244e1857a2462256c491028605ec0e3892914d20aa417083b50aba165c2ce8923095a1382538c025005a00a4480891907460abc2348a6f863e0b4a533c13f043e05a453385f094db248c27d892894d707240b34a69890213ec4914a678cc6170403f4a658c3e297c0b34a6382562472530c00b003211cc1d082d294bf18e42fb4a5d8926158c22184f294b7281c3254a598396059a52bc4ab065d0f6610180d887af0f5c1fa83d8939f01c44e74a5587be294e1c483d494a3143c239844c864311cc1d08320931b0abc4c64a45844a2912527c48507720b82526c64f00fa098631c85c88477126403282ee847308e4130823a949701540488008948b04fc5224a4987920bba523c13f02ce284c03e4a4588fe016c0b44a4385620ba2520c13f0192087c0b480f70bea28fe32a85d8843701ac17642178436096c10b4a3d820a106c1ea47f9878e0ba23f6c7ed0ff20a043f447ed84ee09c413987ec8a7f0fcc1f6829d0b4514e629f84350a7128ee23b81609473024c0584a378a1e14da51ac50f08e614da519c29b053e05ea328c299046506ce3048650829f04f401881b3029d28c62bc85770b551586287853a8abb157421e8560945f126c0bd4a2d818a066c04981c2945706f40e2819b016528a62ad855904620f4a513c093016528961c58518944705140cd80229443014c5074a1f844205a250ec0170899286e24482df85520b7a50cc2a900be0b8250bc1eb04d928560a184970899284e30885c0942328443ba851f0edd284629085230f8517a603d85e90cca170a2fec65b0bf917ee33185fa8c53281c3144a0f85520b7c03d861b8c36198c2e04a0d860e0bec406462f8cbe18ba190c2af064200f41694669889a15ec28a84008b6f19a42db8a0b8c7a108a504c66d0cbb15b42dcc5b90cb90aee15382ba940f198c30d4a05827a053a501c2a708aa0c0415d4a018a6216424ffc10513fb106c09d40b7883a0a8c2d240b5816a003405b49fb88060b041ab49f98af210642aa85a28a5b14b4293844c93ef0a0425d858493eb190c322860e8b27101c2c949f38aee16442c9850f08da11324f8c045059d27be258833c85e301bc17849ed884a166c4f5c6730c750bc615883d109320bc24f4c469059917be15885ee8b430a742d049e7878e0bba4f2c39d073e10024f1c40306b5169e2bc85a685d70ac417549e1871210024efc30f13ad194e331865293bb11dc02382d08c2f18e430b49db8cca17a24ecc50f0abd0bae1e4831105d5275e24789d28bdf0f2418882ee8b6b16d42f749d585620baa4e9c2b105d9273e15889ce8b0315cc2c049d18af205ec24b849b0b4d273e24e82ec939b050c0bd40e381ba038c011462788060eaa2dfc40f06da16fc31349cb85620bc24e4c9bb0849271e158849d05e1271633a86268bab19542ea49c38a1e14d24e0c5770b2526fe33286148c6719d4319437189ba0dc24dec5df0c7916fe2df863b084926ee4c4863c9373101c1ae49b78c06197c2f045a18af216824dac6150cca19322c1c52104fa160a4d9c6030cbe19b24d8c19903b126be218855a935b16ec33749ab813e12d44d249a98926156a4cfc27b133d269e0a2814704d926960cc81c0934715dc14484d90b2926862b98582933f15cc2908582933b263c152499b8c1a177e33585de8c0319ac300499985660ad42004997815e056c0e1499580de0bb24c9c1eb13230664142826c826704c4099498f931218324c6c47305a5184633185f08b7b16f4308498b82ae064a4c4c66b0cd119ce33a8672930f0a140de45e38ce619d430545bb8b76178a4c2c13104ea04ca4c1c33706a9) (q (ReplayFast.packedGroup 6 0x23dc049803f0122008c065891285db275c187895b0cb2078e0c0892c812303ac4bd81cd126e050c002806b091e0ac4049803f0122273401181f103061a9411b41cd89060bb2048c03f000a071c0f181a71471001647e891f11d20014016802912b624240bd896e800b024447b891f11d225ec02689ed0b82281c0e6800512c9073648b8058817708044f3400592f6073448f88e9009a27b42e080bb063e001205dc97b06ca14ec189896c8123247c474897b039a0134013809113da170418f80bb06ca0dac29d899512d927b648f807711d114ee48f88e9009a25ec1b5896513ae01c403b89370b82120c308853a93d3098403b4993891e264a4f3c46102a11966231865893bb0d8451049d181ca08524dac3370965268e0f58236932b0c4c4b245d58baa036248bc91f11d2245c17c804312b5264e189821a931b014c013892786c2283a48bc91f11d20bcc17e82f9122d249617d84a28b9f173c16f4031806206b45024923806e07fc0a8492180b6087c0b4491f825625ba48ec3ed07a9246e14289a481ff03fc068491993b61934251491792da256c23485f88bd705ec4ad45d58baa17aa1afc2f3061a07ec4ad435986b20fc41af45d38912017c0e583610ba524560e984971399195e32b803292170a6c11b43938726145c06849018c76108a47cc4230b6218f20f9c1eb042102fe0f98664817b06842264005817e001405e46298c520b7a271c1cd09c5025604a81a491db0a741364649892a272a314c62906f9037e06f80d0806700cc32448dd88be0af23fcc16914be0b82256c48d095919ae3b682470f1d198e1d5865f87f60d5a1d3c3a71319196e20e813a813b0ce404e465986860aea32bc9b503f506ce23e82de80af015c0d9425788fe059a0fdc455094506a60d481fb04ad19261a18a028ba7195c31085d302cd191624e82ee8c87126c514463980a2291a31bc45109450f6624083d88c6b050c4e845f9855e17e229dc0510a7518ae1578a508c4b017c53b46138552293a216c05f08590afe2b989f6829b15dc500413d827a05320a5c13d0295054609e8150826b04c409a4163854e0afa09fc13f02c50b8615482e082cf04fc0b34165827e05922ccc5750b31160e2b985828b0b15cc2c2459b8aea166a2f2c6130bc9182632286428b9718242e543b38c720eca30fc6390c3d176e31c85da8c47196431246078cb2188a301c65f0c0516c633585b084af19ac12b45b38cb618aa2d6c6630b5910be324842e87d718dc1f545b18c6a0faa12bc60704ad00262d880088b5b16b400443b38b66002202cc059076503b602f80ec84370ac410d46a5828628ca33ac141147519962bd8a24829f11740a7465780be286a32ac2b313dd164e2bb85928c5b0abc4f842eb80de0baa2f7c06f0bdd14662bd8518834b05140d2459f8af2167a2d1c5790b4516962bc85a4867b0acc19e416182820582167c2af059d0b5615782d4896715f425945918aee16422c7c5770b1d16362bb858c85df0ac417741f7828e07da2cac5770b29185614189a085a30abc16842cd855e0b3207bc49901ed181614e89f8816f15e405b45ff855e27722fdc407134517e61a882d0838b03ec01141bf837e09740e245f580ca274a2f8c49513a508ee18b82b1078e08ea2ecc46f13cd175e14c89928ba718242fc4003800624722e7ca5b0945000e09580028b5f0cc44e944e18cd618b2243c02d00f90af615382bc82d304fc0b443d9827e0ecc0e78a64879f01b40a18231145d0bb609f8a5885d30c344e941b388fe14ea047c45508f6128a001c91d00061284096819680eb06cc2e54003923e01d424782b1011e0bcc00182ed11b9000e48f8075091e0ac404782f300060ba2055ca1300ed000e00180ab044a249c270891c879b0f3c1e6431580de0c521e8c2b10b5d000e001891c85d326544854003815604fc0288003124e121c0b485f10cc6170448f8a7100ed000e04782f3123e01d424780ab00a204fc07b890b07b201ac47c81c902c617c42fa86630caa17042ec800281ef0ac403783d105dd000e04780ab00a2247c03a848f05620bcc03b800301ee0ed417444e1923e01d424782b109c2023a055c91f00ea123c158808f05e602ac48a45cd80b629022e4c40307590bb603282ec8b5f0bcc17644e185e61fe21ecc075011e0bcc4eb891e815701c417640a9882227b203ac0ab00ea020c46e4075923a04b448b891b123a02ac025807500da01a448583d90152249a055ca4901550c7e33185ce85a717ec0f140ab923a02ac48d417b88d21722055c17b015601d603a818c82f724740bd805300ba2374090890a815704ac46e40a991f2247c2488143122e0aa404782f305f229c448c8077055e11a42e186650b5e17342e9831f05a627a42708043067e240447680c90122292c05580a90d4a06c406b89210d1612fc528821682f7047c0bd45c9874613822e3c6750c0a095a1ecc2230772023c48f82f914e2246423483d909c2240406480f700ee176432a85c687b30e842b3892482f7247c0c2890b123e12440a18917011e0bcc46e82f914e22464157846900ee170c2e485c10cca18e433185d30bfe175c18f82d309c2010c47683d9043a05ec0e3892314fa078a1ecc65712150c7e1ca83a30742240449280c907b1023e48f808f063e01ac47c806511ba01c448a804b00fe) (ReplayFast.packedGroup 6 0xe9429c403382d6075a002c2d5000900962448166800b001448f88e9004a012c027805100a6244c49b8965092e01da012c02512ca0014019806b092a0c5418d4025807e24b448f88e905ae0324012802d0052009c4ad890911ee11dc06681b514f6025c0938351065d06d61d1896e819b00fc4968033000a247c465819500d2024c23b82af0282008c06680db02c206dc0da826d03aa0312064c91f11d225d417f82290b820c7c4b786110066001415e821d066224dc21680c8866301a448a42bd923e23a44ba82ff0452170418f896f14f2165c15e431f9226047c4b74229923e01f44744031805617a4018403f923e23a4114896500a600fc4ba4229829200cc002891f00d608a447b80930322074c062422992ea001424a803300d60f4448f88e9005605240188197032217b448a8261045201ec0278912863701ac2f8431593960f844b74313872e2372187c3b5043a1fe2175c4770632078a019c96f024a00ca174c5cb00fd00ce48482d5006625d2079c47701e501361e489ca806700cc49b891f11d200a447e804d0156015a16ac2eb00090af60928908819304b44a04033923e23a447e804d061e00cc0648965007e24b40be894112de247c474804d007e24b4023847708fa0bfc15e833f05aa29ec18c896d06c618a216ac3a10ad625f215ec91f11d217fc04b8319074625b4484836300522882064c033000a125c03882e88063115c018409788ee011c16a4033800a247c474895b060a00b422a807b0b8609844df89db0c9e0af415d81fb067e11f44b2897f09fa25b404b803311ed025e002849700e225fc1ca895b08aa1284189892d02fa25042b5896f12fa001446589cb012e03242c484088627001427e8071072a247c474895b005a125c465815103f2148c4be85390b120c4c19889cb0192025e04b8654862701c4002849713a50c3e002897505d713ec4bf407793960f244b7403f88fa0bfc0158457029500164bd800512ea00fc47b807705d624b422b847b123200c2175c96f061e09843278077007e23dc4bd800512ea11ec48f88e903f6128c175895b089e114c4b6804712fa26341d0896506be29ea187c077123e01fc47442eb80ee25ec002897508f6128c0fd844f08a6256c4be8319074203ce0238a7a80ef00144ba82eb122601dc4968457061d01de48f88e905d6244c027803f11ee0bcc0028975060e25b417f896512de0c144ad8027119617fc1a5834d019201dc4ea85c10c2203ca175c00512ea247c474830712da0bfc4b282eb12dd0c3e01f88f7123e23a4013804f00ee247c474800512ea0c144ad896f05fe2594183896d05e600fc47b80271196170c2e089db0c220544079830f062603241a589d3086210ec168800d06790c4e1a6839f059a18b42398909040a25f2079c00512ea25ec038806b01e50c3e48f88e9000a25d417f896505e62752079c937062a23f2064c3c50786100201fc00512ea247c474803f05e60c1c17f830512da25944b7895b00860d4418785ff059e113c2188473125a0e541d185ef12fa00ac4848913040a0324065c5d502a100fe4bd800512ea11ec48f88e9007e24b422b82ec807f0c4c48f88e9019623f4026807d019623f401f896512f600144ba847b0b820984329864f03f6128c4ad842b089e138c187836512d9032e0208141062600fc4b282b1000a25d448f88e9012601ac01180c7063601f42e0861114f2032c1da810d01e6244a18dc91f11d2013c0288913126e04344e340cb80d603144e581c7093a032a18ac1cf04ad0c4e01f8965000a247c474802b005a24b44ad8477061e141a174c2e912dd0c3e18581e285db128c0c1c64f04c201fa01fc91f11d2014c4bd800512ea11ec01f80250086256c0bdc4550297293425140cb84ae24da01fc91f11d2014c4bd803f11fa016431085cb00fa0014283891f11d200ac016892d12b611dc0f1831912dd00fe049891f11d2014c4bd800512ea11ec01f802d12b602cc19f835112da0d84314403f807e256c0a5896d019625ba0a5c91f11d2014c4bd800512ea11ec49340cb86320d441c0409188f60d842e7403f923e23a40298a73000a25d422a891f11d2014c04f897b08f6231c464807d0b82281c16f82e106ce0da41b0803e800b25ec48f88e9000a25940298091122e0be447b896f12b6009c0bd89090306170c2e089db0c22073449b8181125a06b40a581ff0195060e48f88e911ee009c03b409192f600144b28481123e23a4029809112b611a40c189370396174c0b3896d0bee0c6c13081e300f6009c47b41838122256c4bd800512ca120448f88e900a606044968183005627744b6418388d20c6c0f188f7123e23a4496802b00f6170c4ed81ad0062052c230818312fa25040ff8909008a0e9a0f1c0430bf102464bd800512ca120448f88e900a6231c464802d144201ec1b3836906c2170c2e089bf13b6184450381cd05c224dc0c0892d08c600c401fc2bd05760e141a4862307d5001648f88e9000a013c489831512dd00164bd891f11d200fc484802900ee170430881cd126e170c4ed80050122256c0f184631246032e0c18940812301ac4ef403f800a264c4b6806b123e23a4048803f005a277c4ad4091923e23a418185eb12dd00fe4bd8005132625b403582b1123e23a403d85c30b8217144df86110bfa073449b814305da))) (q (q (ReplayFast.packedGroup 6 0x2b2e0d585c68a1b12ac2864ac98206196a53bc50f0ab50a7614e8a768413035c2918208891f123c2264ac78016031254bc29b152d00ce01982670829080e1418202958b0e341c581f68c6b0dfc31a4ac384f6035c0994ac18c1a2afe14782a4957b177c09942038bbe262409982030c292aee2338536936f027c1ac40b3936e082200ec01d002202ca55cc5a914a12ade22b815094d7093c5354a6782ae299a55ac2870a6210142ca4ab388060d741fd83b0956311ac23382168877110c21d855e955f0f741c48aad8582189a0afc15f042d2aae24d855e955319ec2cd4aa7828a050c0ec4aa582de076a537c57d14dd2a8e0e8865095430e241ee840305820ea2535c1eb14d5283e2bd8a0e93c3100c4f049af8a1e26bc29a4a9f9312075254ec21108ea0852087c29b021d271e0f589c69537101c266859489e30384278498f931e185254cc40306a92a5e20d811302752a5624c855a9527126c2ad4a9183d6118a547c1a504d912fe27284be92df133c4b74a8389162a0a546c99b054905de0838176951715dc48f80b7083a124c4f944d5850a14bc26a858e94030a0c09948e185ee2382031c063140128761418a1c8787027c1e14a4f8506293a544c11b03192a1e29a8212950b129c2264a83891a169a540c48d0ab50f4614181330bca0f4253fc29706cd0f0e2dd8312821f043c1e14975899625d253ec3450b092876099861501a62872198c41d05460cc253cc277134129de2aa85a6897f12fc4da4a7581ca085a539c09f14e3054c0df490b83d6092c4854a6d8532040c48b826d03a2196a4f9c99913e513c60ab8216879f0a8427881d9093627c2198c3cf066227c2535c16b122d299e07082108b2713342c942bd882e0af233dc9df0cf5042608482e507ad29961f783fb06b9298e07281ed1491296e08d865a94b3051c5104a5189da02da527c585135a0c4a0cec57d033a09b20e2c1010389292e2508194949303ec1d34a4782a6063a4c8c1ed132129061418a41026528a60618a28948326b430a4a3b82b6289a519c535042927ae25589ea8c6b0b041ac43cf879e18d4034865a86630cc431a806d027528be133825d017928a606080228a3307bc28c4a2586ba0c641ad4a2183da008a4c9c4030582264c1d440938136024c1ab4a1d8a3608624f7c55313dd02f64d380bd04d9286e47e844d003e0312509c11d0cb5283e0f7826c886b10d4218855e8387070c10c4a0584da269c0ce844c940701b431a45158a2a1132500c0610cb527e61608354834b02640d24995858226524fbc4dd13e3107415185a693df153422649ed830206fa4f5c16b011a06524f4c19d1369279e147899c93bf16f415249dd8c2a034c28d83ae939b13b4255850689df13bc4da49c7853609b24d9c15304b608424bdc4ab12f526561f183ae93270fec1aa498d82b2065a4bfc1eb020608da0e1c267038525f60f5890a92f702340a9819692eb0a140ae896f833206f2273c4e709d61132054c5750151249623f86368c5309dc31442fb80a201f2048c2fb0121195e23e89248cab0c0432b4463853a118a0efc08303bd0d961428364852b09fc32a40cd852a0332189c2830269009602f8024806f00dc189461380ba184a484c4711211191603886448ceb011c33a496d854a266c32a496582e201840c8431f8506177c4c48133063e185220ac16b0ca1033620a80cc92bf1044211495b928211342bd81ef132125060b784eb136124de2068422904b2094200492d84b206f2493c423124727ac2cc4033853200ca48fc41d0546168a48bc103053608ca12dc26704b6054c0de491584ee0752489c4d90b25196e151865a921301040dc816084af014412b43d980be0f6247ec019143923de22a88e988fe128a471c183011d118622a82ba869f0c2c11ec34f0bfd08162aa823c8197118410280ca8bd317a450248c785061612169c1cb05a6073218ec46f007a0c74463437d86c20df203cc02700f12376053873882f700b40bd48cb80a60b82464c46f0632231e1a782d08ff30c442f842e985d218620a5c05308a20bfc0a545ed93d217b2352ca73057519860c186368cb311f40bd414b88fa052a0a6c405050e053232ac0a70269194e072824f025d132625f84c9089918c615a82b107a518a64ce85848c4705bc24f45fd8afa12c42004111821a044401142e386fe1334203838907ba0b0417183a9130614b22fcc38907ba0eaa2fac2af05660d522f5c4c7097a11322eac5290a5e11322e7c411019227ac21145c582d619440ca826709f60762064c295019112964de8422864f26f421242e3894a0b8c193459787f60fdc1ea45899296238c17c895e8a7701ac1ed41df849a05c40c641db83be098c0ed452593920afa271c16b0471120e276848288c715542314349848e0d22241c2a10b49118e0858236863f034c18f442d94121852064c411019105de0bb8650885715342a98409899613042264367882a0d9a1f5c2930b310f4633881b6878b09f429289a0878705c4119422984fa08a44d043c18ce6166a1d3c38d01a10dae2f2863086d316f433043678a8616621b2c15304250d7e1c483d28693148c2b6431f8a36085218ac4cf13810b56304841e857b137c2cd4229936608220eac51f134106de28f8614836b0b641e040cd8a921662064c5450b3101de24c85f4807f) (ReplayFast.packedGroup 6 0xac41ed826904ca08cc2bc86e50df61bfc2a4887510c2087c42541659022223417c887c827f15ec2bc8a80824305fc0c3812105e604fc08d816500ee0c74134826504660fe42bc83fd07a6157218ec2f304760c742e680f2862f0c5c43345cd84d20994119857907be157218ecb1f04d20994119831d05ee210442988650af615dc2bc856b0ab615744428431076a14d42e683a510690c7658f826904ca08cc2bd85770af2219c42a8843063a0ed42e688370ad6156c44a84310ba70e9429a431d8af215720b2c13f030e04ac0b243178ad622520c5c8770ad223620b3ca310a090596461886a827f062c09588aa8243062c0bf818702ca0c74308886d10b604842be857900b6248410f81cd08f204fc47b88ba82cb0c745038611030e05fc2be82650af209a408d82330ba611fc0b281671089059602b847f0c4a20fc41587f51096088407681651086072c18b831b10911fd62bc823b1086017c0128a19039a071c1da8a5d1091189623f857d0af2059e02d8921148a059c0e6887110ea071c59145d382fe04ac42c43258ad221aa18ec64b030e05fc0c5831d10b6227c44783250c4a04864558121108d0f662be857b02822c84226887f08ea00dc45e4325831605fc0c3864b063a216c44f888f0912017c45f8b2702ce17dc30f8a19076a0c942498b28864b216c436826b04ca09a40ec88bb07b2174c41788a1026e08cc423821f11560c943fa4b298af615e42ac4b27831622fc0bf885b0afa15e40e381cb11762c8e24984f2964315f42bd8141055e11dc226489f8316227c45f823b1155227e0c5817f030e0ac4436857d0af6099413481410a8208d444f844d08ea159c45e48f7838e13ca44fc85b044209ac132849503b222ec0e5808d0fe90c762be83ff07f20fcc0a0831d056223dc23b8669113d23de590885111ee2192590c2b10afa0ffc2bd83f907e605045908669089a12545918b258ad2221a591c08f0ad22342590c47108ea2c7423f856b10bd2c7631b88818ad6231218ec141063a2c744408b1f88fa11fc42a48818c6e07ec44084f711112c762be857b02820abc23b844d0926227e44f886b10ea0c842b28872913f15ac44f88c38ad222ca44fc3210ad2235218ec31d10ce224c047856b10f22254190888c863b11f418e88710c6e15ac46188cf113e220c19088ae913f115432b88a50a02234a18ec47d011e128c227845108a60c7442988810ba62224280887a863b15f42bd82650af209a4157844d093e2c7402f85d3039a17dc30f8a19076a15741198121115a0c7444f4b1d90be0c8442c4b1b911e21fc17c881296331154229888488b70bd41a0845b05be000415d465f8806197c1d84b1185262c42578c29915e12c5e3048422962b091455f45e9835e17a232cc02d0cb1258e473896305fa25aa50cc489143119ee33d83ea9627104416a83ea87530fec1f883a89247104449141c3850a054c0e14b1184ee257c493863d0c8e26242de8a790ace0a924e8c1eb04962742504ca0914f126d6138842713ea2b42261c4c313692c3e1388ace960709ec09949eb849a27aa3f9c2750fe513c612784f09493037452444ef834213ba15ec2970579171614c85c4863f09d418f43c988222c0c21140b1879202c23fbc29305220a3c3fb49ad84fe04d23f9c27f0fe50c7e546813481ff036c07f42bf935a0afa177c5df0626027c14281c104ce0c7a058c06f05dd004e009800b01612c3624e844c9617068c259404380860b3a584c3fb07e20eb2583c27f02652c16143859485ab0b5433c492392461092581c3c10c752be620883ea8c5b05043164a3b850a06f451d81c081530a4c05447f385061fca06fc38d01bd07be0f78af896032c0c58085fe96071e9c2e7877a92db09fc4b64ab5899e2ad2479c275026918b60a281bc8bff1ecc1bd87a681ff0e4407f41ad835e06b447942178bfe0b343168473042d2c061bd85cf0ef9084e233846b04252bfe3a6876303c21e62021c04700852bf614385d50b29249e2088926831b05040c64afb82ae01220f6c68703c21a0a06fc1ed01bd03fe0f680fe807b00f41684af98a561992502c285140906360a1818c95ef11b429a446f88de0b3257ac0e100912bce13a827304ee1f52578c9ef0b4d23b62bc81eb11d9011609b812e80870a14021804503850866133825d04312bbe08283e107a52a763ab81e10e8128864d38a2104d9291e1278a46887b10f42188534950f05040a3844908722a1a48ac91504ee26720a5c027029528ce10a850f153a28ca576c609084d2bae223843f0abd08b6116813a95bf0a0c2ef89890626161404f8ade8167148c0594ac788ea14da4ccc47102c108b613680cf845a033a006c00d158d14564cc8515080115862b085a2819f033c0fb4ae9849e055c044818c83ef145c0fb4a538836294a573c2770b0919a624c866892270a244894ae5851209b2571c16b049a245a542c4a9150902ce13d80b3158513662fd84d90b3a15444f4852c95c3026c19e4015803600540624adf896a06fa083c107046d2b762aa8a5495b702bc0dd4ad982d60a644d84aa985262aa207cc129032103d61388ad0800f03e400380f495af2b0c4d683c495ab05040a1818e8167035c0594ad3818a04ea0fec6670bba09ec09981fd0c292b461498acf848e0a921b3c60b0ce60d9a566c41b14a9)) (q (ReplayFast.packedGroup 6 0x6e402f4059800a06040908027102605f44048b21093615a440d4029800a05f412f8269063200a201bc00503020484013881305ae05f412f826905e60bdc506880b101e2044014c02901e5009e16b800502fa0604090825f04d200dc01382f305fa2c6c07988ab114200a61d083a3042a0592013c005030200dc029857d0af601d41578477142a22ec02c861d0c4216cc2e5807d004e00a4413883911560bac1d188a1012e0cfc1be4059806e00140c080751642126c45f857d0af60abc23b8a1511760164309882f026e211a03ac005030200dc029887f005a01f402985c1140e01d445f84850c260b7c42380791176016409b882e80f315f42bc849709e6074c4178363114213f446040758afa15ec2bc849b008e156c1da816b1196120427988ba80bf0cfc26d4037800a00dc590849b00be15ac2b488b3090e235202fc005006e2c8424d817d064a21d201bc2ff08fa014c002817d006e05ec4324057805a293201bc03705fe014c32c403785fe11f422c88cb076a001417f803710822c942bd8579093608c42b14037876a15ec2bc8613006e221a023c57b0af200de24d8558800b048402f8221000a201c02b8853060a011c58f81fb0c9a26fc00282210242201c02b8853060a017c106803710bd011e42c820d10be011c2b28860808f15ec2bc8046806f00dc42c81271065015e002805f0442015c42a83f9055e050423b83f30afa0ffc3348861041a159442f405782420014403805f0442216423b805710ae0c640f1823d103e052c42e4057841a217c22982ff0306195a028c57b0af22a52002c121000a15dc2bc85ab1039011e24c83c70ab1001602f820d0442015c308864b008e0bfc17a805f0442015c2fb82610c22192c02382ff041a187c50c83b500a201e4492822107fe0fe41f983fd000a01d445689091049001659082d70442017c0c4857904920d4c2ae84530aca127c32b800509f222a203ac16500ea195c22988291212231203ac8a31212208a023c0570c22192c2fb8261044211fc02f857b0aee011c03a817f060611dc157814102d2114c458407580ea05fe028821f10f9059e22a8305125101d62bd8577060601d41a7888c80eb01d4179830b124a224203ac47704d6097c1f983fd01e6078c1d681c10395011e02b86110c9617dc130822108fe017c0c48141041a01d4157804708ee2c840e68169063223240b3817f0926123a0e6c05108a2114c12b8895118a0c1c03c830d0bb220a20b4c169060e128a0b4c57d07fe0fe41f9888b114e19a42b288a880eb015c2fb826100a201d41104119867e11c40dc84da80eb087c2bb85790b56222202bc0510442017c0c4807505e60c1c18282ff02320834235815700ae21e40e6831c80af01440b48057039a0bea0b4c47f00a205a410e857b0af223240b3817f1352123e44a8565112d11ae02b81cd05f6059443c831d82fe220a0b2c1650ce90bee452888b063620b20b2c04704d6097c0b2425788a2114c46288a7069e225208cc1cd063901d602f857b0aee0c0c028822100ea0bd43278261043e014402f822100ea193c13081cd04ae071c17d8a451082046403d802910690bee441857d0af22c8c44342f5963223a2106c57b0aee0c0a105c06b018901d6028822108fe017c0e6846b05ea083410588cf1076114c01484a300ea0bea17ac051039a11dc157847f02d208742be83ff07f20fcc2bc814105ea2344334889300fe17045038a19076a157217ac051039a15ec2bb856505e90d4e23b857d0aee08340a988c510520d4c26d446b8442017c23f805102d22c84249846b00fe11fc2bd85770b820984503864f1432128c2a3845306062352235cb21092612542bd8577112e159444a8303841a2b1a17acac7119d088602f8189025a22aa0e5c20b0ce905fe2be826b04ca15e424a831b03ae13ca0b2c2eb1192070202fc121032a129c0a0846b091e017c312817f024215f42bd8b21089a059443c802d03960c0c44585031135072e2bd85790442215444b8a1f0bee098417d416582ca00b417c82f5039609a413282350af212ac37f85450dc9072e43084890c7223640e584fb11a10bd62bd857904431564085855a82cb15ec2bc88530912088444385590ab60ed41e5821d02ca03b452f88ca8443214c244826504d2150450f8221046a17dc30f85790dde014c2a1888905c20bf4281887a80bf1734312817f02420504409846b094e2c8440582b7091e2034403857d0af615e422682f51036017c0b2830f8796156202fc48900be15ec2bc8559061e156a17ac80704ca09a42a08221046a0bd425586e485eb203417a880f0a062072247c57d0af60ac424746c98ad622c2243c4770af615dc24343258aee15941928873074210f2312c62510ca2c842e684a710d91896090819502422024312886705f2050423584a710a215f4135857b04ca113437581d910e2072c36446eb89f621da364c4ab0d9118962be857b02820ac42e6886d08d6123a2e6c1211495121e1d08534863b223443e88af092a2c8210fc305090d05fe0908195094e05fa0c3c88905f220720bfc14104d209941198121032a11ac09f857d0af62c84226819507f20ff415883db04d2099411984ab02fe087c0c3881b112e0be444341878af2061c1108225107d087e403885505f2214a0c3c6ef0a861baa0bfc3f907fa) (ReplayFast.packedGroup 6 0x9ac12f81bc829f0bfc46f40298542053a00cc0190d0200a435c40198b5200620c4c3770849006648f8019020a040c57541838a4209f44e489a0803f047c32d40198032007c20e82a315722b4a0bfca89046505f614d897e82f70a24267858e82d30a2418a416595860dac1cd4163848e148413b8583045219c412989de829f13b40ee414b86d215c2093c29304e20d9c568412184b60d92079c99b0265025e1bb852480f70a4c493407595da19ba029c419080100a603a8097005201ec02986b480af0c144704053855e109c31e85df131203cc50083130c2a231c017809f08be12d41ac80570c3216d40a780030a421b5c0a981b10d8500a603d807505620abc0908949128e254c09588df00a60bfc4a584fb09fe253c4a686b5084e18f42ef8313013e00a40d8893113da1a12090c075012f1ad41bc86a281232c5c307407b80f61ad2047c2bf052901ee1ba807b011e109c31e85df0626027c4c488c7096a280406982af0c2a146c55986a8811f01d4179838080f70dd414186b5084e2a7c31e40758d6a01d434d808f012201ec34d82af0c7a177c4c48313118e027c25a837f06b1024604880970c7a03ce2ef898906260d1c463409780ea1a6c047c4250816103420782b1056a03ca03dc075084e024434d82af0c7a01ec047409180ea1ad404883130bbe18f42134091813e025c03a869b0afe10dc1598447055e0484093870113f614d40488706824f01d435a8097013e0484157869b0506103c212863d1312231c0ea84b506b2023e0478702824301d435a869b05620ad409080a7013e18f42ef898914021854463858301a6146c25a868503861a3a04bc09700ea1ad434d82b1056a0c4c2ef863d02431094205840d081e03ce5778708812f01d435a80970a021a6c14182af013e0dfc34f86a3081e109431d863d0ce6177c4c48a010c2a0754069851b0d520ebc1ee86ad01e6149434240f39312160c347844b088a10fc21b844705de246c50d868914fe284c35e408f87c6023a04bc2af00ea1ad434d80970646109c4ac863d131218542b5812d1271025e15789568123147c4a840758d360a0c04b809106ea01d454f8120812302440904097812e049c048863d07c203ca093c121012e0dd415785df13120c4c463809f096a0d640db83e30e0501d63898705080601d2090c63d012e0f8435a80f381e6108a08cc2930549025e35a8375055e025c211863d0bbe2624047809106261854463809f096a0d6428f8702812f0dd415782b10652102c04b80f3881e10343844097823618c2048c2830bbe262453e8312811f177c4c489dd140101fe20d8aee80fb103c211407b8bbe262450083970c2901e628d80d3148101d615982af0bea0d5c25a805d813e293a02cc3fb1531015e1cb8162809b11742f44047809e00ac03e40378a622742016c46d0b0e28da014c1b105a5009e24c862a800b0a0c4ce88c68003001401382f3139e009c000800503020484406888f060e0c14445888d005221e2013c047000a0604000802d111e00dc4458027009a238c449404d89fa226a016c141000a017c23a849d008e00dc013817d0302013402c8057000a06040be8027006e050402f8475008e127402682b1005a211c027807b0b8626fc1ec8839024a22aa02bc07100ba20fc0278057011e21c43fc886a80bb15ac03f82610c9e023c46787f9116101360268059914221a42b588a6809b17bc45586c910d5011e0238001000a05f40c0814110f2219443f805f08ea0162023c001000a05f40c0814108ee2c8402f849b10ce01344474037800200140be81810282011c23a805f10ce223c01b88791642126c026c569112d00de0a08005008e11d402f8001009a22440c0888f004e15f42bb8037067e0d0c26d81b9104100de22a802d006d0136002818100020504023847500be0dd4090857d07fe15ec1f984b5009a0d54195887906821bdc50a8506809b009c00280010282011c23a805f0302223c59084790cc1011e0138005030204840a0804700ba01d424e805f1642113c02682ed10fe211c0168341009e1a92026c071093a01341ba849d00e216ba03ac05d096a011c0138001000a05f40c0886700f2223a02ec05d008e009c002817d00ea11c4437807983062c7203ac05d000200140be8141062e017e2be857b05622c3202ec001000a06042be857b0282223c45c82b1093a017a023c027000200140be81810afa15ec0a084791642011c02e888f11720ac402fc47108990176002818102fa0004013847916420504023857d0af611ec02e8471089a0ac444984f711350176440886e808f011c432887f00b315ac4424047885200b41a0803785d20aea013c001000a05f40c081210afa15ec0a0881310122034158849d089a11d42b58818800304840138811006e00140c08121004e204c23e80591016000440780470c3e193c31b88150a022072023c121004e011c08f8804808f00dc00281810242009c409847d00ba184c170881b076a011a000c00503020484013881308aa00dc23e86570caa19343258801137e281c03a881700be116c00084711029017e24b857d0af20d8c27981d31005000623e857d0aee06cc22d8001102a017c2304075800a060409080271026115432b864b140e19344df847d0caa200401b857d0aee0d84048845b0002205408c846080bf)))) (q (q (q (ReplayFast.packedGroup 6 0x10e40a18449028e05040748185036219f434382910d6e001400b823f02fe1a42074c579000208dc35b82770956161456a8671047e277a008c0110d29008635f801d8626179433885828023004408d401784ea08ea008c143028a11240a3814104fe03a400e84d1038a18b40df898704b2075c571801115aa13ec55d82b304be250a008c0110042110421c8449028e2b8c2ad85ab0a6e110400b81370272048c096812914aa26541d789cb06a2258c37e81270df100760a08143028a00740df81bb04b2076427a80f915a903a60a1814501d109fe144896e84cb035c12380f2846f0a4c14886ce840b13e40ed41b180421b52074c2a104fd008636f867d00420acc368828f036100861268143028e245a008c67d04ea099400886dd0dbe29e43378671162218242de86e3126e2c5436d82050da10046010801101d219f415a82370e390ad61328439089214f412382b5048e09d438a899f029619bc149828f0c121c5c3738937040a1c3a15ac0d7120604b4483423795ae1c420d8c27502820a940a58005063e18340d88adf046d0ace12382450da10ac60698abc8423051c0a082108483090413b89e7134106364dd89368297263c152411b8d2a063428d811b047e050c0a0867d049a04a434881910942052c130418d8d62046c1278695023608fc0c6812d02461a0c33e868d0d220a3c0f3826112da02cc307869d0d4e18242e4893707121aaa102c29b0286051c0898204855f0244152427f89da07620f6c5790546269a0c6c24d0237051c56a818d02361a5413f841503d909fe08d812b0942050c3488683051e0914139892f121a089415283690add09a61bf89f8842308440728a8684cb099436f85230e290996290851f0db1097e35b85210d1908ee1208adf158108de36085210d8d08d625e82350b4a0fb41fb89c104ba12ca11ac25904c627041f884b2846703dc2d041ff8aa207fa118c4ed0b4d08863e785450f09087e0ee8aa7022106860d084c2843b119c4e1410d872204341ea42138aa2152c02542018bc608a2079c27501e608a20ffc4190b3d073e29082471411059606b8164838f123428b804a810b022c0428022838b066449689b0835f01ac4ea418b86b219d400141878abe23b42ac401980322bc20c2c019140905d600c8afc82cf006452c41518032288209fc01909b1045600c81c48223006451440bd803202f2083c019145d03de00c89ee81db006421540e38032256a05dc019081102c600c84e68157006408840818032038a038c0190bd501b600c82e280cf0064264405f80321752028c0191445013600c852c8097006422640238032008a023c673057900fe1208abe807314e451a83aa804b00640c68a84800328c445b812d004a21dc000813f11b2159c46b821f116d000643b80010af6097c2bb857904d223042b5818b116e235c2ad89af086207fa012c039103a0094460804b028600fc44d805f0002213c43b802b0ad6235c2398889060a11b4466864502162134027804c804b012c01f889b093a00941328269116e186c0588236807f00640258143007221dc000884f0afa09ac2bd825f04d200fc4608491089a119c23484650426235c0c388cd037a08040d787ea807f0b5c02588770002213c01c881d005615ec1fc82650af209a41fe82ff08ae01444268237008e170c4ed8643007e0542028c04b0462062a025c21d10ee00044278039103a00ac132857904d2218c11a823301ee226c07685f313b602ec46b88b7007e0f2c0a884ad08ae2302012c8770002213c01c881d005609942bc8269004a0874025805110c608cc08a806f113603b42f989db0176235c45b84ad007e2adc460405182e20092025c26504d2041a012c877007220742be857b07f20ff4012807100da226c426804b11b20f6c11183b90ff605d40c382ff11fa11a4460404b8af615e454940258096236401280511135009602588d910c621dc2be8579091202042fb80251242071c42680671062073c59188d28103218c244804b11b221dc000884f00722074015857b0af2185c45b808111ae02ec2f38611004a24844268067079620c42b181cf0926234a040c5770af226bc530813f072a22240b388c0809721dc000884f007220740158863009602ac0404039916e00e411081850af609942bc8269046a08cc246830e843f00042bd825f0aee09a410f4221807222dc000825f0af615dc1348221043f119c10f8aba844304fc46c88770ace235a01cc877116e00fc01c41ff946e0e94108403f8002213c2bb81f9040207fc46b803f107900e646088b7044208ec44d847d0002213c22b827f0642222401c82f71232054213fc8c110ee15ac46b422183162302106c26704ba08420f1c1e3041a23c41a088ee841b0d141a3894883c7259c47a834312a900660f186ad0032078c10686b50d32257c31d86730442095a0f1c0190d6a1a6415882b5020a106c1ed854103c618ec3398af90419098613a8b1484b70a6c081824b1345095e2a183ea83c7078c211424992be27d4114423d89be0f22114c27502310886208840d0e35078e20881e2843f174c108420d80321af20fdc95312c20be447241e3881e1c32090c23f0241073613a8a730269072e0e581cd12f2159c49f41cd8aca15ac4a241cb928626042b4897683870c9c14a41b984fe06c409a41b38002) (ReplayFast.packedGroup 6 0xd0e291872286831ca43cf8ac30ed10cfe3938ac30ecd0cae3c8872f04c21e0216ac2d5015a008a194c24f12f50c963bd82b90ef90c8e1eb89f10636196a190c4b115c1066e20781d4815707040df819b02ba056c02580ab00a20be41c7853a80230a8c26084cb0426004427b89f0863b1394259431981ea1db218bc0f50ec90c563e187b10f4a0ae41bd8948861f1eac1bb87b486171e443cb83c50ecd0c1e20787bc860b0fbc48e423188221e343c782310ea50c0e26b84c500950b5616a802286031e2c3b480f50f4d0bfe2f18af8829f07ac2ab818480af162402b814f128d096614f8258841715dc20d838914a6097c29384010932156c0268a970676082a17dc5fd02710b56028809c807f09c401f4269899e2692128c16704a108c61bb82d5057902ce12980b282ff06040ed40138c6a05fc118801304d103a62fd827f08ea066414f80e91282144c05881390095002651f8008845f08bc28b8aaa85e309ec09a421f85920eba0d9c1b3043d094606880228013094400442ef84a216b210fc251085d06ce12883b2815f0a7c2688285033225d448d8a0f036602bc0588991043d0b8e0cc829f0af210740a084ed079e09b44d88517045e157a0c3ca0f030d025604a826c803300643e3840f0f6d006600c87c68423137c55441d58b6e075200cc211003216a43e587310f26108c14982750c76191c33985bd01920fac15280f50f06150411f817d0ee1006617887470f921cc43c987b700321eb40c483770c7a0b8c2ef89890eba0c4c463899f05f5006617787930f921cc400c82f10e8e13443c987310f920b8c1bc87a11416177c4c48313036e027c31a87be85e31f2417787930e62023c3d681e100331d742768423083a18f432385df131216f450083130c2a231c0db826101a6027c28d84b50f7e1e0c2778ab3058e0062177c5ab04210ace05881dc84230acc3e4821112261eb417782b30f9208440b484050f7e133c39884250c7a177c5618771039a1e4a159c2b30f960bc4528875c85e31e4c10882e305e20bbc3d642f184221e4c171837509a21edc1bc850d0f410b8e14887310506109431e864715be16f4152815304061dc2054c37709be02a2159cb110f2508463c9874704221f2415987cb15720bc2159c7470e620acc17142bb894a0a52159c79305261d1c10887c90b2613341438771056619cc2cd84dd05760dd428442bb884a0aec323421184221f2c05b84ed0eba07843c942118f6e1cc43c9829305fe0dd41bc87a109560ab4108850a85ff1094155c63d0bbe262415542fb813e12d448d877085e307843ae42ef86ee1eda175c245055d0b8e3d687b7052a26f40c442ad8bba199c155c1b9118d0aa61648ab2854f16a40b4425589320bc2128c2a705fe19fc3598131055a0aac18188f9084615cc12a82510c761bd438582af05f60bbc38c42a785c60a9c17f86b305d6103c15442eb85fe16a455c817b0d96078436242e38d660bac17f82a98cfe1acc09882ad05520aac47c85a9016e247c44c849305c60bc2153c6970a3619fc35982ad054e0c0c211863d09c20e64155813111f2094432385bd04aa0bfc1548261159e0c042d480b7123e2264302849305e10c0e359840f0d410c0637485310da50bfe35d86b3082219fc15682ab0aea04c447c42fd880a01342c642f193960bc4035865a85f7104c15682a90556271431983bd01d6196c1dd80b90a8227dc1b94243895e27020f3c1e7048602ca0a2c4e502890bd64f88389083a196c17a83d485f3106c055813a85ef196c12f806b0136044406241ff89d207fa17ac3db07ba0c6a177c23f048a091c3768a910dc10bb62d48604812f103c04b42eb881e1bc2174c55502810b8e44c83c711690b8615189fe85bf103c1b6418d831a160a169c33700950afe040802305920eaa15dc5bd01e90ad624c821a8567182c07a42a1858a17e2135c1130aaa294a0b2c52302c901760f5824b08c50076160801d0a36264c1d484b500ba27ea134c3390101097e20d835e82ab0554254819684b3044409d42578f620ddc3dd401d8806290430a80d30cde0f0c331401180220072119c0110465021600880848427004410940278022009a00cc011003105d600881748477004428a411b8022046a08ac01102290446008811081ef004407b40ed802203b2091c0110245038e00880e28177004405d40b1802202c2055c01101550206008808080e30044038406d802201b2033c01100cd017e008805e809b0044026404b8022012a011c011004508de02d8a68846b03941f1823182fe0fec556421189ba0f020f6ca1114f100ee0ca803b031d071e185821a838b0b4453d834d06960e7420041bb848e0aba085c419021506c60f68a8a82ff100c13441478822095a02bc30100ad042e0858adc828b16a411a4143828e071a086c41b021905061508230806f0a1c01b413f88ce28da010c263004104e626289e8824715dc4f940e392ea038a08dc13f1225041e2bc8a6c808711bc02140f9849e299a010c26b020d007620c82130b45005e2d485928023004408d81450282005c31681bf130e0a2404f81b1003a0084379401d8362027c00e82910cfa091c18f401d8cfa007436640178022046c34a801704b20a3425a84cf0d6e09dc2c286710b7a0a9411f824704221a32074c57715c9005e25a84cf0882)) (q (ReplayFast.packedGroup 6 0xae1bb879c80170a3c1488750800f14ac05d4001800201b40cc8285020a03fc20d825902b62b6c0204001808201b4268805b008200ac0368027000e002c48983290a820a14000807b00ba1cdc3e287d1138626bc1e8815d0496271c069820c8017001c2a0802b00da010451885ab0bf614a4297800b0fee01ec39b87bd0f1209d420782ea80170a6c0a74007808200ac0368027020a0ed451e83050b2e0f5c1c78065139e002c49a89731222089400385db0bee08da005c00b0b55019608283050b2e13441bf810906b6019403e400b8bf614bc268800b05ce01f400680c514f602b44dc407d81fe0a144ff82d504c6265a005c4d10096274c09c800b09fa0d1a02ec07b12e21f1428f87d0805701b402082e100ba0cc4008802b00b704b409281488057046c0088105050a07e40d3807d016e24d448884e500b6084c227815d145a24ac03188e7027a00ac2f6407d82360044142807d02ba28b4031824f02a9046e008810506460c142cb810906fe0d6c032c0ad01890106082841b00820f7c1c483d314aa01dc036404380a201b2020c10500da03fc20d8285008606644ba829f04b20104507853509e1010e02183e10702010c092812d07c201b4032854100f6046c2ff87370f8a01d40c287d08237010c03283e100da0004091406580860f84036812d042e0494082806512fa1fdc58084270c8e16f4195811b124e078c487893b12a6088c19241e38b5606162678149850a26ca032c06d01fe0b844f8800d144e13a4032404380da0ca4021412380220a1417082a30a9615440068a3b1456099c0ae818480870e04021411b8e6e09843c4404380da0ca4021810500da046c4b585ff0526173c49381230a82242a091c77b06f61df2021c06d0652010a055c7b306ee1ef2032c0110546106c14289f109ca02aa021c06d023616ac032854100f61e9c3e287b306f60ae44a482cd08e6010a032c4cf020a01b418283d7160a093c091812f00ca17c44eb850682470a14070820f1455046e03682e1002202cc00682cf144e078c18a87a90f361cac3d5837900e901f62ce807c804f100c1c4802680a30f7c1c48a3d020a097c24c80ff050a0b84008854b001a01ac516805105ee057418e804a804f106c17d838901ca0f7c0828a3d0c4e1724013825e80ef194c0468076821b0f9c21140e9813e108c21383e706ea0e6415b83588167106c15185a90b4602dc26a84e5042502a6203817480fb04e4109406d81d201f43b387270f1e09ec054879107120f74036863b0c7a27142ef8989160604d4069809f155e1e3419a8377133e1e5c20283ad080a0a241ee810505be09a4105406d881e06243c6807900da1e5a054c40f00ff1294561407d81d201f41ee807f02361014144824280ff043405480b300fa0e2407481490c7618f432389c50bbe16f44c2803f062e034c05c8aaf00fe0b5c0b181230f61058e207833506ee0db20a4c40f07ba0e240c481230f6213442018aaf0c6a0374056807f05ca0afa091c27107ba01e412385210482052c3be829304d61eca086c0a9016603a403e83dd021a1cd409186470b7a00fc07a872504d61cda091c40f031201b4395410d881e160c0b1866f01a6182455781890e5502a639180b300fa03a4086877502361ddc036876b015201043a7411b823601f2086c40f07ba01e43b581890c8e16f41308b110eca09ac3bb40b38cd61cb43b680e900fa0f741c4841b01661eec2bb8289080a100403f8a3d0932150409185a90f7a0bfc18c40b384e21484120814b147a1dfc14985550f7901f607480b3081e0ba408681ed00fa18f432385df0b7a2b0c19580f50f8a18141388247008216a43ad82110f890436138872f0686091c21182af0c7a18fc1298293051e0a4430085b90e6e1c9439082070ae21074170829d0aaa03040e9814909420f840868085032107b620781ed14150ba639182750ede02cc20781d508461dd431d863d0c8e0a2433985df0b7a23cc130809f069a1d92059c72d0f6a1db456185df0c1a19ac0598b0e85bf0e2417080b905be0b5c03f407580ea06da121c105099e010410585948247090c091411b880a0a9a03ccaa100f22aba074c11b0f161d9c393878f06f2103c212863d0bbe262456187910b0603a43cb411b85d20bb420d811b007e0cdc1bc83010ef60a7458784ed05221d5219bc3190efe2c3c3de8291053a13b43ac411b86960bb41ba860d0c1e177c4c4860911e62614561809f01a6046c1bb83790f360d04268835913c604141ef825f14a62c2419b802682371e743da858306f604141ef8a5312be1eec3d4811b0f790d2e39483790e590bb63b483790ed90ba61a582e9069e03a4213863d0c8e177c2de8ac306560bb407a87c4869f0d3c20784250c7a191c0f685bd071200fc18b835187be0ad218bc2e1152e0c5c3c4434f8f7601d44cf434b85d21db4213863b0c7a191c33985df0b7a23cc130809f0eca0d2c144834d85da1ddc15e82690e9d0d2e3ba81ed1622042c3bb42e98e461cb413882470836103c15789b5051e0a4439b872505d21c8213fc41905d103a62678405051205a42ca85a907be0414105804185120a7c074827f04d201044ff42b5820a106c51e82b507a50d1e53d8982868b09843c340418082289a196c2c506590c2e1488b0e83db177c4c4830b03da1cd43e18ac30ee9) (ReplayFast.packedGroup 6 0x51c08d87b2830f06cc3c640bf886210cc05f417d8822062203cc079022105d60b6819482e3076c0eb848b004101ce14f813b00e60fdc188830d06ad056e31e8647131216f42c08797068a1cd2043c287099a2a6c203852f0a5202c40d08507094e05d2039c16d010e01ca0aac29f14de017c10a415180b603b20a4c0c301820a7c0cb8149032905360b7898a829307440ab815080df01bc03e409d833e0272090c61514f21f8a08dc74d05761cda076c7350e5e055438f40df80021c9c3cb808f0e7d02b60f187fc814b0384097400b850e164a003c00700161d4a003c00700161d9a01dc18f0076266203ec2550c9227c2029c63d126d001e005807d014a0a1406f833100a60a8c20e80e5049e054c523814914ea2a0c003405382f602b400c8727081a1e5c029879081bf07ac125810311da245c32d809902e20312052c00b00fa02b405280df0b52053206fc00b00fa02b400c8727081a1cfc3cb82ab084502ce16381c4814b006420680a5050e16a42c9806d0f1a10844de81b2815b0b8405c810501fe000420e8579015a003405283df04be0bdc16b89e100da1e3c2df83350f19029605287f30f221e3c20781d50f2d02963f087dd0fa6056c3ef407d801601f203cc13701bd0106208840f0fc9002e020874f008201e4059817b0e4202cc39c8287002e02943ab800b04221d42059c7630166028c00c40b38e421d8c208811b020a01ec05d85cf0a8208fc4be875080f301043b080790002006439089370c7a191c0de85bd04c21d4203cc0410ec22c443b182770e721d642078721011e07543ab875b00f2006449b863d0bbe2624059407985c20e2403c8350816706e457340478a862c4a020c04700820a443b6840f01661ddc20e872303c21cec1448123126e02ec31e82450bbe1d94479804d0b52133c04f81bf0b1d02ce15e86790c12078449b81230e75028e2a1807a808f01043ba872304ee1db420781d50ede0a4448089c516221ddc2b9868b0262078439d8123126e18f432082af0bbe26243038245130a23cc5738a790eca034c04f84b50a3614742b581030cb602e4023876b066a058c47c83870145011e3b6899515661da417682b705b20c22020c0ed0082000400c817b099e24dc31d863d0ce6177c0a381cd0e6d010602382870546005c0528145015a16a419880b7123e13a412a805f030e163c0d284f509f2007c52d80b312c60cbc0204047821e108c0f08aff0c76011c3a1410f88220c1a084c543124d03b607682910212048c2068120821303b413b829103c21d0c588840f15fe07543a28a63049e01dc00c89370c7a04244c4824515ce29e439e84b50a3607ac0be84f114ea043c0ac802301ee1394030407787120f7c082825f00ee28f2076c2910e6a1eec20781e10e96048c49b863d0176177c11f8245130a08c43c380d3029203b40be4121926e048431e423182460a443e889270a8215240be878683e3154c2a6806703e108962b982ad000a2b2c18f422388060afa0f8c35913c60b1c16941c1851609b20dfc1bf038211d4131856081bb07c406e83a683db16a40a2891f016e124c17e404d8b5205140f6804c83ff0b240e240e986b20d6c1648339004502fe26980a8809b05142d482fd009a131c05f8070815b16a40ff80e8814b05142d480a50a7e154c056420984f6082206dc0db01c2008a108c24512d902fe07b80be841f0e140b2415f850e057a0d7ca43035e12544e781da8417148412380ca840f0a3c05d40a58b52051405281ed886207b2056c54d01ee01c405641ed89d208ca0dec1eb02a60a140de41e38fe20a543ed41c9850a271a051c2dd05b6028a0bdc5a902f6051448f80b70926017a0dec9890bbe2872028c9f10cca13a402841b784ce097410a4121931209dc53c8585055e146c25a812083671cfc14a8726833708bc0ec419186ee1f620c4c40d081e1ffa064c0c91629061613982710e7505fe2758aa482bf0a6450b415d8cea0642015c37b0055056e2078155850207520a7c725011e1cf2073c53301ce057a0a5c8dd0e4104f620282a082730a24134412380020062065c275029500d601a80ca82370a4414987628193178c06440e98b520514074410984ee0aba074c287014a017c1f7858f098e01c41098518817709d415740a5850e017c2c840a38626231c05280a3096e12e40d940b391f6072449940ad850e14bc2c740758f5212ec3a1406d8f1a0ddc3c7406186762c2a008caf300221fb202dc7f30269010e20c829d0aaa010a029c28303a90146272804a8087074c11c401b8af2014a007c01b001e005417c402780d201840ca401184fa09ec3f0400180da014401380010f1a00440368051029a1e5c3938283050a1e3c021840f03121e6431d863d0ce6177c4c482bd062616144d587528087106c02880110906010a028c01100021c9c3c88051122613443cb81b70a3e19b4337862f0b761824074831280a300043c687910e4e0044036878f06ee01d43cb84cf09aa05ec05985290f3208c4058805a8023014403680af000228c4028806d00221e642e785d70ef100460cc80110051019620d810504b100460088a3a80a301b40328ab50b5601b40288065800201943a9807d8f321e3c14b823c80cb00042d487270f221e5c3c78283033501761618af480b7066414281bd147605fc28240418f36))) (q (q (ReplayFast.packedGroup 6 0x7b2029c78f0eda00fc3bf40478ed200fc3bd401d8806100419c82228013014c02080090032011c00580110836041452a8541003a015412b806d05262be433b86731312161403a83770e821dac3958131040607f4112405580a601040048019008e106c0828a550a82007458980df0f19011e0208405001200641ef8389083604141e98a5509321504029801d0822002c02a89fd152e011c146829f14ee01b42cc83ad030a01e4158867680ab106c0828a5507be0e241e984050aee0f3424c82b500d6026c19e8081088604f42ad80dd0045014e02080090032106c0828a550a82007401989fd051a249a019c03307be0e2420d810507a6100c15a806b018a0b041bf8092808f04144fe828d124500ce1ef8389083604141e9829f13fe0ad403580c100fd00763a68737003a02ac0878054803b0104004801907be0e2420d810507a6295424c879900161ddc123801d152e153c15a80670025007608787370f32081c3c4400980120074019874106ee1d0a019c033010600740048047052a177c029404780161dac3c687a900ee1df41bc81e10f3627ac3ab4033803a0024055401d803a002c3a68033008e1fa2044c40d03061ec200ec40d003a020a02ac1c30f650076098800900160074212863d0c8e177c2de8187052a2c1c4d680890f6500763b58767014e0c9c4794009801200743a64033824e1cfa00ec73f0016049c39d4009803a0024019818d0066010409387970f1e13341bc80130f1500ce020800b0e460bb41f18013099a0242004c01d081a010400584250c7618f432386730c66177c2de80cd0066020c0988b07135a00bc06a80a101121a4c2a181830f1e1e5c26680130f160b640da83bb07d216fc02a800901e1022613c8575052606a408c40838016022a019c0070e461d9c3b282291626040c044401d8082002c39b877700660dd404187a707c6007400984cd0fa1020e1bc87bc80671e6420684250c76020c4e2878903c2040c14d876313d60934571816b0f7a00cc3d3826701720b641b881d8813b103439181830e69025e3bf83790ef502461ba8775003a0bb2009c3e30025022e39b8723024e1c9a041c63b0c8e19cc2de80cd007e1e6203fc081155901ee005873b0eda1dac04b8774808301ec3c8804100f61d140f0875a808301ec3c8807b008201fc005876f157209fc3e18a1104821e0203fc07b00820064005876f031a2ae43e1407b80fe01ec043808280f701fc03d8007010f2b0c2ef863d010d01ee03f807b0081021e086816480f709d403d8ac30bc2177c301860d048e0a94129820880f7002c3b6840f00f501fe393807900821cb42078ab901d901ee0ea8ab90ee9010603d804100161f143b78791021e0a4c12380ba80f71cbc020c04100f61e64208807f0107002c3b3407b808201ec0038ac30bbe183407a8afe80f7010404381030106092403d8089847e150427140838016020c2ef863d021e108a043c08704ca09d400580c90ec9021e00580830bbe1834043803f0f11021e005877681072b0c3bb40798e3e078439040418e4e002c39180410e6e024407a4077819a178c01f406583221f5a005c1f90016001a02ec2d902c500a63ea82610fdd002e005802914b62ae4014805d0112019202ec00b0052018c06080db00e204ac0948a6b011210d408a811101160e4c4e1855f036e0f3a014c24f001601c402e8077010601e432d811702fe00a44ec81b680f3030406180db008901de0f58103049605dc32d80450182036a02eca6b00160174038841d053e04b403b807909e2143c2af8a83029901e6038801f0186030406d812d022a04440b38079072628cc2af825d079d01de03b806509e2270c10e898c80e70f3c2af4071883a050202ecab9001729ac005805d00e204ac04683810b5625ac055806d1622095a038c24f00e201cc041c105014a0192038c05d016a04940388073803205f4211805d023501c6127807707c2019410b8afa80bb093c005829f00ba13c4032855d00e2298c0f78a7500f2056403980870046020c0ba4073830205c2038c55d049e16ac038897112e6159c49e40718aba16ac12781cb09560f92032c0ff00c9017614f805d0a6614ac038807300f2021c045ca63022a008c0418652810f067c159407381ca093c14f808902ae011410682b280e3017420180e514c6002c038817d0032047c09583a1010e109c039809f15f601e412c809d07ee008c1ae835702da0812039c63d0bbe18ec339805b0e6e0334392405d801601c40be855d0032146c2d584230c7a2624045809f00ba25cc2a181210fa1017608f812b024a0f9402e80730182030c088816701a20fbc1fd851115ee2892039c29f027602741fa83ed00e6094202ec15700b9022e211863d0bbe0542038c24f053e106c08289ff01fe01dc03289af087a0384044815700e2086c1ed838f0a6a2ac40cb408786ea146c1f183a10696108c31e815b0bbe12d44db805a80e30f84045812e801715dc143800b03d6040c1258177138e19440cf817901b60552005c071003215742068147050e002c54d80bf099a021c29480b106fe140c0d081af0c4602a2038c24f050e15dc14f841b020a27fc07f82590186038427880f901122ba42948267008a0524549816f03a60f8401289d700e20f6c1fd84b2828f108c08dc63d0bbe18ec339840d030e) (ReplayFast.packedGroup 6 0xc144801700d9007e0fc84270c7a177c00f4023854e000a00fc33f0f21003e001800100320634001801f000201c412a854100321e5c1238271126e003c31f828f0b720d242b784a10046095c20e878701121f0c3dd81031592002419a8259017203042df82d90f4a02141f1832c8047007c0cc8797048e000400c8937079e01c42a0863f0b7215b428d83490c7a177c138800f051e107439a87870f862c0c09a810300121534069809f04b20c0c154401f800200643cb8271002a1d8200ec1230005006e3ad820f0e410056148800e802709ec0074011882606d2007c40d037500360c68796801303f406e40038006005400482a3083a15e4020800b00220b84082810b07120f4c007800d05ea01ac17b81f7018a006c04c84050381004600180070026006400e80110026006400e8003000e103421286470b7a18f42ef800b013a02240c3830b0296016a00ec0150026002420e8579008210140a285a903da02dc48f81b10b16131c274823b06422c2408b865a8007005400980090082007400f80c101860204001802302160e2415a8025011a0112012c06d06ea08fc4e684b504ae18a4147814f0ef9008e00980030012007c020801d002a002c00c802505da00460c682568007007c020801500220e2415a808d0022005400f804107120ad41798009083a04141e981410aa2150406180c10102004c05a83950016011411f84ab004e146c1d78675038e0b140018023018e00d446d88eb11fe24140278030804f109c32e863e8023002400f8041002a0044012c08d018601f40608a5714a210740a08503065a04540118a4901ba07d4133807280230024276841d0282007c061804101820204009801d00160a2c00a82a3002204a40128435020e099c11581d8804b28dc01e83ae8023004c1c08009003210740a0801f018601040608081003a002c14580b5002a0a8c2bc8045026e004406e85530a9a089c08880bd05960ebc56380488023103421286470b7a08fc0058011016a10ec21a84db146e0ebc33a8003035a1cfc55f802903061f9a00fc013003a002c145801500120a8c20e857900820b8432d80190206045c03781410a8208b421a8a37033e0ebc08a82c5005a0e04206800b084a191c2de801f0f4a060c3b4401f92ba0b64029401d9572002200ac041001215e420e8013003e0f8c013800d003a0054036802b153900761cf839d05a210042198ae0802b004c02083e300120a8c0968381003a009c00383df0032103420f863d0bbe04ac00f80330a82002c14580390af2005403c854d04aa009201cc0ad039e1e92012c00d00ae07ec27f84fb095200940b0806103be0312019c381083a15e448f89f109f60c6c190803313ca015a019c40d03061e92013c01d00120104038854107c6004c0058027005b01b417681cf04ad009e009801d001201041ef8019023e007c09583e3025a294405c85c5081a107c32385bd0c7a177c0058027008e02b2013c40d083e191c2de863b138a002c03d805300ba022200ec009003e004c20e8579008210140a285a903da02dc48f84c709260c8411d401380820024009803305c1004e00482a30af2010400580550516004c1ba8027005a007401c865a803b002c0208009007e0a8c20e85790206040407d8a03003a0e2c08e843b0abe012c541803a807f0a8c2bc801f007300540068079147207c2016c00b0082002402a8013004e0dd41458403054610742bc8a51007e01d432d80c10186020403b8a35005a016401c403f8012002c02080550026009c1ba8019081a0f8c176834b084618f432385df0b7a016c04f81f1012e014c01f83790f15009e00983750016015414580090082100c151841d0af2247c4f8807109ca13dc27d80270096196c00a800d147203a41ac806300d20572025c4030206040407d801d01d22b1404a402786ea100c00f812d002a003451c802701d1004e0058055051600440048019081a0a8c2bc80410026012c03f80830cb600540068a39084a18f42ef809d00f204cc2a9854d03e2034c03380910cea0b1c07b84bf09ca068c05b80c50a062592048ca650c4d020e2a0840d001210742bc804101d6040407d801d0706109431d8633077d01fe02580090026002c02a828b054610742bc80410256007c1f1812d002a003451c812500f2154c2a681f100ce01fc0598ab280ff04fc563819680f310ec0fb8a8e80970024009800b00aa0a2c00c840d0082100c151841d0af2294404e804b00ea196c06080c30102109431e85df00b6027c03b8039146a00b4532407788060eb41d7838d0592096203ac1030202033c21a826d146e067c040821f0229012e005800900aa004c276828b054615e4096804b020e099c0cd404b80120064206841f0c7a177c0058055083a004c04e8041003e030406180810c7618cc025805b013e04b41f1812b14a20a2c2bc843b086a28dc03a865f0cea0b2412c8a4904ce08bc0a1819280eb14040ff8ab28097150420180eb020604541df843505920e0c51b83b0802701540048019081a0104201841d0af2002c48f89f100ea13a427284f709fa027400981311486227420f895d12d218f41db85b10666100454c838b058e012a03ac00913e2137448f80410016007c20f80b900e218ec00684f709fa271451c89e303160ccc0d6836f0e8501560048041099a)) (q (ReplayFast.packedGroup 5 0x2e00780030016082c0658a01000e146c069802a800b0014000801b000609d4007800d002a00c4011825b0a8200b2006c005003e000408181a7001a00045648579007e006c021800900420064107815f000d00160d38001000a0044564804d00120032008c03500010016000801b000609d4007803704b615040028039002900160008003159200240204001807e006c0018275001e00a4013828f00760984305860d0bbe00042b9820b122a032c00283131402001c00f851b096a027c06981b7005e00740198235097e2acc0098017058e0042017c01b0006009c130860d0bbe0004189809f051e003c00284b5041629c40034011805e18cc09881ab0142171c0f281e900a203642a082130ba2006417780ef002101060f08024807f093c001824d004e0a3c00d80070416000201ac103002a008c003801b000609d40078031024e00d4016403d857a005a000c00b0006003c01e85a9003609d4000403d807a00ec00d8169080a007c013817b03ce001a01dc0030076006a01ec003003609d400780011572003201dc275001e00060018015000200e60168023882e005a010c2671545002600d800b000615e400780710a82154c2a68039003e002408881cf000e175c12580e7003a03dc010808f097e008a01cc51f085900d600c8541159900ce01180a7003500c6001801f0062006c06b80068063003c00a80f3003500b6149867a805715e40a982190391003e001800f048a009a007c00f000607ac11f801b0536245c5358173004a078400e828502a60d940ce81f30a36017c0698a4100150006000822080530004357402780021e12012c0010ebd008e00087ae803f00043e0401d80021d2200dc0010e65005e00087b8802b00043e7401380021e8a006c0010f2a00343a4400f80021dcc1238794801b07843af400b80021f32003c0010ee5000e3ca8001800e0a7c000800b033202bc1428a0f12ea02c40ee8a3b0982038a000c001003a000c05187668003000c00087768007003c001801d024e0032007c003003a00040c687d08007001c001801d001e0074000808a801f24dc31e85df05e2027c09c4007803a004c0038127001e1d4a009c00f00021d8a007c00f052e004c001400f800e07e400180150522003c091401580021e62009c1090245003e00087370f32004c3bb4001801e0054005828500020b8c0034015802a003c00384ed00060004171826f0006048c49b86470b7a2c543b2800315b2001a00ac767001f003c00a84050045005600e801b002e003c55c80030b5209c4489830f002a021c032401b803a005c00784270c8e16f458782911572006a00bc00f003e) (ReplayFast.packedGroup 2 0x200140018ac915720022001c001007e006c0018275001e0054011802d0a82150c00c811312fa0042002c00f0006006c0128005002a08040054005803600940018291000a00740008275001e2a34003400b807a0052003c00b02f601340038ac3003d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17430 : (runProg 6 (evenMask 217) (s17430,get4 s17430 0) p17430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h46 h60 h64 h76 h79 h80 h84 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u76 Z804 76) 79) 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s17430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5956,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1322,(R u109 (R Z2328 u77 77) 109),Z3564⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z6552,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,(R u29 Z1509 29),(R u49 Z2587 49),(R (R (R Z3980 u8 8) u72 72) u78 78)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z7207,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1830,(R u120 Z2880 120),(R Z4592 u103 103)⟩,⟨⟨(R u84 Z1019 84),(R Z7852 u64 64),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R Z3179 u46 46) u64 64),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6068,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1369,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3651⟩,⟨⟨Z255,Z6608,Z255,Z255⟩,(R u93 Z1594 93),Z2628,(R (R (R Z4019 u8 8) u72 72) u103 103)⟩,⟨⟨(R u76 Z600 76),Z7541,(R u76 Z600 76),(R u76 Z600 76)⟩,Z1859,(R u60 Z2959 60),(R (R (R Z4754 u8 8) u72 72) u78 78)⟩,⟨(R u93 Z1083 93),Z2176,Z3259,(R (R Z4862 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6256,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1414,(R u113 Z2514 113),Z3761⟩,⟨⟨(R u79 Z340 79),(R Z6672 u64 64),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1749,(R u120 Z2764 120),Z4318⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7725,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1936,Z2999,(R (R Z4804 u8 8) u72 72)⟩,⟨(R Z1145 u88 88),(R Z2214 u44 44),Z3351,(R (R (R Z4884 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6444,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u93 Z1489 93),(R u49 Z2531 49),Z3864⟩,⟨⟨(R u76 Z499 76),Z6848,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1789,(R Z2809 u56 56),Z4463⟩,⟨⟨Z934,(R Z7775 u64 64),Z934,Z934⟩,Z1983,(R Z3050 u124 124),(R (R Z4824 u8 8) u72 72)⟩,⟨(R u24 Z1203 24),(R u76 Z2277 76),Z3454,(R (R Z5146 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5988,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1330,(R (R Z2381 u78 78) u112 112),Z3613⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z6568 u64 64),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,(R u93 Z1535 93),(R u49 Z2591 49),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R u76 Z547 76),Z7285,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1839 u44 44),(R u120 (R Z2890 u88 88) 120),(R Z4628 u103 103)⟩,⟨(R u84 Z1030 84),(R u109 Z2110 109),Z3196,(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6092,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1394,(R u49 Z2490 49),Z3689⟩,⟨⟨(R Z269 u8 8),Z6624,(R Z269 u8 8),(R Z269 u8 8)⟩,(R u49 (R u1 Z1675 1) 49),(R u120 (R u84 Z2667 84) 120),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z7545 u64 64),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,Z1866,Z2979,(R (R (R Z4758 u8 8) u72 72) u78 78)⟩,⟨(R u24 Z1098 24),Z2183,(R u120 Z3292 120),(R (R (R Z4868 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨Z87,Z6280,Z87,Z87⟩,(R u84 Z1441 84),(R u113 Z2519 113),Z3773⟩,⟨⟨(R u1 Z408 1),Z6683,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1756,(R u120 Z2772 120),Z4384⟩,⟨⟨Z883,(R Z7741 u44 44),Z883,Z883⟩,(R Z1948 u46 46),Z3018,(R (R (R Z4808 u8 8) u72 72) u112 112)⟩,⟨(R u24 Z1154 24),Z2224,Z3357,(R (R Z4892 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6504,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 Z1495 93),(R u113 Z2551 113),Z3874⟩,⟨⟨(R Z510 u78 78),Z6876,(R Z510 u78 78),(R Z510 u78 78)⟩,(R Z1812 u103 103),(R u120 Z2818 120),Z4487⟩,⟨⟨(R Z960 u20 20),(R Z7801 u44 44),(R Z960 u20 20),(R Z960 u20 20)⟩,Z1994,(R u60 Z3061 60),(R (R Z4828 u8 8) u72 72)⟩,⟨(R u29 Z1266 29),(R u45 Z2306 45),Z3489,(R Z5432 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6004 u44 44),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1354,(R u45 Z2385 45),Z3619⟩,⟨⟨(R u1 Z195 1),Z6584,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u29 Z1555 29),(R u113 Z2605 113),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R u79 Z556 79),(R (R Z7382 u44 44) u64 64),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1849,(R u113 Z2927 113),(R Z4654 u112 112)⟩,⟨(R (R u84 Z1038 84) u88 88),(R u109 Z2122 109),Z3207,(R (R (R Z4852 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6168 u64 64),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1406,(R u113 Z2506 113),Z3715⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z6644 u44 44),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2719 113),(R (R (R Z4030 u8 8) u72 72) u112 112)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z7589,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1870,Z2991,(R (R (R Z4762 u8 8) u72 72) u78 78)⟩,⟨(R u24 Z1111 24),Z2187,Z3323,(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6408,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u29 Z1472 29),(R u49 Z2523 49),Z3800⟩,⟨⟨(R Z455 u77 77),Z6696,(R Z455 u77 77),(R Z455 u77 77)⟩,Z1761,(R u120 Z2776 120),Z4422⟩,⟨⟨(R Z907 u20 20),Z7745,(R Z907 u20 20),(R Z907 u20 20)⟩,Z1963,Z3042,(R (R Z4814 u8 8) u72 72)⟩,⟨Z1186,Z2235,Z3412,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6520,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1501 29),(R u113 Z2555 113),Z3879⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z7009 u44 44),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R Z1817 u103 103),Z2831,(R (R Z4523 u96 96) u103 103)⟩,⟨⟨(R u84 Z970 84),(R (R Z7831 u44 44) u64 64),(R u84 Z970 84),(R u84 Z970 84)⟩,Z2002,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z4832 u8 8) u72 72)⟩,⟨(R u93 Z1292 93),(R u109 Z2315 109),Z3498,(R Z5454 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6020,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1358,(R u109 Z2420 109),Z3641⟩,⟨⟨(R u65 Z232 65),(R Z6599 u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1590 93),(R u113 Z2615 113),(R (R (R Z4008 u8 8) u72 72) u96 96)⟩,⟨⟨(R u76 Z594 76),Z7523,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1855,Z2942,Z4687⟩,⟨(R u93 Z1070 93),(R (R Z2157 u44 44) u46 46),(R Z3234 u64 64),(R (R (R Z4858 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6212,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1410,(R u113 Z2510 113),Z3756⟩,⟨⟨Z300,Z6656,Z300,Z300⟩,Z1723,Z2751,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z7696 u64 64),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,(R u109 Z1906 109),(R Z2995 u124 124),(R (R Z4799 u8 8) u72 72)⟩,⟨Z1140,Z2209,Z3333,(R (R (R (R Z4878 u8 8) u72 72) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6424 u44 44),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u93 Z1484 93),(R u49 Z2527 49),Z3830⟩,⟨⟨(R Z483 u12 12),(R Z6712 u64 64),(R Z483 u12 12),(R Z483 u12 12)⟩,Z1770,Z2780,Z4442⟩,⟨⟨(R u84 Z924 84),(R Z7758 u64 64),(R u84 Z924 84),(R u84 Z924 84)⟩,Z1973,(R Z3046 u124 124),(R (R (R Z4818 u8 8) u72 72) u103 103)⟩,⟨(R Z1196 u88 88),Z2240,Z3427,(R (R Z5107 u78 78) u103 103)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z6536,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,(R u29 Z1505 29),Z2575,Z3885⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z7087,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,Z1822,(R u120 Z2869 120),Z4566⟩,⟨⟨Z980,(R Z7842 u64 64),Z980,Z980⟩,Z2035,(R u109 (R u93 Z3147 93) 109),(R (R (R Z4838 u8 8) u72 72) u96 96)⟩,⟨Z1307,(R u109 Z2320 109),Z3506,(R Z5606 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5960,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1323,(R u109 Z2360 109),Z3566⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z6556,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,(R u29 Z1510 29),(R u49 Z2588 49),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z7245,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1831,(R u120 Z2883 120),Z4596⟩,⟨(R u84 Z1024 84),Z2083,(R (R Z3181 u46 46) u64 64),(R (R Z4843 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6072,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1370,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3656⟩,⟨⟨Z256,Z6612,Z256,Z256⟩,(R u93 (R u79 Z1595 79) 93),(R (R Z2651 u20 20) u56 56),(R (R (R Z4020 u8 8) u72 72) u103 103)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z7542,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,Z1861,(R u60 Z2962 60),(R (R (R Z4755 u8 8) u72 72) u78 78)⟩,⟨(R u93 Z1088 93),Z2177,Z3260,(R (R (R Z4863 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6260,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u60 Z1417 60),(R u113 Z2515 113),Z3762⟩,⟨⟨(R u79 Z343 79),Z6676,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1751,Z2768,Z4336⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7731 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1937,(R u60 Z3005 60),(R (R (R Z4805 u8 8) u72 72) u103 103)⟩,⟨Z1146,Z2217,Z3352,(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6448 u64 64),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u93 Z1490 93),(R u49 Z2532 49),Z3866⟩,⟨⟨(R u76 Z500 76),Z6857,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1799,(R Z2810 u56 56),Z4466⟩,⟨⟨(R Z957 u20 20),(R (R Z7781 u44 44) u64 64),(R Z957 u20 20),(R Z957 u20 20)⟩,Z1984,Z3051,(R (R Z4825 u8 8) u72 72)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R u76 Z2283 76),Z3456,(R (R Z5147 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5992,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1347,Z2382,Z3614⟩,⟨⟨(R u76 Z182 76),Z6572,(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R Z1552 u78 78) u96 96),(R u113 Z2602 113),(R (R Z3997 u8 8) u72 72)⟩,⟨⟨(R u76 Z548 76),Z7312,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1845,(R u120 (R Z2891 u88 88) 120),(R Z4643 u103 103)⟩,⟨(R u84 Z1031 84),(R u109 Z2115 109),Z3202,(R (R (R Z4849 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6108,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1401,(R u49 Z2491 49),Z3691⟩,⟨⟨(R Z270 u8 8),(R Z6632 u44 44),(R Z270 u8 8),(R Z270 u8 8)⟩,(R u49 (R u1 Z1678 1) 49),(R u120 (R u84 Z2673 84) 120),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R (R Z7551 u44 44) u64 64),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,Z1867,Z2982,(R (R (R Z4759 u8 8) u72 72) u78 78)⟩,⟨Z1105,Z2184,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z6288,Z88,Z88⟩,(R u76 Z1442 76),(R u113 Z2520 113),Z3793⟩,⟨⟨(R u65 Z434 65),Z6684,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1758,(R u120 Z2773 120),(R Z4391 u103 103)⟩,⟨⟨(R Z904 u20 20),Z7742,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1951,Z3037,(R (R Z4811 u8 8) u72 72)⟩,⟨(R u24 Z1155 24),Z2225,Z3359,(R (R Z4893 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6508 u44 44),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1497 93),(R u113 Z2552 113),Z3875⟩,⟨⟨Z512,Z6909,Z512,Z512⟩,(R Z1813 u103 103),(R u120 Z2820 120),Z4492⟩,⟨⟨(R u84 Z967 84),(R (R Z7802 u44 44) u64 64),(R u84 Z967 84),(R u84 Z967 84)⟩,Z1996,(R u60 Z3067 60),(R (R Z4829 u8 8) u72 72)⟩,⟨(R u93 Z1281 93),(R (R u45 Z2312 45) u46 46),Z3493,Z5433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6008,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1355,(R u45 Z2393 45),Z3620⟩,⟨⟨(R u65 Z221 65),Z6588,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1557 29),(R u113 Z2612 113),(R (R (R Z4005 u8 8) u72 72) u96 96)⟩,⟨⟨(R u79 Z557 79),Z7390,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1850,(R u113 Z2928 113),(R Z4656 u112 112)⟩,⟨(R u84 Z1039 84),(R u109 Z2128 109),Z3208,(R (R (R Z4853 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6184,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1407,(R u113 Z2507 113),Z3716⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z6648 u44 44),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,(R u113 (R u65 Z1704 65) 113),Z2731,(R (R (R Z4031 u8 8) u72 72) u112 112)⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z7611 u64 64),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,Z1871,Z2992,(R (R (R (R Z4763 u8 8) u72 72) u78 78) u112 112)⟩,⟨Z1114,Z2188,Z3325,(R (R Z4875 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6412,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u29 Z1473 29),(R u49 Z2524 49),Z3818⟩,⟨⟨Z459,(R Z6700 u64 64),Z459,Z459⟩,Z1762,Z2777,Z4423⟩,⟨⟨(R u84 Z920 84),(R Z7747 u64 64),(R u84 Z920 84),(R u84 Z920 84)⟩,Z1969,Z3043,(R (R (R Z4815 u8 8) u72 72) u96 96)⟩,⟨Z1193,Z2237,Z3413,(R (R Z5091 u78 78) u96 96)⟩⟩,⟨⟨⟨Z139,Z6524,Z139,Z139⟩,(R u29 Z1502 29),(R u113 Z2556 113),Z3880⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z7011,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,Z1818,(R Z2839 u103 103),(R Z4546 u96 96)⟩,⟨⟨(R u84 Z971 84),(R (R Z7832 u44 44) u64 64),(R u84 Z971 84),(R u84 Z971 84)⟩,Z2003,(R u45 (R u29 Z3115 29) 45),(R (R (R Z4833 u8 8) u72 72) u112 112)⟩,⟨(R u93 Z1293 93),(R u109 Z2316 109),Z3500,(R Z5462 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6024,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1359,(R u109 (R u79 Z2421 79) 109),Z3642⟩,⟨⟨(R u65 Z233 65),(R Z6600 u64 64),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 (R u79 Z1591 79) 93),(R u113 Z2616 113),(R (R Z4012 u8 8) u72 72)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z7531,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z1856,Z2946,Z4692⟩,⟨(R u93 Z1076 93),(R (R Z2159 u44 44) u46 46),(R Z3235 u64 64),(R (R Z4859 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6220,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1411,(R u113 Z2511 113),Z3758⟩,⟨⟨(R Z323 u8 8),Z6660,(R Z323 u8 8),(R Z323 u8 8)⟩,Z1735,Z2754,(R (R Z4047 u8 8) u72 72)⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z7711 u64 64),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,(R u109 Z1917 109),(R Z2996 u124 124),(R (R Z4800 u8 8) u72 72)⟩,⟨(R Z1142 u88 88),(R Z2210 u44 44),Z3337,(R (R (R Z4881 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6428,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u93 Z1485 93),(R u49 Z2528 49),Z3854⟩,⟨⟨(R u76 Z488 76),Z6756,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1782,Z2785,Z4446⟩,⟨⟨Z926,Z7761,Z926,Z926⟩,Z1974,(R Z3047 u124 124),(R (R Z4819 u8 8) u72 72)⟩,⟨(R Z1197 u88 88),Z2241,Z3428,(R (R Z5138 u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z6540,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,(R u29 Z1506 29),(R u49 Z2576 49),Z3886⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z7151 u64 64),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1824,(R u120 Z2871 120),Z4568⟩,⟨⟨Z988,Z7844,Z988,Z988⟩,Z2041,(R u109 (R u93 Z3150 93) 109),(R (R Z4839 u8 8) u72 72)⟩,⟨Z1310,(R u109 Z2322 109),Z3545,Z5666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5968,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1327,(R u109 Z2361 109),Z3589⟩,⟨⟨(R u76 Z176 76),Z6560,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u93 Z1531 93),(R u49 Z2589 49),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z7266,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1834,(R u120 (R Z2888 u88 88) 120),(R Z4604 u112 112)⟩,⟨(R u84 Z1025 84),(R u45 Z2084 45),(R (R Z3182 u46 46) u64 64),(R (R (R Z4844 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨Z35,(R Z6076 u44 44),Z35,Z35⟩,Z1380,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3675⟩,⟨⟨Z265,Z6616,Z265,Z265⟩,(R (R Z1629 u16 16) u64 64),(R u120 Z2660 120),(R (R Z4021 u8 8) u72 72)⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z7543,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,Z1862,Z2965,(R (R (R Z4756 u8 8) u72 72) u78 78)⟩,⟨Z1091,Z2178,Z3261,(R (R Z4866 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6268 u44 44),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u60 Z1420 60),(R u113 Z2516 113),Z3763⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6680,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1753,Z2770,(R Z4339 u103 103)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7732 u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1940,(R u60 Z3006 60),(R (R Z4806 u8 8) u72 72)⟩,⟨(R Z1147 u88 88),Z2220,Z3353,(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6496,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1492 93),(R u113 Z2549 113),Z3868⟩,⟨⟨(R u76 Z501 76),(R Z6862 u64 64),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1800,(R u120 Z2815 120),Z4476⟩,⟨⟨(R Z958 u20 20),Z7789,(R Z958 u20 20),(R Z958 u20 20)⟩,Z1987,(R u60 Z3054 60),(R (R Z4826 u8 8) u72 72)⟩,⟨Z1254,(R (R Z2289 u112 112) u124 124),Z3458,(R (R Z5171 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5996,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1348,(R u45 Z2383 45),Z3615⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z6576 u44 44),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,Z1553,(R u113 Z2603 113),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R u79 Z551 79),(R Z7346 u44 44),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1846,(R u120 (R Z2892 u88 88) 120),(R Z4648 u103 103)⟩,⟨(R (R u84 Z1036 84) u88 88),(R u109 Z2116 109),Z3205,(R (R (R Z4850 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6140,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1402,(R u49 Z2493 49),Z3708⟩,⟨⟨Z283,(R Z6636 u44 44),Z283,Z283⟩,(R u49 (R u1 Z1679 1) 49),(R u49 Z2682 49),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z7559,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,Z1868,Z2989,(R (R (R (R Z4760 u8 8) u72 72) u78 78) u103 103)⟩,⟨(R u24 Z1107 24),Z2185,Z3317,(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6292 u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u84 (R u76 Z1447 76) 84),(R u113 Z2521 113),Z3794⟩,⟨⟨(R u65 Z440 65),(R Z6688 u64 64),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1759,(R u120 Z2774 120),Z4414⟩,⟨⟨(R Z905 u20 20),Z7743,(R Z905 u20 20),(R Z905 u20 20)⟩,Z1961,Z3038,(R (R Z4812 u8 8) u72 72)⟩,⟨(R u24 Z1158 24),Z2229,Z3373,(R (R (R Z4896 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6512,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 (R Z1499 u77 77) 93),(R u113 Z2553 113),Z3876⟩,⟨⟨Z528,Z6951,Z528,Z528⟩,(R Z1814 u103 103),(R u120 Z2822 120),Z4507⟩,⟨⟨(R u84 Z968 84),Z7810,(R u84 Z968 84),(R u84 Z968 84)⟩,Z1999,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R (R Z4830 u8 8) u72 72) u103 103)⟩,⟨(R u93 Z1286 93),(R u109 Z2313 109),Z3495,Z5441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6012,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1356,(R u45 Z2394 45),Z3633⟩,⟨⟨(R u65 Z226 65),Z6592,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u29 Z1566 29),(R u113 Z2613 113),(R (R (R Z4006 u8 8) u72 72) u96 96)⟩,⟨⟨Z558,Z7493,Z558,Z558⟩,Z1852,(R u113 Z2933 113),Z4666⟩,⟨(R (R u84 Z1040 84) u88 88),Z2136,Z3209,(R (R (R (R Z4854 u8 8) u72 72) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6196,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1408,(R u113 Z2508 113),Z3735⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z6651 u44 44) u64 64),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,(R u113 (R u65 Z1705 65) 113),Z2734,(R (R (R Z4032 u8 8) u72 72) u112 112)⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z7617 u44 44) u64 64),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R u45 Z1873 45),(R Z2993 u124 124),(R (R (R Z4766 u8 8) u72 72) u78 78)⟩,⟨Z1127,Z2189,Z3328,(R (R (R Z4876 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6416,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u29 Z1476 29),(R u49 Z2525 49),Z3823⟩,⟨⟨Z465,Z6704,Z465,Z465⟩,Z1763,Z2778,(R Z4426 u96 96)⟩,⟨⟨(R u84 Z922 84),(R Z7749 u44 44),(R u84 Z922 84),(R u84 Z922 84)⟩,Z1971,Z3044,(R (R Z4816 u8 8) u72 72)⟩,⟨Z1194,Z2238,Z3417,(R Z5100 u78 78)⟩⟩,⟨⟨⟨Z141,Z6528,Z141,Z141⟩,(R u29 Z1503 29),(R u113 Z2557 113),Z3881⟩,⟨⟨(R (R Z535 u12 12) u15 15),(R Z7017 u44 44),(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,Z1819,(R u120 Z2867 120),(R Z4547 u96 96)⟩,⟨⟨(R u84 Z972 84),Z7835,(R u84 Z972 84),(R u84 Z972 84)⟩,Z2030,(R u45 (R u29 Z3121 29) 45),(R (R Z4836 u8 8) u72 72)⟩,⟨(R u93 Z1299 93),(R u109 Z2318 109),Z3503,Z5522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6028 u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1360,(R u109 (R u79 Z2424 79) 109),Z3645⟩,⟨⟨(R Z244 u77 77),(R Z6603 u44 44),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u93 Z1592 93),(R u113 Z2617 113),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z7539 u44 44),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,Z1857,(R u60 Z2947 60),(R Z4702 u112 112)⟩,⟨(R u93 Z1077 93),Z2164,Z3242,(R (R (R Z4860 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6232 u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1412,(R u113 Z2512 113),Z3759⟩,⟨⟨(R (R Z324 u8 8) u15 15),Z6664,(R (R Z324 u8 8) u15 15),(R (R Z324 u8 8) u15 15)⟩,Z1736,(R u120 Z2762 120),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7717 u44 44) u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1920 u103 103),Z2997,(R (R Z4801 u8 8) u72 72)⟩,⟨(R Z1143 u88 88),(R Z2211 u44 44),Z3339,(R (R (R Z4882 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6432,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u93 Z1486 93),(R u49 Z2529 49),Z3860⟩,⟨⟨(R u76 Z489 76),Z6798,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1783,Z2787,(R Z4450 u112 112)⟩,⟨⟨Z927,(R Z7769 u44 44),Z927,Z927⟩,Z1975,(R Z3048 u124 124),(R (R Z4820 u8 8) u72 72)⟩,⟨(R Z1198 u88 88),Z2270,Z3451,(R (R (R Z5140 u78 78) u96 96) u103 103)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z6544 u44 44),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u29 Z1507 29),(R u49 Z2578 49),(R (R (R Z3978 u8 8) u72 72) u78 78)⟩,⟨⟨(R u76 Z541 76),Z7165,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1825,(R u120 Z2874 120),Z4586⟩,⟨⟨(R u84 Z1017 84),Z7846,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R Z2053 u8 8) u56 56),(R u109 (R u93 Z3151 93) 109),(R (R Z4840 u8 8) u72 72)⟩,⟨Z1317,(R u109 Z2323 109),Z3547,(R Z5708 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5980,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1329,(R u109 Z2363 109),Z3591⟩,⟨⟨(R u84 Z177 84),Z6564,(R u84 Z177 84),(R u84 Z177 84)⟩,(R u93 Z1533 93),(R u49 Z2590 49),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R u76 Z546 76),(R Z7275 u44 44),(R u76 Z546 76),(R u76 Z546 76)⟩,Z1837,(R u120 (R Z2889 u88 88) 120),(R Z4624 u103 103)⟩,⟨(R u84 Z1029 84),(R u45 Z2096 45),Z3195,(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6080,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1390,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3680⟩,⟨⟨Z267,Z6620,Z267,Z267⟩,(R u49 (R u1 Z1669 1) 49),(R u120 (R u84 Z2661 84) 120),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨(R u76 Z607 76),Z7544,(R u76 Z607 76),(R u76 Z607 76)⟩,Z1865,Z2978,(R (R (R (R Z4757 u8 8) u72 72) u78 78) u96 96)⟩,⟨Z1095,Z2182,Z3263,(R (R Z4867 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6272,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u60 Z1426 60),(R u113 Z2518 113),Z3764⟩,⟨⟨Z406,Z6681,Z406,Z406⟩,Z1755,(R u120 Z2771 120),Z4362⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7733,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1943,(R u60 Z3009 60),(R (R Z4807 u8 8) u72 72)⟩,⟨Z1148,Z2223,Z3355,(R (R (R Z4889 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6500,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u93 Z1493 93),(R u113 Z2550 113),Z3873⟩,⟨⟨Z505,(R (R Z6868 u44 44) u64 64),Z505,Z505⟩,Z1811,(R u120 Z2817 120),Z4486⟩,⟨⟨(R Z959 u20 20),(R Z7798 u44 44),(R Z959 u20 20),(R Z959 u20 20)⟩,Z1989,(R u60 Z3056 60),(R (R (R Z4827 u8 8) u72 72) u96 96)⟩,⟨(R u29 Z1255 29),(R u45 Z2302 45),Z3488,Z5431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6000,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1353,(R u45 Z2384 45),Z3618⟩,⟨⟨Z194,Z6580,Z194,Z194⟩,(R u29 Z1554 29),(R u113 Z2604 113),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R u79 Z555 79),(R Z7376 u64 64),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1847,(R u113 Z2921 113),Z4650⟩,⟨(R (R u84 Z1037 84) u88 88),(R u109 Z2121 109),Z3206,(R (R (R (R Z4851 u8 8) u72 72) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6148,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1404,(R u49 Z2505 49),Z3710⟩,⟨⟨Z292,(R Z6640 u44 44),Z292,Z292⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2713 113),(R (R (R Z4029 u8 8) u72 72) u112 112)⟩,⟨⟨(R u76 Z615 76),(R Z7581 u44 44),(R u76 Z615 76),(R u76 Z615 76)⟩,Z1869,Z2990,(R (R (R Z4761 u8 8) u72 72) u78 78)⟩,⟨(R u24 Z1108 24),Z2186,Z3319,(R (R (R Z4871 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6400 u64 64),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u84 (R u76 Z1453 76) 84),Z2522,Z3799⟩,⟨⟨(R u65 Z446 65),Z6692,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1760,(R u120 Z2775 120),Z4418⟩,⟨⟨(R Z906 u20 20),Z7744,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1962,Z3041,(R (R Z4813 u8 8) u72 72)⟩,⟨Z1167,Z2232,Z3382,(R (R (R Z4897 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6516,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1500,(R u113 Z2554 113),Z3878⟩,⟨⟨Z532,(R Z6994 u44 44),Z532,Z532⟩,Z1815,Z2828,Z4512⟩,⟨⟨(R u84 Z969 84),(R Z7825 u44 44),(R u84 Z969 84),(R u84 Z969 84)⟩,Z2001,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z4831 u8 8) u72 72)⟩,⟨(R u93 Z1287 93),(R u109 Z2314 109),Z3496,Z5452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6016,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1357,(R u45 Z2396 45),Z3639⟩,⟨⟨(R u65 Z227 65),Z6596,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u29 Z1568 29),(R u113 Z2614 113),(R (R (R Z4007 u8 8) u72 72) u96 96)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z7514,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z1853,(R u113 Z2934 113),Z4670⟩,⟨(R (R u84 Z1041 84) u88 88),Z2156,Z3211,(R (R (R Z4857 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6200,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1409,(R u113 Z2509 113),Z3738⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z6652 u44 44) u64 64),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,Z1712,Z2742,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z7625,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,(R u109 Z1905 109),(R Z2994 u124 124),(R (R (R Z4767 u8 8) u72 72) u78 78)⟩,⟨Z1138,Z2203,Z3331,(R (R (R Z4877 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6420,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u29 Z1483 29),(R u49 Z2526 49),Z3825⟩,⟨⟨Z478,(R Z6708 u64 64),Z478,Z478⟩,Z1765,Z2779,Z4436⟩,⟨⟨(R u84 Z923 84),(R (R Z7753 u44 44) u64 64),(R u84 Z923 84),(R u84 Z923 84)⟩,Z1972,Z3045,(R (R Z4817 u8 8) u72 72)⟩,⟨(R Z1195 u88 88),Z2239,Z3422,(R Z5106 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z6532 u64 64),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,(R u29 Z1504 29),(R u113 Z2558 113),Z3882⟩,⟨⟨(R Z536 u12 12),Z7029,(R Z536 u12 12),(R Z536 u12 12)⟩,Z1821,(R u120 Z2868 120),Z4556⟩,⟨⟨Z979,(R Z7841 u64 64),Z979,Z979⟩,Z2032,(R u109 (R u93 Z3141 93) 109),(R (R Z4837 u8 8) u72 72)⟩,⟨Z1304,(R u109 Z2319 109),Z3505,Z5531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6052,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1368,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3649⟩,⟨⟨Z247,(R Z6604 u44 44),Z247,Z247⟩,(R u93 (R u79 Z1593 79) 93),Z2626,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z7540,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,Z1858,(R u60 Z2958 60),(R (R (R Z4753 u8 8) u72 72) u78 78)⟩,⟨(R u93 Z1082 93),Z2173,Z3258,(R (R Z4861 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6252,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1413,(R u113 Z2513 113),Z3760⟩,⟨⟨(R (R Z325 u8 8) u15 15),Z6668,(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,Z1737,(R u120 Z2763 120),(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7722 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1924,(R Z2998 u124 124),(R (R (R Z4802 u8 8) u72 72) u96 96)⟩,⟨(R Z1144 u88 88),(R Z2212 u44 44),Z3341,(R (R Z4883 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6440,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u93 Z1488 93),(R u49 Z2530 49),Z3861⟩,⟨⟨Z495,Z6840,Z495,Z495⟩,Z1788,Z2807,Z4462⟩,⟨⟨Z929,Z7770,Z929,Z929⟩,Z1976,(R Z3049 u124 124),(R (R (R Z4821 u8 8) u72 72) u112 112)⟩,⟨(R Z1199 u88 88),(R u76 Z2272 76),Z3452,(R (R Z5141 u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z6548,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,(R u29 Z1508 29),(R u49 Z2579 49),(R (R (R Z3979 u8 8) u72 72) u78 78)⟩,⟨⟨(R u76 Z542 76),Z7180,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1828,(R u120 Z2877 120),Z4588⟩,⟨⟨(R u84 Z1018 84),(R Z7848 u64 64),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u120 Z2068 120),Z3158,(R (R (R Z4841 u8 8) u72 72) u103 103)⟩,⟨Z1321,(R u109 Z2325 109),Z3550,(R Z5827 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17430 ok17430)
