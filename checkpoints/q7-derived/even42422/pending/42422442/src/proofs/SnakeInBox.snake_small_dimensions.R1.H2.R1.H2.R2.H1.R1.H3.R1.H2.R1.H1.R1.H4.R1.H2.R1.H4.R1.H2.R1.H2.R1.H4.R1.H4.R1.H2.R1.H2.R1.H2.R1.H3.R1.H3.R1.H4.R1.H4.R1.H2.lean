import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s11451 : Store4 := (node (node (node (node (node (lf 90119) (lf 778315) (lf 702645109048705048) (lf 1044909888931430408)) (node (lf 1253511) (lf 7584194605) (lf 7895981168451274506268) (lf 1253511)) (node (lf 129754184655012) (lf 3375405) (lf 94564443029548) (lf 129754184655012)) (node (lf 499757) (lf 3359103) (lf 8456634422) (lf 499757))) (node (node (lf 7231862348606289805445) (lf 761885) (lf 810731499300438040) (lf 9002893903664964468772)) (node (lf 14564139161) (lf 13724904574675183108148) (lf 810733701276532764) (lf 14564139161)) (node (lf 1450156) (lf 3375425) (lf 5100797998) (lf 1450156)) (node (lf 125357547602052) (lf 83570400452632) (lf 117654187327552) (lf 125357547602052))) (node (node (lf 95118293049483) (lf 1990891) (lf 83567984427032) (lf 1062946277673500720)) (node (lf 1351843) (lf 1711438234930479196) (lf 85769423683612) (lf 1351843)) (node (lf 1098979476296204436) (lf 3424599) (lf 98960878862388) (lf 1098979476296204436)) (node (lf 5839167571) (lf 98960543318068) (lf 8456634444) (lf 5839167571))) (node (node (lf 46732801187861) (lf 7986798631) (lf 963853888912982040) (lf 46732801187861)) (node (lf 2617548809) (lf 8657969249) (lf 85770363469852) (lf 2617548809)) (node (lf 3825639449) (lf 3285391) (lf 4832362550) (lf 3825639449)) (node (lf 53332287348821) (lf 117653516124227) (lf 738665114269679624) (lf 53332287348821)))) (node (node (node (lf 1335429) (lf 1810643) (lf 702645111196188696) (lf 747674512547692556)) (node (lf 117657945915526) (lf 15906717868) (lf 85765531222044) (lf 117657945915526)) (node (lf 11142328842871013457958) (lf 3359023) (lf 963864884700430380) (lf 11142328842871013457958)) (node (lf 581699) (lf 3473791) (lf 6443040832) (lf 581699))) (node (node (lf 13355786375) (lf 8523604055) (lf 83567984361496) (lf 9002983975657512042532)) (node (lf 1286173) (lf 65427854778423) (lf 85766739247132) (lf 1286173)) (node (lf 64324987412517) (lf 3547567) (lf 7516717102) (lf 64324987412517)) (node (lf 40136939708425) (lf 85766739353628) (lf 8456503360) (lf 40136939708425))) (node (node (lf 95118293049477) (lf 8929278100447367282850) (lf 83571339870232) (lf 891813889879621688)) (node (lf 3557072901) (lf 1711431637323710524) (lf 85770363273244) (lf 3557072901)) (node (lf 11437512781245968695334) (lf 3440987) (lf 98962489475124) (lf 11437512781245968695334)) (node (lf 102762089264516544363790356) (lf 116553870237750) (lf 117655261151318) (lf 102762089264516544363790356))) (node (node (lf 86321931657349) (lf 15638257831) (lf 954846691403137048) (lf 86321931657349)) (node (lf 7046750217) (lf 3187075) (lf 94564442816556) (lf 7046750217)) (node (lf 499763) (lf 3482023) (lf 6442975286) (lf 499763)) (node (lf 48934106505241) (lf 963886874261880899) (lf 792708309798223880) (lf 48934106505241)))) (node (node (node (lf 9463472261) (lf 6510321741) (lf 774702703086764056) (lf 747678910594203668)) (node (lf 5972893717) (lf 69826572574767) (lf 954848888547033116) (lf 5972893717)) (node (lf 62125695688749) (lf 3359031) (lf 94566456492076) (lf 62125695688749)) (node (lf 1630403) (lf 774702703288090648) (lf 117653516156992) (lf 1630403))) (node (node (lf 4899151881) (lf 106994141370981130044981282) (lf 83570400280600) (lf 828753599491670054)) (node (lf 120956816359564) (lf 16577798361) (lf 85768349859868) (lf 120956816359564)) (node (lf 101716973625493) (lf 3457357) (lf 6443073582) (lf 101716973625493)) (node (lf 5167996939) (lf 94568939257900) (lf 7516979272) (lf 5167996939))) (node (node (lf 1450125) (lf 6778560549) (lf 963853888912883736) (lf 1044936277210497080)) (node (lf 1026919682161262724) (lf 1720445434923434078) (lf 85770363306012) (lf 1026919682161262724)) (node (lf 35737953558581) (lf 3408225) (lf 98963563282484) (lf 35737953558581)) (node (lf 9003002018649834291348) (lf 5100822592) (lf 891820483057057819) (lf 9003002018649834291348))) (node (node (lf 117108257235077) (lf 15503777959) (lf 963853891597418520) (lf 117108257235077)) (node (lf 7046897673) (lf 3514795) (lf 94564442882092) (lf 7046897673)) (node (lf 4362575925) (lf 3187075) (lf 8456306742) (lf 4362575925)) (node (lf 53332287234073) (lf 117654187327555) (lf 828737106817253384) (lf 53332287234073)))) (node (node (node (lf 13221601413) (lf 761941) (lf 7895981166252251250712) (lf 792723702961012772)) (node (lf 10268876937) (lf 7986913395) (lf 810733699129049116) (lf 10268876937)) (node (lf 4362477613) (lf 3391803) (lf 6442893358) (lf 4362477613)) (node (lf 97926681079912863791333380) (lf 83567984533528) (lf 963886874261880896) (lf 97926681079912863791333380))) (node (node (lf 1155085) (lf 1925351) (lf 810731503327019032) (lf 9002983976757023670310)) (node (lf 6509797401) (lf 135256306680024) (lf 85767007764508) (lf 6509797401)) (node (lf 101167217803412) (lf 3424597) (lf 8456503342) (lf 101167217803412)) (node (lf 12249124504285601153092) (lf 94568939651116) (lf 117655261069388) (lf 12249124504285601153092))) (node (node (lf 1220755) (lf 15906676901) (lf 83569326751768) (lf 1062957272789778500)) (node (lf 15436406946) (lf 8658083905) (lf 963856088607408156) (lf 15436406946)) (node (lf 35737953558553) (lf 3514795) (lf 963869282746941492) (lf 35737953558553)) (node (lf 12618104422856315822162) (lf 6442999872) (lf 6789068426640514777096) (lf 12618104422856315822162))) (node (node (lf 117110136348821) (lf 15906726091) (lf 774704900902060060) (lf 117110136348821)) (node (lf 90673421238057828838834188) (lf 3391773) (lf 963864884029161516) (lf 90673421238057828838834188)) (node (lf 4094074925) (lf 3441021) (lf 116555749425206) (lf 4094074925)) (node (lf 14564368537) (lf 8456503363) (lf 891787501600555016) (lf 14564368537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 778267) (lf 702645109585575960) (lf 1062924287440945160)) (node (lf 1761433) (lf 62129722466349) (lf 774704904257503260) (lf 1761433)) (node (lf 1062946280693858444) (lf 3391789) (lf 963864884029259820) (lf 1062946280693858444)) (node (lf 499741) (lf 3383707) (lf 5100863552) (lf 499741))) (node (node (lf 1105927) (lf 14832803997) (lf 83566507966488) (lf 882795695508586532)) (node (lf 972878684850651272) (lf 16443416757) (lf 810733702350274588) (lf 972878684850651272)) (node (lf 3691421747) (lf 3408193) (lf 116553870213166) (lf 3691421747)) (node (lf 1026937276495052932) (lf 83571339976728) (lf 117655261069376) (lf 1026937276495052932))) (node (node (lf 10537246853) (lf 1925315) (lf 963853888912801816) (lf 8707746009480191049784)) (node (lf 1368227) (lf 1711438234930479164) (lf 85770363207708) (lf 1368227)) (node (lf 65424767508519) (lf 3490135) (lf 98961147297844) (lf 65424767508519)) (node (lf 1744981) (lf 963869282075697204) (lf 963886874932985940) (lf 1744981))) (node (node (lf 86321931657363) (lf 16040927463) (lf 83569326784536) (lf 86321931657363)) (node (lf 7046750245) (lf 8657969217) (lf 85770363600924) (lf 7046750245)) (node (lf 4362543129) (lf 3375473) (lf 5100798006) (lf 4362543129)) (node (lf 48934106603545) (lf 116553870311491) (lf 8707610875103090622472) (lf 48934106603545)))) (node (node (node (lf 1204359) (lf 1810635) (lf 702645112269930520) (lf 792710508821479436)) (node (lf 1253401) (lf 15906668716) (lf 85766202310684) (lf 1253401)) (node (lf 1450033) (lf 3457327) (lf 963864885774172204) (lf 1450033)) (node (lf 614467) (lf 3506559) (lf 7516782656) (lf 614467))) (node (node (lf 1368199) (lf 6510338137) (lf 954846689523777560) (lf 972867688056160292)) (node (lf 1946329101) (lf 13798700558169410289718) (lf 85767007682588) (lf 1946329101)) (node (lf 64325255864357) (lf 3178821) (lf 8456241198) (lf 64325255864357)) (node (lf 48933166948361) (lf 963856087936163868) (lf 8456634432) (lf 48933166948361))) (node (node (lf 148437156880394) (lf 1876069) (lf 83567716073496) (lf 8707836081472738623544)) (node (lf 88255274414894044026257412) (lf 14093889002893308969054) (lf 954848888547278876) (lf 88255274414894044026257412)) (node (lf 1396180759429439538) (lf 3490139) (lf 98963563216948) (lf 1396180759429439538)) (node (lf 102762974726248130400632852) (lf 6442999862) (lf 8456634464) (lf 102762974726248130400632852))) (node (node (lf 99516339658901) (lf 16577847527) (lf 954846692342661144) (lf 99516339658901)) (node (lf 3825508361) (lf 3293443) (lf 810742495222071340) (lf 3825508361)) (node (lf 499739) (lf 3178869) (lf 7516717110) (lf 499739)) (node (lf 53332287332425) (lf 116554675683395) (lf 7969822176946659196936) (lf 53332287332425)))) (node (node (node (lf 10000343173) (lf 794717) (lf 774702703623634968) (lf 792714906867990548)) (node (lf 3825410057) (lf 16040935654) (lf 963856087935991836) (lf 3825410057)) (node (lf 4362477615) (lf 3424567) (lf 98960341893166) (lf 4362477615)) (node (lf 1663171) (lf 83567380447256) (lf 6443073600) (lf 1663171))) (node (node (lf 10268778629) (lf 1892581) (lf 83571339804696) (lf 882796795020214310)) (node (lf 14765236372) (lf 16577798329) (lf 85769423601692) (lf 14765236372)) (node (lf 134702591025317) (lf 3490125) (lf 963886874261880878) (lf 134702591025317)) (node (lf 1663115) (lf 94562496806956) (lf 8456503368) (lf 1663115))) (node (node (lf 1450121) (lf 15906709733) (lf 83569326686232) (lf 9003074058645175894072)) (node (lf 3691372583) (lf 1720444884563640414) (lf 7896161312436369653788) (lf 3691372583)) (node (lf 3825655861) (lf 3440993) (lf 98962489573428) (lf 3825655861)) (node (lf 1761367) (lf 116553870237760) (lf 972885277557686299) (lf 1761367))) (node (node (lf 117110136316053) (lf 7584161865) (lf 83570400690200) (lf 117110136316053)) (node (lf 3154485291) (lf 3547567) (lf 94565516623916) (lf 3154485291)) (node (lf 4362575917) (lf 3375485) (lf 117653516156982) (lf 4362575917)) (node (lf 12691792317210438565960) (lf 117656200593475) (lf 8707745983091911983112) (lf 12691792317210438565960)))) (node (node (node (lf 11074183301) (lf 6241820701) (lf 774702705234247704) (lf 8707691955289546227748)) (node (lf 14563877013) (lf 7852679253) (lf 810733699934355484) (lf 14563877013)) (node (lf 7583703085) (lf 3440955) (lf 7516635182) (lf 7583703085)) (node (lf 97926681115941660810297348) (lf 954846689523949592) (lf 116554675683392) (lf 97926681115941660810297348))) (node (node (lf 42334217805837) (lf 1990887) (lf 810731504266543128) (lf 972868787567788070)) (node (lf 6510092317) (lf 135256306548920) (lf 954848888547180572) (lf 6510092317)) (node (lf 134152768102564) (lf 3539285) (lf 98960878780468) (lf 134152768102564)) (node (lf 12249124504285601153036) (lf 94565516730412) (lf 117656200593484) (lf 12249124504285601153036))) (node (node (lf 1220629) (lf 16443547845) (lf 83570400493592) (lf 1062958372301406278)) (node (lf 126455045701766) (lf 70927023743073) (lf 963856089681149980) (lf 126455045701766)) (node (lf 3825655833) (lf 3539297) (lf 98963563479092) (lf 3825655833)) (node (lf 12618104422856248672326) (lf 10939662400) (lf 7969660047360073564168) (lf 12618104422856248672326))) (node (node (lf 7822122132367603810436) (lf 1941613) (lf 774704901438930972) (lf 7822122132367603810436)) (node (lf 97318390243469) (lf 3490077) (lf 94564442964012) (lf 97318390243469)) (node (lf 4094074909) (lf 3473789) (lf 117654187327542) (lf 4094074909)) (node (lf 119311374647448) (lf 6346382606463792283672) (lf 8707836055084459556872) (lf 119311374647448))))) (node (node (node (node (lf 1106053) (lf 680011) (lf 702645109854011416) (lf 1098953084459974664)) (node (lf 1761427) (lf 7315497005) (lf 774704906270769180) (lf 1761427)) (node (lf 129754184654988) (lf 3457325) (lf 94564443062316) (lf 129754184654988)) (node (lf 11806492703664571351088) (lf 3408255) (lf 116553870278720) (lf 11806492703664571351088))) (node (node (lf 1122439) (lf 6510338135) (lf 83567179055128) (lf 891802894763343908)) (node (lf 237595) (lf 2023543) (lf 810733703289798684) (lf 237595)) (node (lf 1482805) (lf 3506497) (lf 117653516058670) (lf 1482805)) (node (lf 1035945575395639430) (lf 85766403702812) (lf 117656200593472) (lf 1035945575395639430))) (node (node (lf 11610988677) (lf 1925283) (lf 83569326604312) (lf 9002893914660080746552)) (node (lf 1351717) (lf 1711438234930348092) (lf 85768350007324) (lf 1351717)) (node (lf 65424633258023) (lf 3277145) (lf 954862082686713908) (lf 65424633258023)) (node (lf 64327403610181) (lf 98962489499700) (lf 963886876946251860) (lf 64327403610181))) (node (node (lf 117108257235091) (lf 16577798375) (lf 83570400526360) (lf 117108257235091)) (node (lf 3825524745) (lf 8657838145) (lf 94561624244268) (lf 3825524745)) (node (lf 12416622745) (lf 3408241) (lf 116553870213174) (lf 12416622745)) (node (lf 53332287348809) (lf 117653516156995) (lf 9002758780282980319240) (lf 53332287348809)))) (node (node (node (lf 7158066364012550996100) (lf 1810525) (lf 702645113209454616) (lf 9002839847275296391180)) (node (lf 1677893641) (lf 1957999) (lf 85766739181596) (lf 1677893641)) (node (lf 3288719405) (lf 3424565) (lf 963864886713696300) (lf 3288719405)) (node (lf 680003) (lf 3539327) (lf 8456306752) (lf 680003))) (node (node (lf 1630343) (lf 8657838169) (lf 963853888912736280) (lf 1044925282094219300)) (node (lf 85837127663780156267462668) (lf 135805928259798) (lf 954848888547098652) (lf 85837127663780156267462668)) (node (lf 93091568025198314593337380) (lf 3260741) (lf 6443040814) (lf 93091568025198314593337380)) (node (lf 57729259970569) (lf 85768349966364) (lf 6443073608) (lf 57729259970569))) (node (node (lf 148437156880390) (lf 7852564549) (lf 83567984508952) (lf 9002983986652628320312)) (node (lf 99517413499013) (lf 1720445434923499630) (lf 963856087936237596) (lf 99517413499013)) (node (lf 1396180759429439526) (lf 3318163) (lf 98964502741044) (lf 1396180759429439526)) (node (lf 102762974726246480931749908) (lf 10939662390) (lf 972852292208517128) (lf 102762974726246480931749908))) (node (node (lf 117108525703317) (lf 16577781959) (lf 963853889584152600) (lf 117108525703317)) (node (lf 7046897701) (lf 3449251) (lf 94562295398444) (lf 7046897701)) (node (lf 417835) (lf 3162487) (lf 8456241206) (lf 417835)) (node (lf 53332287332377) (lf 116555749425219) (lf 8707691939896383438856) (lf 53332287332377)))) (node (node (node (lf 11074084997) (lf 6510321693) (lf 774702703892070424) (lf 7969822183543728963604)) (node (lf 5972893705) (lf 13577380161132323242032) (lf 85768349794332) (lf 5972893705)) (node (lf 7583703087) (lf 3506487) (lf 98962489376814) (lf 7583703087)) (node (lf 55531042086981) (lf 83567380529176) (lf 7516815424) (lf 55531042086981))) (node (node (lf 83572078723204) (lf 1925349) (lf 810731500105793560) (lf 891803994274971686)) (node (lf 14765236364) (lf 16443449529) (lf 85770363125788) (lf 14765236364)) (node (lf 134702591025301) (lf 3375445) (lf 117656200593454) (lf 134702591025301)) (node (lf 15772246155) (lf 963864884029186092) (lf 116554675683404) (lf 15772246155))) (node (node (lf 11812307080) (lf 15638241477) (lf 83570400428056) (lf 1062950675720011832)) (node (lf 6912663591) (lf 8658083953) (lf 954848889352650780) (lf 6912663591)) (node (lf 31339772813337) (lf 3473761) (lf 98963563315252) (lf 31339772813337)) (node (lf 103367511432038939215151174) (lf 117653516083264) (lf 972886377069330459) (lf 103367511432038939215151174))) (node (node (lf 99516339626117) (lf 15638249700) (lf 83571340214296) (lf 99516339626117)) (node (lf 90673421238059478307651620) (lf 3162383) (lf 94566456148012) (lf 90673421238059478307651620)) (node (lf 4362575901) (lf 3391869) (lf 6443073590) (lf 4362575901)) (node (lf 12691760790363645214744) (lf 10939662432) (lf 9002893888271801679880) (lf 12691760790363645214744)))) (node (node (node (lf 13221666949) (lf 761933) (lf 774702706307989528) (lf 828752499980042276)) (node (lf 12416393353) (lf 7852679221) (lf 7822230220953321111580) (lf 12416393353)) (node (lf 62126769446957) (lf 3506491) (lf 8456159278) (lf 62126769446957)) (node (lf 125358554259650) (lf 963853888912908312) (lf 116555749425216) (lf 125358554259650))) (node (node (lf 10537246859) (lf 1892547) (lf 83567179120664) (lf 1044926381605847078)) (node (lf 6510092313) (lf 134155989614776) (lf 963856087936139292) (lf 6510092313)) (node (lf 134152768102548) (lf 3359063) (lf 98962489393204) (lf 134152768102548)) (node (lf 100344827939107644646129676) (lf 4496818222) (lf 7516979276) (lf 100344827939107644646129676))) (node (node (lf 29139004497941) (lf 16443547813) (lf 83571340017688) (lf 1062968267906056280)) (node (lf 126455045701766) (lf 70927023743041) (lf 963856090620674076) (lf 126455045701766)) (node (lf 4362543157) (lf 3162467) (lf 98964503003188) (lf 4362543157)) (node (lf 14564384967) (lf 8456241187) (lf 8707601867903835865096) (lf 14564384967))) (node (node (lf 7822230218758660702340) (lf 7584194667) (lf 774704902915325980) (lf 7822230218758660702340)) (node (lf 130304007577765) (lf 3522845) (lf 94565516705836) (lf 130304007577765)) (node (lf 499765) (lf 3506557) (lf 7516979254) (lf 499765)) (node (lf 778333) (lf 702645107840745496) (lf 9002983960264349253640) (lf 778333))))) (node (node (node (node (lf 1204357) (lf 12765570287955020955674) (lf 7895909108658213191704) (lf 1107960283714732040)) (node (lf 1761415) (lf 15906717924) (lf 810733698323693596) (lf 1761415)) (node (lf 129753983254668) (lf 3506477) (lf 94565516804140) (lf 129753983254668)) (node (lf 565315) (lf 3441023) (lf 117653516124224) (lf 565315))) (node (node (lf 11208302727) (lf 8523620447) (lf 83567715926040) (lf 8707836070477622345764)) (node (lf 221203) (lf 69826975031351) (lf 85766202376220) (lf 221203)) (node (lf 29140480991253) (lf 3522881) (lf 6442975278) (lf 29140480991253)) (node (lf 48933166964805) (lf 85766403784732) (lf 7516979264) (lf 48933166964805))) (node (node (lf 11611119757) (lf 1990819) (lf 83570400346136) (lf 882806690624864312)) (node (lf 3557138469) (lf 1711438234393477180) (lf 85769423749148) (lf 3557138469)) (node (lf 1396146674501828646) (lf 3391835) (lf 963869282075672628) (lf 1396146674501828646)) (node (lf 102762974726248130400632900) (lf 4496818230) (lf 116555749523540) (lf 102762974726248130400632900))) (node (node (lf 99516339626131) (lf 15638257863) (lf 83571340050456) (lf 99516339626131)) (node (lf 7046897703) (lf 70926084087873) (lf 963864884029014060) (lf 7046897703)) (node (lf 12416614552) (lf 3457393) (lf 117653516058678) (lf 12416614552)) (node (lf 53332287348761) (lf 6443073603) (lf 747672313524437000) (lf 53332287348761)))) (node (node (node (lf 4630814725) (lf 6510321749) (lf 774702702415675416) (lf 828739305840508940)) (node (lf 3825410069) (lf 69826572574823) (lf 85767007617052) (lf 3825410069)) (node (lf 35737416622125) (lf 3522869) (lf 94565516967980) (lf 35737416622125)) (node (lf 1614019) (lf 702645109250031640) (lf 116553870311488) (lf 1614019))) (node (node (lf 13356032135) (lf 12987084341976450695256) (lf 83569326538776) (lf 792724802472640550)) (node (lf 10537304204) (lf 16577896681) (lf 963856087936057372) (lf 10537304204)) (node (lf 93091568025198314593337364) (lf 3293509) (lf 117653516156974) (lf 93091568025198314593337364)) (node (lf 7181279307) (lf 85770363232284) (lf 116555749425224) (lf 7181279307))) (node (node (lf 1155209) (lf 7852564517) (lf 954846689523925016) (lf 972878683172438072)) (node (lf 1026915284114751620) (lf 1720445434923499614) (lf 85768350040092) (lf 1026915284114751620)) (node (lf 1515577) (lf 3375457) (lf 98962489540660) (lf 1515577)) (node (lf 9002984002601856041108) (lf 4832387136) (lf 972878680487821339) (lf 9002984002601856041108))) (node (node (lf 99516071190661) (lf 16577781927) (lf 963853890657894424) (lf 99516071190661)) (node (lf 7046733833) (lf 3482023) (lf 963864884029079596) (lf 7046733833)) (node (lf 1414163271698956314) (lf 3449251) (lf 6443040822) (lf 1414163271698956314)) (node (lf 48933972287513) (lf 116556688949315) (lf 9002839845076273135624) (lf 48933972287513)))) (node (node (node (lf 13221568645) (lf 6241820749) (lf 7822194189957278826520) (lf 747687706687225892)) (node (lf 5973155865) (lf 13577380161132188991536) (lf 85770363060252) (lf 5973155865)) (node (lf 62126769446959) (lf 3359035) (lf 4295409710) (lf 62126769446959)) (node (lf 46734412128261) (lf 83567716098072) (lf 8456339520) (lf 46734412128261))) (node (node (lf 13557137547) (lf 1876131) (lf 810731500911099928) (lf 8707836071577133973542)) (node (lf 4362313753) (lf 15638143161) (lf 85766739329052) (lf 4362313753)) (node (lf 134702322458773) (lf 3391829) (lf 7516979246) (lf 134702322458773)) (node (lf 59928551661581) (lf 94564442988588) (lf 117654187327564) (lf 59928551661581))) (node (node (lf 10109185075051814354963) (lf 15638241445) (lf 83571339952152) (lf 1098979472739041336)) (node (lf 11208507526) (lf 8658083937) (lf 954848891365916700) (lf 11208507526)) (node (lf 4362543159) (lf 3490145) (lf 954862084565925940) (lf 4362543159)) (node (lf 12617996333166656897094) (lf 10939531328) (lf 74775380738056) (lf 12617996333166656897094))) (node (node (lf 117108525670533) (lf 16040960235) (lf 83571340345368) (lf 117108525670533)) (node (lf 90673421238059478307651596) (lf 3391763) (lf 954857684640202796) (lf 90673421238059478307651596)) (node (lf 532541) (lf 3416479) (lf 8456339510) (lf 532541)) (node (lf 14564384981) (lf 13087146080) (lf 882780302345797640) (lf 14564384981)))) (node (node (node (lf 13221798021) (lf 6241755165) (lf 774702707247513624) (lf 8707745998485074772004)) (node (lf 14563877001) (lf 7852433461) (lf 7896017197248293535772) (lf 14563877001)) (node (lf 7583834161) (lf 3522875) (lf 4832362542) (lf 7583834161)) (node (lf 116561454579844) (lf 83569326710808) (lf 116556688949312) (lf 116561454579844))) (node (node (lf 11610988683) (lf 1892515) (lf 83567715991576) (lf 828759097049808944)) (node (lf 303139) (lf 8658002029) (lf 85768349941788) (lf 303139)) (node (lf 134152566636692) (lf 3408215) (lf 98963563135028) (lf 134152566636692)) (node (lf 15973564614) (lf 6442999854) (lf 8456503372) (lf 15973564614))) (node (node (lf 46732801155093) (lf 15369543845) (lf 954846689524023320) (lf 1062977063999078504)) (node (lf 3825524773) (lf 70927023611969) (lf 85769423945756) (lf 3825524773)) (node (lf 35737953542169) (lf 3309923) (lf 98964503134260) (lf 35737953542169)) (node (lf 16577650887) (lf 8456265792) (lf 9002749773083725561864) (lf 16577650887))) (node (node (lf 1253523) (lf 7584194637) (lf 7822194192156302082076) (lf 1253523)) (node (lf 96768634421388) (lf 3309861) (lf 94566456229932) (lf 96768634421388)) (node (lf 4094009373) (lf 3539325) (lf 8456503350) (lf 4094009373)) (node (lf 761883) (lf 702645108377616408) (lf 972852294893371400) (lf 761883))))))
set_option maxRecDepth 524288 in
private def p11451 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x37c32445e38c4603ac32345dd8bba17b406f826f0bc51a8e327862901d617ea314c629057e18aa327c64f057e193231cc63b057e18e22fec62701d6192a03dc00b00f517ee2fd85ff057e17f2312c625034e188a18fc12301a1097e0a88184834703cc18f836c81b30b1414f81a281af036406b823304bd19ee109867a8d431a842c281ed08951a860f881eb089d1a7e03780cd027105060b28140803f007c0c7469d864606120d2c23303490406060810081f703ec09b80ae8d370844107858e803300640c746998d32113c0f385988d3307b40f084508d2f0854108820f0995007e00f8696803301d400c80ae826704c40994697803a04fa099c1a10266073a0eac22503a91a1611183328ce70b541b6406583f20194051438186da19cc1804129824604a21a3c6850b4d0b4e024806980d202ba10dc1570afd052615382d3070205220bdc17b04360d1a1a6c0af053e016c1a6435d86ba0d2233ec17702a219c4162434b81e60d2a097c171025d0c0e0bb82c6833f0204006412981e605e40cf40f58606067c09480f4827b04f413f867c827b04f4287405f853e086402f834c85a708a4169416f84660a4a096c12d02dd19860e081c886970a44114834a81a30a9c3308348802b03fc12c801501a11a5607786508d271a4c29e815d0ad11a4e0a981570a9109e613c81be80f7001403d40cf819e005409c42ad855a15a40ad8452827b0a142de40cf827204f406740f9860a03e2169c2a705a5097619781d4827b04e412e813c861300b40444145861205122f4c5e90c5e038430c4011819a0042348c041006d1a3e03a8049015d1a361b9866306911a2e10581be87ef0fdc2f34689870a0d22343c6310bce03ac30b468584fe164a0a6c3130299004600880fe8d07009c06e46818a62034c2ba467f84520db2337c1e30cdd0fde2f080e30c0109261718248855b058c0ab844482830a8c039814084d709ac1564145828a042204ec08101390fd60338075001909261fa83f7049119f614085048cf7087411084ce8cf3009c06b430184fe0c0233bc073039d0b7616e8676814f089433c4057814e015a128c00f04a10b1610c82c48167088c059404b803e012a1a4c2290691080e02382fc828b198c16882cd04060514138467983c219ba33bc291022e0d5a04cc02500b20264044466d8442060c163419984a609d2065c0cb033119a6042808700190dfe11380a5042a09b21bcc225044e1692134c06d04d10d86108835f06c10c361c382ce8347068c1bc412d861a04b217ec06b015d0b2613f8356848305fc10b829f05fa0dfc164423b84760902180c21d058d0806138830101e9049e09380ac837706ec100822e81ef03cc08880f685930a1410e82c8839708741b041a38346072a1c1c1b3006d0dde1ac838a858b05f414f82c483b30cbc0ec437185220d121b4c04506d10dbe0ae811f03090db614882d086d300fc0064337830a19a41634315862a052a0dcc33703710d360be834d05890526069814886cf011c057436385220d5a1afc37d06b30c6c117435786c60b421a5c2a702460d2a1a6c367025d02ce03c80b285d70bac1c541c78346071a1a5c31f05a50d2615382ce842f05e410b803b068f0184056432f865e0e2a19bc31906f90cce02380b484bf0014068425184a20662015c02b01ad01360d182068097097c0674001809a0004025423984720a1a198c05901110ca601e800c863b0604336426384c609d2056c0a501590bf619482fc85d70d64175431b86b20d5a18cc3590665000e1a6800286230da4198430d86de0c32136c37704d9067e1bb819e80af0ddc02b42f787060c42118c35f0461081e1a4820685d70d2c103426d868e081a0b7c31b02dd067e18c816e80af0bdc02b400385d6000a06cc0c301b1034606080d0819f0304067418f831e067a0d2c191034906760c7819c83bf09b40ef43178056036a0d0c18f0341027603f800c806b009404e803485eb081c0b782f506950bee17d816f05eb0d6418e426f818609bc06c428b86ee0cda133c02d04cd077e0c8802d03be0692144c37105e909c61c1831702dd0826061827083a3026401a41cf839e08240e84269844602c2133c26704d109361b8836c84830904149419b830e09340e2819a802f064400b4271805e09c211ac28b046a0a22182c37b06d20c1233ac233046a0a4a332c05900f90c7e1c6816f06520c7a330c14b07030e1c189c36f06250ce60e382ff86f2068e1b78338802f005c0d140cb817e0bfc06542c382ee0b0a0ccc18703310d860c08285058d0d1610e827f0cc90d0e1a185a905aa169a1a1c2e306830b642e540dd81860372134c1910681036e061826901b5035e06180d68343097c00f81a0868307740d2407186c20d12032c06500e20032187c2230cc10bce179830e84e309c406e433d87060cf2181c37706050cbe1ac834285db0bb41a0431586860d6418a42ff865e0d3417f436386c60a521b3c30d06de0de21b1c38107060d8a177c2ef06cd19ae0bf866a8ce7198c1b942f986ee0be2338c669030919be0e081d886cb0d9414b466d850203da335c22105020b1a334c3750645199e03580b286bb0e340c2832785e60c9a174c2e906ba08c2185c36906150c261c183088ccb0a54163836586ca0dd61bb83748cc70e0c1c042f185e20bea330c06d0165) (ReplayFast.packedGroup 6 0x10c01e809c8337061c0c58285037a0c441bd81cb03360b941ef411b87d6046c1e241c3843207ca08dc187031a062c10c829f0235005e00b839f03860e8c16b810083870e8c1538392834b0d3c1174101844a06340c481d505da0c3200cc2d707dd005e00c8017017a0b5c1ef4019802e06240c6822503ae0bb41a98225042608ba00bc017075a0fac00c83f8811b08741f3402984520a9c0e3815502460c5200cc3e7045206340c48685076e0f6416c81cb06e60cf40eb4017846e005c1d68029043200641e281f305b20f62014c23703a6070c014822904320402014c1870051005e11b81c303a6061c11f8017005307ec2e94017846e08fc0e181d3031207ec2ea80170b9a083c0c3818d031202340e7813a802f00a40d28016847f083c1148100846f0fe405e83de840f08640e441b9830e062c10e81b9039504060c68189020107ce0c3818d058a0a7c19c41db830e062c0ed41df831a062c11482eb0691076e0bb821d04fe0b8c0dc83008203040419f81d683a30dec18881bc839f0cfc14581c8838f06340c482a703b5067e13f866c8237071c10341018316063413640e184ee09e2004c009039d01960048064818700240f940c18012067a04ec009013900d600481de805f00240e8400d801a0026004802f0202046c1ed402f80120464080400981c208dc0618009018200bc01a85e8846f09d4070c245047e08dc123826904920f5a027c04f0c62187407085f084eb014c11b823f0182030c13a80e881bf037c31e40e38ca218c4071861c82df18ec31580e10bfd03a60b783f70c2e03a4316426985ca0b841ed426584260d7c16242578576003c15e4255800e0014044413b83c204ea128c155063d069e16d81a68283057425940e585c2039207ac17901e904ae0bc834a803302cc00c404b8282012c095410184a2042c08042518762047c1dc4101848a08dc080412f82a2048c097424b85ae0d22121c13f056a04e202fc12300bd025e11382d0812b03cc1488144805f030c0608619005e18fa049c0d3028d024617d8216811f023c0488095012e1762047c0930bd6023c2ed40938126023430a4101850e040211ec12b034205020fcc21904d905762be856b05ca146c11e856b0226092c29f8171048605742238185064609a41ba81f8849715f411e82fd088e02f42b542438ad602f42be423d8afa15ac1e680bd088e010c01e809c83f30b142bc41f5821e061209dc1c1044a075a032c13b00c907ce09d83f4833f04ec0cf409d827602720efc13b0cd1074609d8368801b04ec00640d98382086406c41cf8276010c19441938d32166c2d081e308a506460b8836e827704ec0c88193037d07161bb836c834f089c1b6419b85ae072a0b7c3f701c203bc31e40f181e203b42f0413b848608f4149412b854607e433b410384e60a5a05fc227017d03960c0828104260b1a06ac27702de0a1a065c11506c502fe16f82ce80e3009400981d0809f1a1c07280df0bc100be06f862e801f003c1328274801f003c12a825304ae0acc1578265056202fc0278071019606ac0d385dd0bbe037c06a86870bf200bc06e40d5857e00ac2f240cb8d4617f42fd404f817e094c12b82af04ca0ac402786830bea189c06f8636809f02fc12a8257009e032c31180df04de18ca065c04f001e095412b82b304ca069c34181df0c49013e02782e1068502fe02780cb05c602fa065c00f05620abc15982530c1a095431081a703be192205fc04f05c20b542d4400f809e0954129825704960acc157813b01960b8c05f800f02ae14ea05fc2af0566095c1298255009e04ec065817705c6092c152815d01aa188432b86550c3a061c14e827f04fa02fc1b7825106420cac33182e9051e0b3206ac04f055e0acc12b825304aa04ec06582e30496057431086570caa18740c3829d04fe09f405f825106560ba4137863101aa15c2065c0cb0a8215840a9865504fe160a065c2d50b1903261c283750cd9003e31086550c3a09fc140800f019501c62f1861f01d617ca027c2af0566095c09d82b1055e0954027854b019204ac08180708257073c0b1843900da128c05d855a82070ac41578255009e15442a582b304a618343078341035619542fb85548193013c2a582b1055e0acc12982550aae040c064860d038a183a081c04f0a9601c4064c1570a7d01c6027855104aa094c15982af056217bc2aa404f85620abc159825704a60954027858b02ba01c42d7829f019101c60ae80710193040c32b407183860574306812b09fa0afc30e80c903360cb4038845b03e602f40fa445b839e16c40f3845b00da02ec26344fd82ba1954081c2e50b61013e15882af0566095c12982550a0e170409585950c52183430d81ab018e17b427e804f02051656159825704a6095415882af025618a430681ab0bee1652095c60f0256188c15f861e8b831704314c1530ad517062f785948a0f0ac415782b304a609540ae85070bde195c16c85c08a0f0ac415782b304a6095c12a815d0c1a0d0432386550c3a06ac2fb80c70be2013c283810380a6040a1a0c2e506811886322860f8c8e0afc321460d8c9e192a2fbc2bf036e17c4027860e8bdf194c3268645035606dc2f7804f0c19157e16f855e8beb18a406f86388bc7178c15f85f50c4203ac32245e38bc617da2efc5e1057e177a312c6250c6a)) (q (ReplayFast.packedGroup 6 0x2e634681ca816b060c1148018815f02bc05a8454815f045c0888410803b114c239842f08c611d4148801c8127108c153842c811b0ffc153840680fb000c03e80bd0b2d01f6113800300360b5c05e80b90b2212e42b1834904a20a9c1c3854305da02cc337858e8047008c1a44003829a000a02dc1cb08f1000e05e800280af056c0494023854e0762001c01b030e01f41bc85a50b56079c001836109fd000e1bc85a50ada0844117835106ea0a2c1a7833d07ba011c342808d015e167c10281af036209fc18082c100b60cc405381c902d20a6c01182a900ae000a046c3750d0a167c18081c1011901f60c382110036089c0ae807d03ce08bc1a78663034e0d2428b407d8a4a089c10881a705220e241c582ef063601f411784f90d0a064a0aec15d0b460d241538251070e152c17680b30cde16720c3c1870172130a0c3c18703ce089410880b9045e0d3c3318349094d061e00d80b9097905ae04c805481ef05ac18380f682d7084418d83190375055611383770595006616a8380800f001c00c40f585c603d20a6c0b1068504ee22580b9096d03d613f83028007065c0ca800281db056406540b5821e1072048c0f3012101f614180ec803702d405e813b003610a42118211007a03d40218085010e1084215800902a2048c1a6401b827602d405e80bb007a010c042808700120e0c05780350036004c02a810b00fa0534113817702aa0b741c0827b0502041c20a415588d210e433e8140829b112421d867d08d504ee05a80bd017610141fe840d044e0b7c0bb8381081504be0ab80ca823705cc0fa40cb82ee046a05ac13b010a021c05880cb007a010c0048213070602d405780350026006c350812f044e08bc1a7866305a20a3434581dd041205ba097c12f0ad9032e09d80b10172130c25c848b044e130413f80ca8277115c11382d7027600f40218435089e1a84132413b889a109422b82d7044e10040c1838108a9010e1118189008602d201ec1f7008600f2048c17f014a048c048412f8b3e017c2a640ed82220a52024c0490169039e009803481c703c430040d7820a035c14340df81c6037c07380ed0c2d037e06f862c820308cc11c40f585ae10ca06bc10504b203fa020c00d008200da058c2e505ae0b842d5401f833a096c00f408d82d607e2024c20b006d0106020804880fb0b5c170847680bf055402f40698d1e01a401a400b8016001403e407988e207b42e240498092003203bc14d070d005e182831c8007000c00b4075895e054c24f406d8926034c2574017802e08c2001c017000501ae1ba8303058607fc07a406983661a42026c22705c20b22014c63101ae187200ec17705c6045c1a24019801201a200bc017003202e405d818d03160e541ef822706fe0cfc04183d5038e0f1a00cc01707b2006405b839e80330f9c00b83f9014a087c02680830796077c1f8401780320eb403680af00320f641d6806d00520fac00b805b016a0fe4105801d078a01ac03a839f03c607cc1f8401d84320b6400e406d80320f9c00c83ad007200a41f5806d008e0eda036c219030e062c14281bd06220dec0e5804d809a0f62014c019075a088c01483d901620f9c0468101009b0b641fc4029803200a41f8801900ee0eb2014c019075a01e41e2806d073e0fe400c80290795006600c8017009a0eac0f283a8809b020c00c8017071e07c41d44019802e0064026812f072a0e840ed8398809b08b4026819a8033005c00c830f07de078404183f2803b061c0c6829f058a0bfc0e64019802e006409d81b903c2070c16b801d061e0f8a00ec01d03b60eec34283ec83870c3c1e941b983c2079c16b839b03370e6400e81c282770f9416b801d076a1a141f481eb07c100660418017003201360f8804c825f07b40eb404d817a0f3a00cc2d7073200641c8801d850a06e200cc0170d0a0e6c0f58396802f005c00c812f027607440cd801d010601341b38390809b020c1cc82d7044e0d8200ec227009a00740428087006a00241c1418984460622026c05b009a075403bc22300ee062601e80b4809b061c0c4804d0ba607742e841d581060e6a0e1c6850721066e16b81d103aa070c05e83c107a2066c0fbc0b5015e082c03a81f28337084c01c804703360eca0eac1d503af02f41e941d58426022c0e88227031a062c05e80b307821a140be83c7077a0ecc0aa812301e60bd40fb81670b9d074616b81d10786070c1f4830f073a02f41ea41d187ca084c1ea80bd073a0bf4101803903360ed209dc12f0032005c1f881d5073e0f6416c83e7011a04ec05781018072011c0e88100827701ac036813a83ab0f6416c81d5077e075c1db8685008e0ccc1f5820b03860f1434781f3806e00d20ebc17705b2043c0c2832306ea072c1f341d582b20f2a026c18d031608640268187031a081a0e8c285076d00f601e803482770fac0e183c4825f005c1f983df07f2020c05e83a28237072c087867080330e9c00b83ab075a02f4041838e802f005c1d38017075a0ebc16f8019074904060c3818b03a20c0a00cc229031a0624153825d0691005e00b830f00310236109808c8033005c00c820d03fa07fc1098667023500660ea805b030e063400c81c9066a0cec19e82f300d6016c08083c5053e0f2c09783d88203062409d401987d60f2400c83ef054e04020eac0af039f) (ReplayFast.packedGroup 6 0x44e052850d0b7602f429a409189021334249810f0979016e001805b0692048c15383870626054c0a5405b8006016c036830f0986029427f8597017a14aa02dc06d061e05dc0018127069202441c2838d01760dd4193811f0226016a08fc11f08f9049e0a880bb090a134406584968243054c0a4411b82e20242087c151019501b6003806c817b03cc014406d80da043c05d80bd0106166205ec10f017601b42cf80a501f215142918565017a1a22087c06d09ae020c26984bb01f2127423f8179092212b404bc10f012305441ae406d8d2e01b405d80970006020c2c884f90a4a02442b34097844a078404b800301ea158c276821705f20d44117409781f2165c27f82410a9901b60018697012e020c25e8481095e124c0a8812302360c8417b806d028d025e001822503c204840d281d30cc60d2404b8488824307841128485096a130c24b815102360d64192411f82f2123c25c84ab021e097a06cc1e101b104260f08264817f167c33085a4817b13dc0948564811b02ec04680bf0819023605d80bd011a1032081c1f103ca114207cc125000503de2d581030b190026112800880ef01dc1a440f1869e0d443318375069203da075c19f04fe0d92071c0eb01c617c2075c0eb0d2a1872075c0eb01e218b203cc5970692158a024c04900f103de22081cb081d03be10a82110809018e0318456818b0b9406240af889a02bc22b40c18b3a19fc2cf401781e6044400b80e4816301f4230406780fa1142004c2e106c1000e00480670006144c04180fd0916145c29282150a5602c4294822505b60ddc1a440b1810614940f2851e80070024033842500061482033c0670012152c2a680b1034e089c1c5831b01de0304275804109320854041822f0a8e07942a040c18182150a077c067001201f421a40b18a960b6c2a6405782da015a033c00900ce03f40b2808301de130c2d285ab01f213fc025859702fe00ec141859f03c202c407b40ef81060de40b2823d01f202c434d80ef02120e2c18d822f03c216742c780c109ed04260d383490ad503be2d1859109f2030608880ee812707840f2858480cf0024033807d08ae0b5c03e84010126115a057c41108aa02bc077409381661a6c01e819308a2115421e8291054e0552033c00900fa115c2268183044e006422a4063869210f2024c1e703c211aa004c0670012012405d8007090d01260048067017a1082004c09300ce018c05d80090092001c2524049800e128c08b829102ee0d12004c49b000f01fc0408009000e0124060406385ce157a020c36706660b4c031820b0081024e033807d0876024c21b40ef844e0a4414183568127089c0bb80190871019e033811f012603f411e80bb092612242488497054e0b7c0774093823e02ec03e83fd085210b421980b30422089416f8109045e0d3c3318093017d047e041801a821304240f381ed0a65042621581e10859025e0d381410692136a033c2e5012e029c05d80bd00ce10341098177007a02cc23b847108d6119c11281e106be0c02033c0bb017a025c1138177003604241b3804700ce0c240b583330416011c05981bf0cea08ec06a81fb04c609ac08380fb0571042620580190809040606e83fe81f31a7c0cb40a7832e01bc06681650271025e17280bb012e03f405384850106012c26e84d7044a07841b084d0814f025c07e80bb014e020c025848108fe03d423d40a7812e03f405d808301f2029c11e8100814f04241c2838706ea0bb40e580a7054e12aa084c2270ce6092c0a04101899602e425640f9899a04bc2574097817602f404b841f081a00f4059847108d6119c11281e106c1025e05d80bd012e0fec01e80b30832105c07a840e812f0404059801b017602f404b829108de119405c8140812f006c079810f02e6025c1c2838707120e341ba82ed06160c9c0e58109030a110423080f908bd040600d80bb017a10140e583730cc6023405f40fd839e0bf207cc143014d03d615380ef86920cbc05340dd8226055a062c35f01e900a61108179007600a40e5837306fa09c4178812680530a1401d80f90395009e0a6810b02d2037401385530a9205dc10e80ef066d009e0b480dd011605340858121004e031407e811f068e059c01481010d01009e090816901ba05340858027068e05c40c28321020214c42de8575032a16fa080c171030a0c8c1ba8160804f05a406e81630caa058c0b480dd02020664013416382d2022c0b3416184fe0b142e380b70d0a137a08fc169011603740b3865481df09fc2ad40df83de07a42e140dd82c2058c2a440278c3a194406f80ef01ba009c2f84115822a047c0898536822b149c08a85a68067065c019818882d300740b485bd0b2605dc1718531022e062c2df406b82ee0544035869c831715d404185b702af055c1ae4169803a05a40c585a7031a067400c8526831b05f40c181810a9212fc10184fa831705a40a6801d031614dc0bb8113031a066a0c5c169029a007408f8177043a09fc07a833706e6198c0ab818a80830204020419d8452020c2d0419b810615f41ae85c8832f01fc040809d005e0e0a0cac2f70522034c0a2816d028d062e28c867f031506360ab857c8317020c2bd418980fe02040c3c02f00a905a62d4816904fe172a0b4c14d02ee172c10e8539022e086c19b415d843a0cda0adc11709d1))) (q (q (ReplayFast.packedGroup 6 0xae2000c14d026a04c4092800f062e00a40b7803103d207bc2f385d70c0a178430382610532093c150836b0512093400080d3055500b60a68257054604dc03d80e301b600b2010c01f004e008407d813104ad00b60a6804e8043007c045802701860ccc1058047005a06fc06a8106803f023c013801f02660a8c09f401f809a009c0458051003e0084015814d005200d406f816e809b009c04580cd006a0534014803101be17fa014c02900c1012613980ea806f00fc01b81b501ad002600480bd022e049a01dc117010202dc09140098222047403e4007805200cc0038083029a04bc11a800900761974026816500910136037809900e6063c30181ab0cb1012606780a28077026c050809f0272180c0d08659035a06a432f82670cb500a6014803a80830a040c0811d020900a6053811900b6025c07a8117008200a4079828100d6012407e80c701da0132020c05b012e03d40bb81170232029c1998041041a0134063827f020b056419b405b8306046405380f5022e0414014866b06e6025402d410581ea00cc05b80c6814f0b8c07a40238382008a046c181058e19ac10c808c806700cc0538026802b0054082400380060452013c003004d0076001801c825f000c09e412d80060ab2095c0030af504a6001841a824f000c2744123800610ba090c0030a31047e00184b08237000c2ba4119800615ba089c0030ad1043e001857e821b000c2da410980061362081c0030b6d040600185a081f3000c2e440f78006164a07ac0030b1103c600185a681df000c2a440e5800611b206ec00308890366001847481a3000c23940cb80061022063c00308b1031600184f08183000c28240bd800613ea05dc0030a1d02c60018482815f000c25f40a58006138204bc0030989024e00184ce8123000c250408d80061352040c003092901f6001852680f3000c2de40758006171a036c0030af9019e00185a880cb000c2e54063800616fa030c0030b61016e00185b2809b000c2d640498006153a01dc0030a5900a600185008017000c2ad4009800600242b484bf0a92029401380030a4e169c2d085a9025600cc27d400980120534005401b80061424274867f0a21002e0018027001600cc13f82350c8204740ad400b800605dc01380330b6e16fc2a985050a62002c2ba40098012000c0bb8575003216dc2df82d901b9006600185308013000c00b821f02ea029401380330d26006400d857f0a2214e400480ca80370b6400d828502320cda00dc0030a1200a42784019800615742ac853d05b2037406840178006137a005c2d9012d000e0a680028013043406380f30246054c10082bf0259000e001803b009a0184054810b002e006c03e800b0012018c2304009802e01d40b8801b00fa016c004822b0092031400c846e8013005c03e801b00ca01e4004806c80b710ac216843103c2089402d400b802e03e400d836700160cc2031c467089a046c220401982fa01f403381e108d20064215404d80c2000c031804c80cf01f4084845e80c702a400b800301f2006c12a80630cca0d9a026c01700fa006c033817d009a02ec048844e80c708d400d807d00da01e4072828106e61904331811d00c501e6237845508ee00a40a040618006005c01d868500ca0894030407580fa02bc212406788a202ec203406380c6019a036c41f08321044014840e80cb006c03e842d08a21064058810f0885018603e806108ce1174036841e80c301f406c80f1045e07942138413089610fc0c08096809b103420383fd0202100201dc01701de006c03e803b017604ec0338379020608bc1a7866300c500ee00b80ef003601f420684070806100411381e5045e0d3c331808c802f005c04580bd021600ec10a80030106020402980bb06f20184032814f01260304026859700f21632026c36d05220e2c18d822f009a01d2060c5ab0b4615ac05fc0d300ed024e29085290a3e01e6139811e80c30de410a811301ea01842d285870b3207ac0e2406186f20854049822f069e0d441aa866305f20a2c17780790182069c030817b01ee06dc05f40f58b56168c2b580f50b39044e29285170a5603d429140bd8066005a03ac58303ca164201dc01700060104041803b0982122c26184a7097a0a4409181208077005c019810b01060104001803b09c6136c08d81408077005c0018171024a010405e821100761374257849300ea044c0ca83208077089409381e5007608ba05ec0170082000c26680bd09a20d242554127895213242468117023501b6112806c823f0b840754077854e01da033c01b00cd008e1148022822705c412f40b1803602c206fc1f101bd03be03e80ee81b3084c00e40d180061452045c03f070501f6045807c818b0b541b840bd891e045c0b8838d064e097c255409180c20362036c1e506c1016e10880c480770d6c19381908053048c0a880d0802f00ec00b802900da020c187857309de0244257403b802e00a40368083061e02ec257401780b6000c0be82250052005c01d85630122139400c84f28123000c05280bd0a2d00ee05d805a802f13d42bb851d0076005c2c0405b800605f4112802900da0c3c25a8489095600640a0402980da020c02d8003061e0244089822702fa00a428184e70032142a014c227014a000c0be81230176047c01480f30a49047e29781a30b71) (ReplayFast.packedGroup 4 0x32c091866b06e6037404a80d8800b001c00081290006000401e80b70161000e0138001001204bc11a814d0c81000600180290cf605340008033003a006c07b80ef015e067c0be805d06fa0bc40568039002a0152001c003011600040428087006a00440c3400380520014001803f008a027400e803b016e004c010400580fa03dc0338101016a02ba001c029029a00040028025001a01fc00e80030c16184c055801f015d009600080cd01fd001602c800d000a01bc044400d800200dc02a8025001900a60238367000201c402a40218cf60b8c0bb833704fe02dc049401b816e0b8c0bb867b0102024c048811704fe057c19b401382b2047a007c01b019202c2000c02b0002022c013814d001e07740438085006a00bc066810704860384143801304a603a2007c14d006604b400780630032040c05f811a801f0004019810b001e009c01080b3007a07ea010c01f0039003e085800f0d0a03d407880af029a0122007c051000200cc0fd808b006a00ac0008033004e04b4089807d029a01a406680d3001e18c415b80e88003014c000401f829a04b405b8177002e0204052811f030a0a4419082f700ae0512007c679015e01f4089806701a6182403b80ab0202039c308400180660074010801f004e00cc0168131026a053400080e904de)) (q (ReplayFast.packedGroup 3 0x1e0a68005000202f40c0807d001219ac1b98067012a044a002c2e3000a0034008800f0cd602dc1b98663000e039433f80d8801f0044054800505c60004097800e80230004004800305c600340088281000a05dc0098109023e02941ae809502b20dcc065804b0119004e00180b30026086410e810c8027000c07e801d00020024171800d00220a040028177058e01041b9812b0cc619fc087401182ee02c406280fd003a04bc060815902b9003617180030002049c006808101fa048c00c821d00820482006c0b7000e048a002c00d000a000c01e82e3016e047c33d8040801b00140018007007a0b8c0bb80010012) (q (ReplayFast.packedGroup 2 0x1e005800501a203c405b8017007a03e4059807503c601b4032814d00450016032800301f201b40a68033017602e403c400380060014041801d0002002c036814d00be02dc03a8043002d0016041801d000600f400080b7002d000e07880018002001405e8003029a001c057803d01ee040408980b900cd) (ReplayFast.packedGroup 0 0x1000e01b400280d100ca0534128800301f1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11451 : (runProg 5 (evenMask 217) (s11451,get4 s11451 0) p11451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h62 h72 h79 h80 h84 h103 h104 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u103 (R u79 (R u72 Z335 72) 79) 103)
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R u79 (R (R Z772 u71 71) u77 77) 79) u80 80) u111 111)
  have u95 := (R (R (R u79 (R (R Z774 u71 71) u77 77) 79) u80 80) u111 111)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u93 (R u79 Z1582 79) 93) 95)
  have u91 := (R u95 (R u93 (R u79 Z1591 79) 93) 95)
  have u87 := (R u95 (R u93 (R u79 Z1593 79) 93) 95)
  have u127 := (R u95 (R u93 (R u79 Z1595 79) 93) 95)
  have u128 := (R (R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126) u127 127)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s11451 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u45 Z2303 45),(R Z4910 u96 96),(R Z6873 u128 128)⟩,⟨(R u79 (R u75 Z543 75) 79),(R u62 Z2749 62),Z5096,(R u79 (R u75 Z543 75) 79)⟩,⟨(R (R Z1143 u85 85) u94 94),Z3527,(R (R Z5468 u100 100) u112 112),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z3880,(R (R (R Z5704 u91 91) u120 120) u127 127),(R u62 (R u29 Z1509 29) 62)⟩⟩,⟨⟨Z87,(R u62 (R u45 Z2339 45) 62),(R Z4966 u87 87),Z7528⟩,⟨(R u75 Z601 75),(R Z2970 u60 60),(R Z5122 u112 112),(R u75 Z601 75)⟩,⟨(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),Z3614,(R (R (R Z5533 u87 87) u96 96) u102 102),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z4107 u120 120),(R (R Z5738 u96 96) u112 112),(R (R Z1761 u100 100) u102 102)⟩⟩,⟨⟨Z281,(R u113 Z2515 113),(R (R Z4993 u91 91) u102 102),(R Z7681 u128 128)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u62 (R Z3179 u61 61) 62),(R (R Z5144 u96 96) u120 120),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1359 u94 94),Z3719,(R (R Z5598 u96 96) u100 100),(R Z1359 u94 94)⟩,⟨(R u45 Z2084 45),(R Z4427 u96 96),(R (R (R Z5813 u102 102) u120 120) u127 127),(R u45 Z2084 45)⟩⟩,⟨⟨Z478,(R u49 Z2590 49),(R Z5023 u102 102),Z478⟩,⟨(R u20 Z992 20),(R u62 Z3278 62),(R (R Z5186 u112 112) u127 127),(R u20 Z992 20)⟩,⟨(R u20 Z1427 20),Z3823,(R (R (R Z5653 u91 91) u96 96) u100 100),(R u20 Z1427 20)⟩,⟨Z2243,(R Z4567 u100 100),(R Z6805 u128 128),Z2243⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u109 Z2314 109),(R Z4916 u112 112),(R Z6970 u128 128)⟩,⟨(R (R u75 Z562 75) u91 91),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z5103 u87 87) u91 91),(R (R u75 Z562 75) u91 91)⟩,⟨(R Z1170 u31 31),Z3536,(R Z5494 u112 112),(R Z1170 u31 31)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3884,(R (R (R Z5712 u96 96) u100 100) u112 112),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R u65 Z118 65),(R u45 Z2394 45),(R (R Z4970 u87 87) u102 102),Z7549⟩,⟨Z671,Z3019,(R (R Z5128 u91 91) u100 100),Z671⟩,⟨Z1316,Z3620,(R (R (R Z5538 u87 87) u96 96) u120 120),Z1316⟩,⟨Z1822,(R Z4151 u100 100),(R (R (R Z5746 u96 96) u112 112) u127 127),Z1822⟩⟩,⟨⟨Z290,(R u113 Z2521 113),(R (R Z5001 u91 91) u127 127),(R Z7704 u128 128)⟩,⟨(R u20 Z897 20),(R u62 (R Z3183 u61 61) 62),(R (R Z5156 u100 100) u127 127),(R u20 Z897 20)⟩,⟨(R Z1382 u31 31),Z3737,(R (R Z5603 u96 96) u112 112),(R Z1382 u31 31)⟩,⟨Z2158,(R Z4487 u91 91),(R (R Z5853 u112 112) u120 120),Z2158⟩⟩,⟨⟨Z496,(R u113 Z2605 113),(R Z5038 u120 120),Z496⟩,⟨(R u20 Z999 20),Z3318,(R (R Z5426 u87 87) u112 112),(R u20 Z999 20)⟩,⟨(R u29 Z1469 29),Z3830,(R (R (R Z5658 u91 91) u96 96) u112 112),(R u29 Z1469 29)⟩,⟨Z2251,Z4651,(R Z6828 u128 128),Z2251⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u45 Z2331 45),(R Z4955 u96 96),(R Z7226 u128 128)⟩,⟨(R u16 Z578 16),Z2796,(R Z5108 u87 87),(R u16 Z578 16)⟩,⟨Z1205,Z3572,(R (R Z5502 u112 112) u127 127),Z1205⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4063,(R (R Z5719 u96 96) u102 102),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R u20 Z161 20),(R u49 Z2505 49),(R (R Z4975 u87 87) u120 120),(R Z7587 u128 128)⟩,⟨(R (R Z719 u77 77) u80 80),(R u124 Z3086 124),(R (R Z5133 u91 91) u112 112),(R (R Z719 u77 77) u80 80)⟩,⟨Z1347,Z3675,(R (R (R Z5554 u87 87) u102 102) u112 112),Z1347⟩,⟨(R u45 Z1880 45),(R Z4326 u96 96),(R (R (R Z5779 u100 100) u112 112) u120 120),(R u45 Z1880 45)⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R u49 Z2532 49),(R Z5006 u96 96),(R Z7722 u128 128)⟩,⟨(R Z933 u84 84),(R (R Z3235 u31 31) u61 61),(R (R Z5164 u102 102) u127 127),(R Z933 u84 84)⟩,⟨Z1414,Z3759,(R (R Z5613 u100 100) u120 120),Z1414⟩,⟨Z2188,(R (R Z4519 u96 96) u102 102),Z6533,Z2188⟩⟩,⟨⟨Z500,(R u113 Z2617 113),(R Z5046 u127 127),Z500⟩,⟨(R u20 Z1009 20),Z3337,(R (R Z5449 u91 91) u112 112),(R u20 Z1009 20)⟩,⟨(R u29 Z1501 29),Z3866,(R (R (R Z5671 u91 91) u100 100) u127 127),(R u29 Z1501 29)⟩,⟨Z2260,(R Z4675 u112 112),(R Z6838 u128 128),Z2260⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u62 (R u45 Z2335 45) 62),Z4960,(R Z7511 u128 128)⟩,⟨(R u75 Z593 75),(R u49 Z2895 49),(R Z5116 u96 96),(R u75 Z593 75)⟩,⟨(R u20 Z1212 20),Z3591,(R (R (R Z5527 u87 87) u91 91) u112 112),(R u20 Z1212 20)⟩,⟨Z1735,(R Z4087 u102 102),(R Z5732 u96 96),Z1735⟩⟩,⟨⟨Z247,(R u113 Z2511 113),(R Z4987 u120 120),Z7615⟩,⟨(R u16 Z790 16),(R (R u124 Z3099 124) u128 128),(R (R Z5139 u96 96) u102 102),(R u16 Z790 16)⟩,⟨(R (R Z1354 u89 89) u94 94),Z3710,(R (R (R Z5580 u87 87) u112 112) u127 127),(R (R Z1354 u89 89) u94 94)⟩,⟨(R Z1945 u40 40),(R Z4354 u120 120),(R (R Z5803 u102 102) u120 120),(R Z1945 u40 40)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R u113 Z2555 113),(R (R Z5016 u100 100) u112 112),(R Z7762 u128 128)⟩,⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R u62 Z3268 62),(R Z5178 u112 112),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨Z1419,Z3763,(R Z5638 u112 112),Z1419⟩,⟨(R Z2212 u11 11),(R (R Z4535 u96 96) u112 112),Z6753,(R Z2212 u11 11)⟩⟩,⟨⟨Z504,(R u113 Z2713 113),(R Z5088 u87 87),Z504⟩,⟨Z1120,Z3452,(R Z5458 u96 96),Z1120⟩,⟨(R u29 Z1505 29),Z3876,(R (R Z5689 u91 91) u120 120),(R u29 Z1505 29)⟩,⟨(R u124 Z2284 124),(R (R Z4707 u112 112) u127 127),(R Z6855 u128 128),(R u124 Z2284 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z2305 45),(R Z4911 u100 100),(R Z6877 u128 128)⟩,⟨(R u79 (R u75 Z545 75) 79),Z2750,(R Z5097 u112 112),(R u79 (R u75 Z545 75) 79)⟩,⟨(R Z1144 u85 85),Z3528,(R Z5475 u102 102),(R Z1144 u85 85)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z3881,(R (R (R Z5708 u96 96) u100 100) u102 102),(R u62 (R u29 Z1510 29) 62)⟩⟩,⟨⟨Z88,(R u109 Z2362 109),(R (R Z4967 u87 87) u91 91),(R Z7530 u128 128)⟩,⟨(R Z617 u80 80),(R u124 Z2988 124),(R Z5123 u120 120),(R Z617 u80 80)⟩,⟨(R u29 Z1255 29),Z3615,(R (R Z5535 u87 87) u96 96),(R u29 Z1255 29)⟩,⟨(R Z1762 u100 100),(R Z4119 u127 127),(R (R Z5739 u96 96) u120 120),(R Z1762 u100 100)⟩⟩,⟨⟨(R u72 Z284 72),(R u113 Z2516 113),(R Z4996 u91 91),Z7692⟩,⟨(R u113 (R u65 Z872 65) 113),(R u62 (R Z3180 u61 61) 62),(R (R Z5147 u96 96) u127 127),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1369,Z3722,(R (R Z5599 u96 96) u102 102),Z1369⟩,⟨Z2136,Z4447,(R Z5838 u112 112),Z2136⟩⟩,⟨⟨Z486,(R u113 Z2602 113),(R (R Z5024 u102 102) u112 112),Z486⟩,⟨(R u20 Z993 20),(R u62 Z3279 62),(R (R Z5189 u120 120) u127 127),(R u20 Z993 20)⟩,⟨(R u20 Z1430 20),Z3826,(R (R (R Z5654 u91 91) u96 96) u102 102),(R u20 Z1430 20)⟩,⟨Z2246,(R Z4595 u102 102),Z6813,Z2246⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u109 Z2315 109),(R Z4917 u120 120),(R Z6981 u128 128)⟩,⟨Z565,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z5104 u87 87) u96 96),Z565⟩,⟨Z1201,Z3540,(R Z5495 u120 120),Z1201⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3885,(R (R (R Z5713 u96 96) u100 100) u120 120),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R u16 Z2442 16),(R Z4972 u87 87),(R Z7551 u128 128)⟩,⟨(R u16 Z682 16),(R Z3023 u60 60),(R (R Z5129 u91 91) u102 102),(R u16 Z682 16)⟩,⟨Z1322,Z3632,(R (R (R Z5541 u87 87) u96 96) u127 127),Z1322⟩,⟨Z1833,Z4167,(R (R (R Z5749 u96 96) u120 120) u127 127),Z1833⟩⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),Z2522,(R (R Z5002 u96 96) u100 100),Z7713⟩,⟨Z908,(R Z3232 u61 61),(R Z5158 u102 102),Z908⟩,⟨(R (R Z1383 u11 11) u31 31),Z3739,(R (R Z5604 u96 96) u120 120),(R (R Z1383 u11 11) u31 31)⟩,⟨Z2159,(R (R Z4495 u91 91) u112 112),(R (R (R Z5865 u112 112) u120 120) u127 127),Z2159⟩⟩,⟨⟨Z497,(R u113 Z2612 113),(R Z5041 u127 127),Z497⟩,⟨(R u20 Z1003 20),Z3325,(R Z5432 u96 96),(R u20 Z1003 20)⟩,⟨(R u29 Z1471 29),Z3842,(R (R (R Z5659 u91 91) u96 96) u120 120),(R u29 Z1471 29)⟩,⟨Z2253,(R Z4655 u112 112),Z6832,Z2253⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u62 (R u45 Z2332 45) 62),(R Z4956 u100 100),(R Z7237 u128 128)⟩,⟨(R u16 Z582 16),(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z5109 u87 87),(R u16 Z582 16)⟩,⟨(R u20 Z1206 20),Z3575,(R (R Z5510 u87 87) u96 96),(R u20 Z1206 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4075 u91 91),(R (R (R Z5720 u96 96) u102 102) u112 112),(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R u72 Z178 72),(R u113 Z2506 113),(R (R Z4978 u87 87) u127 127),(R Z7596 u128 128)⟩,⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R u124 Z3087 124),(R (R Z5134 u91 91) u120 120),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,⟨Z1348,Z3677,(R Z5566 u87 87),Z1348⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z4327 u96 96),(R (R (R Z5782 u100 100) u112 112) u127 127),(R u109 (R u103 Z1912 103) 109)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R u113 Z2549 113),(R (R Z5007 u96 96) u112 112),Z7724⟩,⟨(R u20 Z941 20),(R (R Z3237 u31 31) u61 61),Z5172,(R u20 Z941 20)⟩,⟨(R u20 Z1415 20),Z3760,(R (R Z5620 u102 102) u112 112),(R u20 Z1415 20)⟩,⟨Z2189,(R Z4527 u96 96),Z6541,Z2189⟩⟩,⟨⟨Z501,(R u20 Z2647 20),(R (R Z5047 u112 112) u120 120),Z501⟩,⟨(R u29 Z1044 29),Z3339,(R (R Z5450 u91 91) u120 120),(R u29 Z1044 29)⟩,⟨(R u29 Z1502 29),Z3873,(R (R Z5674 u91 91) u102 102),(R u29 Z1502 29)⟩,⟨(R Z2263 u60 60),(R Z4691 u127 127),Z6843,(R Z2263 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u45 Z2336 45),(R Z4961 u112 112),Z7517⟩,⟨(R u75 Z595 75),(R u62 Z2952 62),(R Z5118 u102 102),(R u75 Z595 75)⟩,⟨(R u20 Z1214 20),Z3593,(R (R (R Z5528 u87 87) u91 91) u120 120),(R u20 Z1214 20)⟩,⟨Z1736,Z4095,(R (R Z5733 u96 96) u112 112),Z1736⟩⟩,⟨⟨Z267,(R u113 Z2512 113),(R Z4990 u127 127),(R Z7617 u128 128)⟩,⟨(R u16 Z793 16),(R (R u124 Z3101 124) u128 128),(R Z5141 u96 96),(R u16 Z793 16)⟩,⟨(R (R Z1355 u89 89) u94 94),Z3715,(R (R Z5588 u91 91) u100 100),(R (R Z1355 u89 89) u94 94)⟩,⟨(R Z1948 u40 40),(R Z4355 u120 120),(R (R Z5806 u102 102) u127 127),(R Z1948 u40 40)⟩⟩,⟨⟨Z459,(R u113 Z2556 113),(R (R Z5017 u100 100) u120 120),(R Z7790 u128 128)⟩,⟨(R (R Z985 u84 84) u87 87),Z3272,(R Z5179 u120 120),(R (R Z985 u84 84) u87 87)⟩,⟨(R u20 Z1421 20),Z3764,(R (R Z5643 u112 112) u120 120),(R u20 Z1421 20)⟩,⟨(R Z2215 u11 11),(R (R Z4538 u96 96) u120 120),Z6757,(R Z2215 u11 11)⟩⟩,⟨⟨Z507,Z2734,(R Z5090 u91 91),Z507⟩,⟨Z1133,Z3456,(R (R Z5459 u96 96) u112 112),Z1133⟩,⟨(R u29 Z1506 29),Z3877,(R (R Z5693 u91 91) u112 112),(R u29 Z1506 29)⟩,⟨(R (R Z2290 u100 100) u112 112),Z4906,Z6864,(R (R Z2290 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 Z2306 45),(R Z4912 u102 102),(R Z6882 u128 128)⟩,⟨(R u79 (R u75 Z551 75) 79),(R u62 Z2754 62),(R Z5101 u127 127),(R u79 (R u75 Z551 75) 79)⟩,⟨(R (R Z1145 u85 85) u94 94),Z3531,(R (R Z5476 u102 102) u112 112),(R (R Z1145 u85 85) u94 94)⟩,⟨(R Z1628 u31 31),Z3882,(R (R Z5710 u96 96) u100 100),(R Z1628 u31 31)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R u45 Z2383 45),(R (R Z4968 u87 87) u96 96),(R Z7538 u128 128)⟩,⟨(R u45 (R u29 Z628 29) 45),Z2999,(R Z5126 u127 127),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1307,Z3618,(R (R Z5536 u87 87) u96 96),Z1307⟩,⟨(R Z1815 u100 100),(R Z4143 u91 91),(R (R Z5742 u96 96) u127 127),(R Z1815 u100 100)⟩⟩,⟨⟨(R u72 Z285 72),(R u113 Z2517 113),(R (R Z4997 u91 91) u112 112),Z7694⟩,⟨Z883,(R u62 (R Z3181 u61 61) 62),(R (R Z5152 u100 100) u112 112),Z883⟩,⟨Z1375,Z3729,(R Z5601 u96 96),Z1375⟩,⟨Z2150,(R Z4451 u112 112),(R Z5842 u127 127),Z2150⟩⟩,⟨⟨Z489,(R u113 Z2603 113),(R (R Z5025 u102 102) u120 120),Z489⟩,⟨(R u20 Z997 20),(R u62 Z3280 62),(R (R Z5419 u87 87) u91 91),(R u20 Z997 20)⟩,⟨(R u124 Z1455 124),Z3827,(R (R Z5656 u91 91) u96 96),(R u124 Z1455 124)⟩,⟨Z2247,(R Z4599 u102 102),Z6815,Z2247⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2329,(R Z4920 u127 127),Z6989⟩,⟨(R u16 Z576 16),Z2787,(R (R Z5105 u87 87) u100 100),(R u16 Z576 16)⟩,⟨(R u20 Z1202 20),Z3566,(R Z5498 u127 127),(R u20 Z1202 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3886,(R (R (R Z5716 u96 96) u100 100) u127 127),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R u16 Z2454 16),(R Z4973 u87 87),(R Z7556 u128 128)⟩,⟨Z696,(R (R Z3051 u91 91) u127 127),(R Z5131 u91 91),Z696⟩,⟨Z1329,Z3637,(R (R (R Z5546 u87 87) u100 100) u112 112),Z1329⟩,⟨Z1834,(R Z4171 u112 112),(R (R (R Z5756 u100 100) u102 102) u112 112),Z1834⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R u49 Z2530 49),(R (R Z5003 u96 96) u102 102),Z7715⟩,⟨Z926,(R (R Z3233 u31 31) u61 61),(R Z5159 u102 102),Z926⟩,⟨(R (R Z1385 u11 11) u31 31),Z3756,(R (R Z5607 u96 96) u127 127),(R (R Z1385 u11 11) u31 31)⟩,⟨Z2161,(R (R Z4498 u91 91) u120 120),Z6001,Z2161⟩⟩,⟨⟨Z498,(R u113 Z2615 113),(R Z5042 u112 112),Z498⟩,⟨(R u20 Z1004 20),Z3333,(R (R Z5443 u91 91) u96 96),(R u20 Z1004 20)⟩,⟨(R u29 Z1477 29),Z3850,(R (R (R Z5662 u91 91) u96 96) u127 127),(R u29 Z1477 29)⟩,⟨Z2255,(R Z4659 u120 120),Z6834,Z2255⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 Z2333 45),(R Z4957 u102 102),Z7241⟩,⟨(R u16 Z583 16),(R Z2864 u40 40),(R (R Z5110 u87 87) u112 112),(R u16 Z583 16)⟩,⟨(R u20 Z1208 20),Z3578,(R (R Z5516 u87 87) u112 112),(R u20 Z1208 20)⟩,⟨Z1729,(R Z4079 u96 96),(R (R (R Z5721 u96 96) u102 102) u120 120),Z1729⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R u113 Z2507 113),(R Z4980 u96 96),(R Z7604 u128 128)⟩,⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R u124 Z3094 124),(R (R Z5137 u91 91) u127 127),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,⟨Z1349,Z3707,(R (R Z5576 u87 87) u127 127),Z1349⟩,⟨(R u109 Z1917 109),Z4347,(R (R Z5797 u102 102) u112 112),(R u109 Z1917 109)⟩⟩,⟨⟨(R (R u72 (R Z400 u71 71) 72) u80 80),(R u113 Z2551 113),(R (R Z5008 u96 96) u120 120),(R Z7726 u128 128)⟩,⟨(R u20 Z945 20),(R u62 Z3266 62),(R Z5173 u112 112),(R u20 Z945 20)⟩,⟨Z1416,Z3761,(R (R Z5621 u102 102) u120 120),Z1416⟩,⟨Z2210,(R Z4531 u96 96),Z6573,Z2210⟩⟩,⟨⟨Z502,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R Z5050 u112 112) u127 127),Z502⟩,⟨Z1117,Z3382,(R (R Z5453 u91 91) u127 127),Z1117⟩,⟨(R u29 Z1503 29),Z3874,(R (R (R Z5675 u91 91) u102 102) u112 112),(R u29 Z1503 29)⟩,⟨(R Z2266 u60 60),(R (R Z4694 u112 112) u120 120),Z6845,(R Z2266 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u62 (R u45 Z2337 45) 62),(R Z4962 u120 120),(R Z7521 u128 128)⟩,⟨(R u75 Z599 75),(R u62 Z2953 62),Z5120,(R u75 Z599 75)⟩,⟨Z1216,Z3595,(R (R (R Z5531 u87 87) u91 91) u127 127),Z1216⟩,⟨(R (R Z1759 u100 100) u102 102),Z4099,(R (R Z5734 u96 96) u120 120),(R (R Z1759 u100 100) u102 102)⟩⟩,⟨⟨(R u72 Z275 72),(R u113 Z2513 113),(R (R Z4991 u91 91) u96 96),(R Z7622 u128 128)⟩,⟨(R u16 Z796 16),(R (R u124 Z3104 124) u128 128),(R Z5142 u96 96),(R u16 Z796 16)⟩,⟨(R (R Z1356 u89 89) u94 94),Z3716,(R (R Z5593 u91 91) u112 112),(R (R Z1356 u89 89) u94 94)⟩,⟨Z1949,(R (R Z4379 u87 87) u96 96),(R (R (R Z5807 u102 102) u112 112) u120 120),Z1949⟩⟩,⟨⟨Z471,(R u113 Z2557 113),(R (R Z5020 u100 100) u127 127),(R Z7826 u128 128)⟩,⟨(R (R Z986 u84 84) u91 91),Z3273,(R Z5182 u127 127),(R (R Z986 u84 84) u91 91)⟩,⟨(R u20 Z1424 20),Z3765,(R (R Z5646 u112 112) u127 127),(R u20 Z1424 20)⟩,⟨(R u75 Z2224 75),(R (R Z4549 u96 96) u127 127),Z6801,(R u75 Z2224 75)⟩⟩,⟨⟨Z509,(R u62 Z2736 62),(R Z5093 u102 102),Z509⟩,⟨Z1134,Z3458,(R (R Z5460 u96 96) u120 120),Z1134⟩,⟨(R u62 (R u29 Z1507 29) 62),Z3878,(R (R (R Z5698 u91 91) u112 112) u120 120),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2297 45),(R Z4907 u87 87),Z6866,(R u45 Z2297 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u45 Z2312 45) u61 61),Z4915,(R Z6883 u128 128)⟩,⟨(R u79 (R u75 Z556 75) 79),(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z5102 u87 87),(R u79 (R u75 Z556 75) 79)⟩,⟨(R (R Z1146 u85 85) u94 94),Z3533,(R (R Z5477 u102 102) u120 120),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3883,(R (R Z5711 u96 96) u100 100),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R u65 Z117 65),(R u45 Z2385 45),(R (R Z4969 u87 87) u100 100),Z7547⟩,⟨(R u45 (R u29 Z637 29) 45),Z3018,(R (R Z5127 u91 91) u96 96),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1315,Z3619,(R (R (R Z5537 u87 87) u96 96) u112 112),Z1315⟩,⟨Z1820,(R Z4147 u96 96),(R (R (R Z5743 u96 96) u112 112) u120 120),Z1820⟩⟩,⟨⟨(R u72 Z287 72),(R u113 Z2519 113),(R (R Z4998 u91 91) u120 120),(R Z7696 u128 128)⟩,⟨(R u20 Z894 20),(R u62 (R Z3182 u61 61) 62),(R (R Z5153 u100 100) u120 120),(R u20 Z894 20)⟩,⟨(R (R Z1381 u11 11) u31 31),Z3735,(R Z5602 u96 96),(R (R Z1381 u11 11) u31 31)⟩,⟨Z2157,(R (R Z4471 u91 91) u96 96),(R (R Z5843 u112 112) u120 120),Z2157⟩⟩,⟨⟨Z491,(R u113 Z2604 113),(R (R Z5028 u102 102) u127 127),Z491⟩,⟨(R u20 Z998 20),Z3284,(R Z5425 u87 87),(R u20 Z998 20)⟩,⟨(R (R (R Z1460 u84 84) u91 91) u96 96),Z3829,(R (R Z5657 u91 91) u96 96),(R (R (R Z1460 u84 84) u91 91) u96 96)⟩,⟨Z2249,(R (R Z4603 u102 102) u112 112),(R Z6817 u128 128),Z2249⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u45 Z2330 45),(R Z4954 u91 91),(R Z6991 u128 128)⟩,⟨(R u16 Z577 16),Z2792,(R (R Z5106 u87 87) u102 102),(R u16 Z577 16)⟩,⟨Z1203,Z3570,(R (R Z5499 u112 112) u120 120),Z1203⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4051,(R (R Z5718 u96 96) u102 102),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R u65 Z130 65),(R Z2456 u40 40),(R (R Z4974 u87 87) u112 112),(R Z7577 u128 128)⟩,⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R u124 Z3080 124),(R Z5132 u91 91),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,⟨Z1330,Z3639,(R (R Z5553 u87 87) u102 102),Z1330⟩,⟨(R u45 Z1879 45),(R Z4187 u127 127),(R (R Z5770 u100 100) u120 120),(R u45 Z1879 45)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R u49 Z2531 49),(R Z5005 u96 96),(R Z7717 u128 128)⟩,⟨(R Z932 u84 84),(R (R Z3234 u31 31) u61 61),(R (R Z5160 u102 102) u112 112),(R Z932 u84 84)⟩,⟨Z1413,Z3758,(R (R Z5612 u100 100) u112 112),Z1413⟩,⟨Z2186,(R (R Z4515 u96 96) u100 100),Z6505,Z2186⟩⟩,⟨⟨Z499,(R u113 Z2616 113),(R Z5043 u120 120),Z499⟩,⟨(R u20 Z1005 20),Z3335,(R Z5448 u91 91),(R u20 Z1005 20)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z3861,(R (R (R Z5667 u91 91) u100 100) u112 112),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨Z2257,(R Z4671 u127 127),Z6836,Z2257⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u45 Z2334 45),Z4959,(R Z7500 u128 128)⟩,⟨(R u16 Z584 16),(R Z2866 u40 40),(R (R Z5114 u87 87) u127 127),(R u16 Z584 16)⟩,⟨Z1210,Z3589,(R (R (R Z5521 u87 87) u91 91) u96 96),Z1210⟩,⟨Z1730,(R Z4083 u100 100),(R (R (R Z5724 u96 96) u102 102) u127 127),Z1730⟩⟩,⟨⟨(R (R (R Z244 u71 71) u77 77) u85 85),(R u113 Z2510 113),(R Z4982 u102 102),Z7613⟩,⟨(R u16 Z789 16),(R u124 Z3098 124),(R (R Z5138 u96 96) u100 100),(R u16 Z789 16)⟩,⟨Z1353,Z3708,(R (R (R Z5577 u87 87) u112 112) u120 120),Z1353⟩,⟨Z1943,(R Z4351 u112 112),(R (R Z5802 u102 102) u112 112),Z1943⟩⟩,⟨⟨(R Z429 u11 11),(R u113 Z2552 113),(R (R Z5011 u96 96) u127 127),(R Z7731 u128 128)⟩,⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R u62 Z3267 62),(R Z5177 u127 127),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨(R u20 Z1418 20),Z3762,(R Z5634 u120 120),(R u20 Z1418 20)⟩,⟨(R Z2211 u11 11),(R (R Z4534 u96 96) u112 112),(R (R Z6747 u71 71) u128 128),(R Z2211 u11 11)⟩⟩,⟨⟨Z503,(R u113 Z2708 113),(R (R Z5053 u120 120) u127 127),Z503⟩,⟨Z1119,Z3403,(R Z5457 u96 96),Z1119⟩,⟨(R u62 (R u29 Z1504 29) 62),Z3875,(R (R (R Z5679 u91 91) u102 102) u127 127),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u124 Z2271 124),(R (R Z4696 u112 112) u120 120),(R Z6847 u128 128),(R u124 Z2271 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u45 Z2338 45),(R Z4965 u127 127),Z7526⟩,⟨(R u75 Z600 75),(R u62 Z2965 62),Z5121,(R u75 Z600 75)⟩,⟨(R u20 Z1219 20),Z3596,(R (R (R Z5532 u87 87) u96 96) u100 100),(R u20 Z1219 20)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z4103 u112 112),(R (R Z5737 u96 96) u127 127),(R (R Z1760 u100 100) u102 102)⟩⟩,⟨⟨(R u72 Z276 72),(R u113 Z2514 113),(R (R Z4992 u91 91) u100 100),(R Z7642 u128 128)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u62 Z3169 62),(R (R Z5143 u96 96) u112 112),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1358 u89 89) u94 94),Z3718,(R (R Z5594 u91 91) u120 120),(R (R Z1358 u89 89) u94 94)⟩,⟨(R (R u103 (R Z2029 u71 71) 103) u111 111),(R (R Z4403 u87 87) u112 112),(R (R (R Z5810 u102 102) u112 112) u127 127),(R (R u103 (R Z2029 u71 71) 103) u111 111)⟩⟩,⟨⟨Z475,(R u113 Z2558 113),(R Z5022 u102 102),(R Z7836 u128 128)⟩,⟨(R u20 Z991 20),Z3274,(R (R Z5183 u112 112) u120 120),(R u20 Z991 20)⟩,⟨Z1425,Z3773,(R (R Z5649 u120 120) u127 127),Z1425⟩,⟨(R u75 Z2235 75),(R (R Z4551 u96 96) u127 127),Z6803,(R u75 Z2235 75)⟩⟩,⟨⟨(R u79 (R u75 Z539 75) 79),(R u62 Z2748 62),Z5095,(R u79 (R u75 Z539 75) 79)⟩,⟨(R (R Z1142 u85 85) u94 94),Z3495,(R (R Z5463 u96 96) u127 127),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u29 Z1508 29),Z3879,(R (R (R Z5701 u91 91) u112 112) u127 127),(R u29 Z1508 29)⟩,⟨(R u45 Z2301 45),(R Z4909 u91 91),(R Z6868 u128 128),(R u45 Z2301 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11451 ok11451)
