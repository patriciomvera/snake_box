import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 57349) (lf 57349)) (node (lf 8560118005452542083208) (lf 1117024657037197379) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7047028807) (lf 7822320306140008218676) (lf 7047028807) (lf 7047028807)) (lf 132506789404873)) (node (node (lf 110510650499207) (lf 3440987) (lf 110510650499207) (lf 110510650499207)) (node (lf 1482805) (lf 100066161770526) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 8559964864919107715080) (lf 1744981) (lf 1744981)) (lf 17114734831)) (node (node (lf 3422724115) (lf 1080953530431176720) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 139650191573046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 9076473705580984451092) (lf 66526963769417) (lf 66526963769417)) (lf 69827109511271)) (node (node (lf 352291) (lf 1144021518340046878) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 8264952085320225423400) (lf 4228309039) (lf 4228309039)) (node (lf 942147) (lf 101166210285606) (lf 942147) (lf 942147)) (lf 1711436585662906428))) (node (node (node (lf 1204363) (lf 3424565) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 105562780467216) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906183) (lf 8855337975369133785142) (lf 128107668906183) (lf 128107668906183)) (lf 9150666052579048063144)) (node (node (lf 93468018966667) (lf 3228009) (lf 93468018966667) (lf 93468018966667)) (node (lf 134702591025331) (lf 116559507521576) (lf 134702591025331) (lf 134702591025331)) (node (lf 134705007206549) (lf 129751499767816) (lf 134705007206549) (lf 134705007206549)) (lf 132507192107241)) (node (node (lf 98966046916740) (lf 13087653934) (lf 98966046916740) (lf 98966046916740)) (node (lf 136901614297269) (lf 117661971955796) (lf 136901614297269) (lf 136901614297269)) (node (lf 778333) (lf 101165002326036) (lf 778333) (lf 778333)) (lf 136905775440087)) (node (node (lf 125906229502117) (lf 819750800632234030) (lf 125906229502117) (lf 125906229502117)) (node (lf 9371810785588483047582) (lf 9298167911833444024360) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1597603) (lf 127557845188696) (lf 1597603) (lf 1597603)) (lf 140204243271902))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 25841409253391) (lf 8855220860888101011472) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906414733) (lf 9150593972437638709312) (lf 15906414733) (lf 15906414733)) (lf 13429734148749317144620)) (node (node (lf 25840603750407) (lf 3408249) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424645268) (lf 136350985551916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 108860778528776) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 68727329415221)) (node (node (lf 118209782210711) (lf 14227767363) (lf 118209782210711) (lf 118209782210711)) (node (lf 417835) (lf 138554572243056) (lf 417835) (lf 417835)) (node (lf 1843421) (lf 108861718052886) (lf 1843421) (lf 1843421)) (lf 66528440393833)) (node (node (lf 100616656707719) (lf 963870386754863158) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 8265096202707324796972) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 9002893914660080746552) (lf 15906676901) (lf 15906676901)) (lf 3482023))) (node (node (node (lf 10134560903) (lf 3178833) (lf 10134560903) (lf 10134560903)) (node (lf 855780147877691534) (lf 7822320286348798918672) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510157841) (lf 9298167937122211463254) (lf 6510157841) (lf 6510157841)) (lf 15906676909)) (node (node (lf 96217938911367) (lf 3441023) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107957911) (lf 109963242962996) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 127552744914956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104933028021)) (node (node (lf 12819095703) (lf 16912769148) (lf 12819095703) (lf 12819095703)) (node (lf 8389107765) (lf 8855337962174994251806) (lf 8389107765) (lf 8389107765)) (node (lf 1827031) (lf 8560118002699601379364) (lf 1827031) (lf 1827031)) (lf 136905775456473)) (node (node (lf 31338833158153) (lf 963880277192015939) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736542807803314182) (lf 9371765740242601426990) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 127556503011396) (lf 16577847527) (lf 16577847527)) (lf 3211543)))) (node (node (node (node (lf 548875) (lf 3309863) (lf 548875) (lf 548875)) (node (lf 3154485291) (lf 1144046259834699888) (lf 3154485291) (lf 3154485291)) (node (lf 5973286981) (lf 9371846808334429126708) (lf 5973286981) (lf 5973286981)) (lf 128108608430249)) (node (node (lf 110512261111941) (lf 3375457) (lf 110512261111941) (lf 110512261111941)) (node (lf 29140480991253) (lf 117658348077086) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 6789140484234552836104) (lf 64327135043605) (lf 64327135043605)) (lf 140203773485231)) (node (node (lf 14161207443) (lf 1135014318145765392) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 123158187999296) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509769) (lf 9002749779680795328532) (lf 123709622509769) (lf 123709622509769)) (lf 69826975260759)) (node (node (lf 1400995) (lf 1008913530189774888) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 8265006128515753967656) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 118759604551736) (lf 1990885) (lf 1990885)) (lf 139104597410012))) (node (node (node (lf 1597587) (lf 3211577) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 123154966773776) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 8855446061760190873654) (lf 119310502109321) (lf 119310502109321)) (lf 9150666052578913616040)) (node (node (lf 3020005381) (lf 3162479) (lf 3020005381) (lf 3020005381)) (node (lf 134702859493557) (lf 136350717116456) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002018649834406036) (lf 8560117987306438590472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16175186156)) (node (node (lf 116560313360516) (lf 12214255651) (lf 116560313360516) (lf 116560313360516)) (node (lf 106115288703145) (lf 138552693194836) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827037) (lf 118757188632596) (lf 1827037) (lf 1827037)) (lf 140204310421687)) (node (node (lf 8412490009117514285188) (lf 1135014320159031342) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 8264952087519248678956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 129757942218856) (lf 7047258181) (lf 7047258181)) (lf 1148553160883421374))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 11142112669538808283150) (lf 9150395787665754980368) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15839297676) (lf 8855401035659521736776) (lf 15839297676) (lf 15839297676)) (lf 132507057873069)) (node (node (lf 9961448981879765196810) (lf 3187075) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65424767508519) (lf 100067235512366) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415315) (lf 9076842994153359736840) (lf 135804250415315) (lf 135804250415315)) (lf 68727329300533)) (node (node (lf 963870385950048390) (lf 14362001475) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548459) (lf 139654889193596) (lf 1548459) (lf 1548459)) (node (lf 2072797) (lf 91270471270436) (lf 2072797) (lf 2072797)) (lf 66528440164409)) (node (node (lf 6715398561535624495238) (lf 1008913531129298998) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953940559313576148996) (lf 8855401020266358947884) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041038983332) (lf 118759604551736) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211529))) (node (node (node (lf 11208351879) (lf 3342675) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 9371846788543219826704) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 184724396507152) (lf 9372081014206750490710) (lf 184724396507152) (lf 184724396507152)) (lf 69826572574823)) (node (node (lf 6420178585566483398790) (lf 1335363) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101717107859607) (lf 131953475846196) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 127552744914956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139104664461525)) (node (node (lf 12953313425) (lf 17046986878) (lf 12953313425) (lf 12953313425)) (node (lf 12953559221) (lf 8265105202209998159902) (lf 12953559221) (lf 12953559221)) (node (lf 1826975) (lf 118758262374436) (lf 1826975) (lf 1826975)) (lf 136905641238713)) (node (node (lf 10920940896786378424328) (lf 1080980466318344259) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15503794375) (lf 9298059828740921819182) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 9076843028238220197958) (lf 16577781927) (lf 16577781927)) (lf 3440925)))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 1144052854756982908) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 8855446060660679245876) (lf 57729259970569) (lf 57729259970569)) (lf 136904835899593)) (node (node (lf 900812293645844612) (lf 3514795) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64325255864357) (lf 138549069316126) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 6789149491433807593480) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16040911023)) (node (node (lf 3556941843) (lf 13087522846) (lf 3556941843) (lf 3556941843)) (node (lf 66524279136297) (lf 139650862661696) (lf 66524279136297) (lf 66524279136297)) (node (lf 136904298930389) (lf 9076545763175022510100) (lf 136904298930389) (lf 136904298930389)) (lf 113039213253971786519593046)) (node (node (lf 88255274378863047984037892) (lf 954857689941966892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 9298059825442386935848) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 135252279214136) (lf 1990887) (lf 1990887)) (lf 1139544861982818492))) (node (node (node (lf 2483134469) (lf 3506491) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 139647641436176) (lf 130303739076749) (lf 130303739076749)) (node (lf 972888033719779464) (lf 9298239977124063477814) (lf 972888033719779464) (lf 972888033719779464)) (lf 16040943787)) (node (node (lf 11610988683) (lf 3482023) (lf 11610988683) (lf 11610988683)) (node (lf 103915996881045) (lf 98967589650476) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 7305793433487435923464) (lf 1761367) (lf 1761367)) (lf 16577896691)) (node (node (lf 30238650327047) (lf 12886237248) (lf 30238650327047) (lf 30238650327047)) (node (lf 864792845495992488) (lf 136353804124246) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810525) (lf 9002749780780306956310) (lf 1810525) (lf 1810525)) (lf 140204310192311)) (node (node (lf 30239724216359) (lf 963869287243235380) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575609) (lf 8264961094718503436332) (lf 12953575609) (lf 12953575609)) (node (lf 7852564517) (lf 130857722298476) (lf 7852564517) (lf 7852564517)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 3211591) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 7822239221555506102288) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14966907023) (lf 8265105231896812109908) (lf 14966907023) (lf 14966907023)) (lf 139104396091621)) (node (node (lf 96216999387271) (lf 3416479) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424633258007) (lf 117659421818926) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415303) (lf 135249057988616) (lf 135804250415303) (lf 135804250415303)) (lf 139104933028083)) (node (node (lf 156136825651220) (lf 15033172035) (lf 156136825651220) (lf 156136825651220)) (node (lf 104466222563498) (lf 8855211861385427648542) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510338079) (lf 101166076067876) (lf 6510338079) (lf 6510338079)) (lf 13872496543863466164312)) (node (node (lf 8486322024707295297670) (lf 1135007172595253302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369576645) (lf 9298167914032467279916) (lf 15369576645) (lf 15369576645)) (node (lf 7449927719) (lf 134152767569976) (lf 7449927719) (lf 7449927719)) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3539285) (lf 13356032135) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 9298239956233342550032) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438002440724053245970) (lf 9372063005305799114848) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 13503521126143666995246)) (node (node (lf 1140973577) (lf 878288798419763216) (lf 1140973577) (lf 1140973577)) (node (lf 135801968418983) (lf 105565330604086) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106603593) (lf 127552879132686) (lf 48934106603593) (lf 48934106603593)) (lf 9298276040563618513108)) (node (node (lf 12886196368) (lf 963857187447791646) (lf 12886196368) (lf 12886196368)) (node (lf 16980091061) (lf 9298167906335885885470) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348696) (lf 101166210285606) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1121531563521933496)) (node (node (lf 128105521160359) (lf 1117010366271782998) (lf 128105521160359) (lf 128105521160359)) (node (lf 14430036103) (lf 9371909855430677545006) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642281) (lf 135253218738246) (lf 66528037642281) (lf 66528037642281)) (lf 3359007)))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 94567664025616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527523827993837576) (lf 9150666023434607001652) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 136905372803241)) (node (node (lf 5033287691) (lf 3228003) (lf 5033287691) (lf 5033287691)) (node (lf 93091568025198314593337380) (lf 98967321215016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007239381) (lf 107761266884616) (lf 134705007239381) (lf 134705007239381)) (lf 7584211053)) (node (node (lf 5704687637) (lf 13087637548) (lf 5704687637) (lf 5704687637)) (node (lf 66524816023593) (lf 131954818023496) (lf 66524816023593) (lf 66524816023593)) (node (lf 1117015867454570708) (lf 130851816718356) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 136905775538359)) (node (node (lf 95119098552453) (lf 1008913530458210348) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325175) (lf 8265105207707556298792) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 127556503011396) (lf 1925315) (lf 1925315)) (lf 1720444884563509310))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674252) (lf 7822194185559232315408) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296242312) (lf 8855392024062220468288) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 68726792478765)) (node (node (lf 774698310208405636) (lf 3309941) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424759972) (lf 116559775957036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 107761266884616) (lf 65426915254295) (lf 65426915254295)) (lf 16577880243)) (node (node (lf 100615985488019) (lf 13422362691) (lf 100615985488019) (lf 100615985488019)) (node (lf 1116998273120764072) (lf 136354475212896) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 8389369941) (lf 135249997512726) (lf 8389369941) (lf 8389369941)) (lf 9150697582724241866934)) (node (node (lf 88859811120685952352403462) (lf 1116991674574110772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 9298023798844391161900) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1998964) (lf 15638241477) (lf 15638241477)) (lf 3318163))) (node (node (node (lf 2617434119) (lf 3539273) (lf 2617434119) (lf 2617434119)) (node (lf 105015105872015) (lf 7822284257551779889168) (lf 105015105872015) (lf 105015105872015)) (node (lf 15973531790) (lf 9298167936022699835476) (lf 15973531790) (lf 15973531790)) (lf 139104396091565)) (node (node (lf 11745239183) (lf 3539325) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 138550143057966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 91268860657676) (lf 118211661586583) (lf 118211661586583)) (lf 139104664576181)) (node (node (lf 1288063580368977934) (lf 16107724912) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 532541) (lf 7379508364282998194206) (lf 532541) (lf 532541)) (node (lf 15101321431) (lf 129753378816036) (lf 15101321431) (lf 15101321431)) (lf 13872496542763149099064)) (node (node (lf 57727112241189) (lf 954868679756505152) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369543813) (lf 7379508373079091216430) (lf 15369543813) (lf 15369543813)) (node (lf 16040927463) (lf 108864805060676) (lf 16040927463) (lf 16040927463)) (lf 3293455))) (node (node (node (lf 79791760605864921497911300) (lf 3490135) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282388627) (lf 92369580261406) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 76974940848136) (lf 16309215443) (lf 16309215443)) (lf 132507192090799)) (node (node (lf 9731956873) (lf 900827137522073616) (lf 9731956873) (lf 9731956873)) (node (lf 7010591510958326464662) (lf 123157516910646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 6051207677487115059220) (lf 66526426882121) (lf 66526426882121)) (lf 9298262528114529304756)) (node (node (lf 15033958544) (lf 1134993975838007326) (lf 15033958544) (lf 15033958544)) (node (lf 4362592311) (lf 7822194198753371848744) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 135251071254566) (lf 843877) (lf 843877)) (lf 1121530463204868280)) (node (node (lf 128105521160329) (lf 1144031961552699459) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964805) (lf 9371954891426951331886) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751456828358694338600) (lf 135254426697816) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490079))))) (node (node (node (node (node (lf 548869) (lf 3309861) (lf 548869) (lf 548869)) (node (lf 1044936279962468488) (lf 1117024662070427760) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 4899528713) (lf 7896107282434980642868) (lf 4899528713) (lf 4899528713)) (lf 132506789404841)) (node (node (lf 110512261111943) (lf 3490139) (lf 110512261111943) (lf 110512261111943)) (node (lf 31339638579237) (lf 105563719991326) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610181) (lf 82472499068936) (lf 64327403610181) (lf 64327403610181)) (lf 140203907735727)) (node (node (lf 10134659219) (lf 1080971122617221136) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 109964048269376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 6125057704176870785044) (lf 123709622509781) (lf 123709622509781)) (lf 69827109511255)) (node (node (lf 417827) (lf 774711505823563816) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 7379517376979811090472) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 118758396592166) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1711436585126035516))) (node (node (node (lf 1335435) (lf 3359031) (lf 1335435) (lf 1335435)) (node (lf 11068316684945203691532) (lf 109960827043856) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119310502125705) (lf 9298059833138968330294) (lf 119310502125705) (lf 119310502125705)) (lf 8855486620552901755048)) (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 117659019165736) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 130851011411976) (lf 134704470204565) (lf 134704470204565)) (lf 132507124990184)) (node (node (lf 116558232961156) (lf 12080021539) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288719529) (lf 123159530176596) (lf 106115288719529) (lf 106115288719529)) (node (lf 761939) (lf 7305793440084505690132) (lf 761939) (lf 761939)) (lf 136905775440055)) (node (node (lf 125906229436549) (lf 1008901984982138926) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 9371954888128416448552) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 130856380121176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 140204243271870))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 61026049810471) (lf 9297942718657935556624) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906611341) (lf 9371954901322555981888) (lf 15906611341) (lf 15906611341)) (lf 13429788191944845590572)) (node (node (lf 81604190059559036492267526) (lf 3424633) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1499191) (lf 138550008840236) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 8560262102494514708488) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727597867093)) (node (node (lf 819742003734659206) (lf 14228676692) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414164371881738282) (lf 139654083887216) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16980386013) (lf 127553416003606) (lf 16980386013) (lf 16980386013)) (lf 66528440393817)) (node (node (lf 127005875314855) (lf 1008906378532012067) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728707) (lf 8855392013067104190508) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 107764488110136) (lf 16443547845) (lf 16443547845)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 3211601) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260774) (lf 8855337954478412857360) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583899665) (lf 9371954913417183887446) (lf 7583899665) (lf 7583899665)) (lf 16980484269)) (node (node (lf 10671480967) (lf 3473791) (lf 10671480967) (lf 10671480967)) (node (lf 135802102669491) (lf 116560312827956) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191327264458147414166) (lf 130851279847436) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905641205973)) (node (node (lf 14966579351) (lf 16912449603) (lf 14966579351) (lf 14966579351)) (node (lf 499757) (lf 9150485867354883948574) (lf 499757) (lf 499757)) (node (lf 17114587351) (lf 101166076067876) (lf 17114587351) (lf 17114587351)) (lf 136905775456441)) (node (node (lf 57728185999397) (lf 1080973874818842696) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 8265006131814288850990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 129755526299716) (lf 16040911047) (lf 16040911047)) (lf 3277079)))) (node (node (node (node (lf 548883) (lf 3326247) (lf 548883) (lf 548883)) (node (lf 3154468875) (lf 1135043456478969976) (lf 3154468875) (lf 3154468875)) (node (lf 7047028805) (lf 8265096207105371308084) (lf 7047028805) (lf 7047028805)) (lf 136905372803301)) (node (node (lf 110512261177481) (lf 3408225) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987412517) (lf 123155906297886) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 8560027915313891016712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16040943791)) (node (node (lf 14161436819) (lf 1144003925214478352) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136309) (lf 131954281152576) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904298930391) (lf 91269397528596) (lf 136904298930391) (lf 136904298930391)) (lf 69826975260727)) (node (node (lf 1466531) (lf 1134999476013858856) (lf 1466531) (lf 1466531)) (node (lf 8523341855) (lf 8855301938875533361192) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 127555697705016) (lf 1876163) (lf 1876163)) (lf 139104597409980))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 131951059927056) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 9150593966940080570422) (lf 128106595131529) (lf 128106595131529)) (lf 7449976939)) (node (node (lf 9887652990688889487364) (lf 3244399) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101716973625493) (lf 138549740404776) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 9002839845076273135624) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16175186152)) (node (node (lf 1237015) (lf 12215148598) (lf 1237015) (lf 1237015)) (node (lf 136902151184565) (lf 139652204838996) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810643) (lf 127553281785876) (lf 1810643) (lf 1810643)) (lf 135805995245751)) (node (node (lf 8412526037914533249156) (lf 819754099167117364) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223028284) (lf 9297969755648862617644) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258149) (lf 130857453863016) (lf 7047258149) (lf 7047258149)) (lf 3162371))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594852390) (lf 9297969740255699828752) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15839494284) (lf 9298122893429356281928) (lf 15839494284) (lf 15839494284)) (lf 16980484331)) (node (node (lf 9961448981879765196806) (lf 3219847) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 65424767508503) (lf 105564793733166) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748119) (lf 127552476479496) (lf 119311441748119) (lf 119311441748119)) (lf 68727329169461)) (node (node (lf 963870386419851398) (lf 14362894422) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564851) (lf 8264898036627138740254) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 6789149506826970382372) (lf 1826911) (lf 1826911)) (lf 66528306077753)) (node (node (lf 8486322024707362447522) (lf 1080963977066709046) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115941660810297348) (lf 9371909854331165917228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 127555697705016) (lf 7986815079) (lf 7986815079)) (lf 3227913))) (node (node (node (lf 13355835527) (lf 3375445) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 8855391997673941401616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 184725470248976) (lf 9150666047623862812768) (lf 184725470248976) (lf 184725470248976)) (lf 69826572574767)) (node (node (lf 1187857) (lf 10939924496) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 136351522422836) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 91268994875406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664461493)) (node (node (lf 15100797073) (lf 17046683715) (lf 15100797073) (lf 15100797073)) (node (lf 12953559213) (lf 9371909846634584522782) (lf 12953559213) (lf 12953559213)) (node (lf 17114587295) (lf 127554355527716) (lf 17114587295) (lf 17114587295)) (lf 136905641107641)) (node (node (lf 101716168335525) (lf 1117009266760155220) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512007) (lf 7896161322331974303790) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 127556637229126) (lf 15503777959) (lf 15503777959)) (lf 3473693)))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 1144052856904466556) (lf 15772000427) (lf 15772000427)) (node (lf 7047159881) (lf 9150593965840568942644) (lf 7047159881) (lf 7047159881)) (lf 136904835899561)) (node (node (lf 900812294115631238) (lf 3539297) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 64325255864341) (lf 139648580960286) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307530437) (lf 8560036922513145774088) (lf 119311307530437) (lf 119311307530437)) (lf 17114718383)) (node (node (lf 5704425491) (lf 11275624488) (lf 5704425491) (lf 5704425491)) (node (lf 35737953542185) (lf 116561655005256) (lf 35737953542185) (lf 35737953542185)) (node (lf 136903762026697) (lf 101165002326036) (lf 136903762026697) (lf 136903762026697)) (lf 113038991888536552793096246)) (node (node (lf 88255274414891845003001860) (lf 963864889196724268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114341567) (lf 9371846801737359360040) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 1507384) (lf 1892547) (lf 1892547)) (lf 2089087))) (node (node (node (lf 4630618117) (lf 3522875) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 9371657637358869921808) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044945627757707400) (lf 8855337980866691924032) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 130857723322538)) (node (node (lf 9731940485) (lf 3539313) (lf 9731940485) (lf 9731940485)) (node (lf 134702859460773) (lf 100067101294636) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254355) (lf 7969876220142187741192) (lf 65426915254355) (lf 65426915254355)) (lf 16443662547)) (node (node (lf 47830836371463) (lf 12885450816) (lf 47830836371463) (lf 47830836371463)) (node (lf 1116998273120780468) (lf 138552827412566) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510321749) (lf 9076536757075279380502) (lf 6510321749) (lf 6510321749)) (lf 9372063017957968363734)) (node (node (lf 30239724199943) (lf 1008905283517022260) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953559225) (lf 9297978762848117375020) (lf 12953559225) (lf 12953559225)) (node (lf 6778560549) (lf 1933420) (lf 6778560549) (lf 6778560549)) (lf 3227907))) (node (node (node (lf 1543626759) (lf 3293511) (lf 1543626759) (lf 1543626759)) (node (lf 96218744414351) (lf 9150404794865009737744) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040648847) (lf 9371909876321398472788) (lf 16040648847) (lf 16040648847)) (lf 16175177957)) (node (node (lf 9731956871) (lf 3441021) (lf 9731956871) (lf 9731956871)) (node (lf 65424633159703) (lf 123156980039726) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 6789041407241773760524) (lf 119311441649815) (lf 119311441649815)) (lf 136905641320661)) (node (node (lf 156136825651212) (lf 15033983072) (lf 156136825651212) (lf 156136825651212)) (node (lf 1548349) (lf 9371720695450234617886) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 108862657576996) (lf 8523604055) (lf 8523604055)) (lf 13872496543863466164280)) (node (node (lf 1384489) (lf 1144014371850010678) (lf 1384489) (lf 1384489)) (node (lf 13490495621) (lf 9371954890327439704108) (lf 13490495621) (lf 13490495621)) (node (lf 7986798663) (lf 135252279214136) (lf 7986798663) (lf 7986798663)) (lf 3162383))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 9298275985030361579536) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 9298276037806919712880) (lf 14430150867) (lf 14430150867)) (lf 13503584176538450182190)) (node (node (lf 1140957193) (lf 774708755769425936) (lf 1140957193) (lf 1140957193)) (node (lf 135801968418967) (lf 109963377180726) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426882133) (lf 129751902421006) (lf 66526426882133) (lf 66526426882133)) (lf 9298276040563618513076)) (node (node (lf 15033680016) (lf 963877533244899358) (lf 15033680016) (lf 15033680016)) (node (lf 16980091053) (lf 9371954882630858309662) (lf 16980091053) (lf 16980091053)) (node (lf 15101321433) (lf 107763280150566) (lf 15101321433) (lf 15101321433)) (lf 1121531563521802424)) (node (node (lf 128104447402121) (lf 1135024764781297750) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486466154191170060422) (lf 8855446057362144362542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129453998121) (lf 9076843038133824847960) (lf 62129453998121) (lf 62129453998121)) (lf 3408159)))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 95667175669776) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 9372080995515052818484) (lf 119310502125765) (lf 119310502125765)) (lf 132506789159081)) (node (node (lf 9597722763) (lf 3260771) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 100066832859176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 108860778528776) (lf 134704738771141) (lf 134704738771141)) (lf 7584211049)) (node (node (lf 10182981059645083369476) (lf 11677319203) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11511308769138242388008) (lf 136352864600136) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1117012018962530504) (lf 134150351650836) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 140204444672231)) (node (node (lf 125905692598437) (lf 1135001675037114412) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 8855401018067335692328) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 1605700) (lf 1925283) (lf 1925283)) (lf 1720444884026638398))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 6715398548333900709904) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1486246156182241290) (lf 8265105220901695832128) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 68727060930661)) (node (node (lf 1171471) (lf 3211639) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 117659287601196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 7969885227341442498568) (lf 65426781003799) (lf 65426781003799)) (lf 16309182643)) (node (node (lf 118208171532435) (lf 13423370312) (lf 118208171532435) (lf 118208171532435)) (node (lf 516157) (lf 138553498501216) (lf 516157) (lf 516157)) (node (lf 761941) (lf 1228822) (lf 761941) (lf 761941)) (lf 9372063017957162926262)) (node (node (lf 100617059377319) (lf 1135006073083625524) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 7822320301741961707564) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 2015350) (lf 15638241445) (lf 15638241445)) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3195211) (lf 4764917767) (lf 4764917767)) (node (lf 131404458746023) (lf 9150449830861283524624) (lf 131404458746023) (lf 131404458746023)) (node (lf 15973728398) (lf 9371954912317672259668) (lf 15973728398) (lf 15973728398)) (lf 16175177901)) (node (node (lf 96217938911371) (lf 3359103) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104703966975552176150) (lf 139649654702126) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164759) (lf 6789149493632830849036) (lf 135804116164759) (lf 135804116164759)) (lf 134706483601589)) (node (node (lf 1288081174635470870) (lf 16644333688) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8389140541) (lf 8264952079822667284510) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 130852890460196) (lf 1843423) (lf 1843423)) (lf 136905775554793)) (node (node (lf 31338833174537) (lf 963875879145463872) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377182341) (lf 8264952088618760306734) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577798375) (lf 8560262135479863541828) (lf 16577798375) (lf 16577798375)) (lf 3195157))) (node (node (node (lf 9740205152083120300038) (lf 3539287) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16308953267) (lf 94568603549726) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 7231790284410349322248) (lf 14430134419) (lf 14430134419)) (lf 140203907735783)) (node (node (lf 9731940489) (lf 954852740864573456) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 131953610063926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 6124994653782087483412) (lf 53332287332425) (lf 53332287332425)) (lf 9298276040562678857908)) (node (node (lf 1335331) (lf 1135014319085289502) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 7895981175048344272936) (lf 4362592303) (lf 4362592303)) (node (lf 827459) (lf 1359910) (lf 827459) (lf 827459)) (lf 2072701)) (node (node (lf 828755251310133384) (lf 1144031966183538774) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259987013) (lf 7379517383576880857140) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487591464) (lf 135255500439656) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3522847))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 90119) (lf 90119)) (node (lf 1044936279962452104) (lf 1135039055815114819) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933166964745) (lf 8265042163909842763828) (lf 48933166964745) (lf 48933166964745)) (lf 136904835915977)) (node (node (lf 92918464454789) (lf 3539291) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339638579221) (lf 109961766567966) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 6125057697579801018376) (lf 48933972254741) (lf 48933972254741)) (lf 16175194287)) (node (node (lf 14161191059) (lf 1116982327450206224) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 116561118134336) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 90169885884436) (lf 119311441764553) (lf 119311441764553)) (lf 69827109511223)) (node (node (lf 1351843) (lf 810740302842593320) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 8264961092519480180776) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 107764488110136) (lf 1892581) (lf 1892581)) (lf 14020088509751603462204))) (node (node (node (lf 1597579) (lf 3424567) (lf 1597579) (lf 1597579)) (node (lf 11068532865973856059428) (lf 116557896908816) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147913) (lf 8265096208204882935862) (lf 128106595147913) (lf 128106595147913)) (lf 9150634525732254580904)) (node (node (lf 3020005387) (lf 3195245) (lf 3020005387) (lf 3020005387)) (node (lf 103916265447589) (lf 123156577386536) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 1114120) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507124990184)) (node (node (lf 116560313360530) (lf 12080930868) (lf 116560313360530) (lf 116560313360530)) (node (lf 136902151184567) (lf 131955623329876) (lf 136902151184567) (lf 136902151184567)) (node (lf 778323) (lf 9002893894868871446548) (lf 778323) (lf 778323)) (lf 136905775308983)) (node (node (lf 6641602578041397330052) (lf 1008913530592428078) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702584) (lf 7379481350381815316524) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 134154915053656) (lf 1876069) (lf 1876069)) (lf 140204243140798))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 61026049810447) (lf 7379508356586416799760) (lf 61026049810447) (lf 61026049810447)) (node (lf 15839494340) (lf 8855392028460266979400) (lf 15839494340) (lf 15839494340)) (lf 139104396091627)) (node (node (lf 9961376916589078724614) (lf 3449251) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 31339772796967) (lf 139649520484396) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215052822) (lf 9076770936559321677832) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 68727597867061)) (node (node (lf 963857191810515078) (lf 14362001443) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564861) (lf 138555109113976) (lf 1564861) (lf 1564861)) (node (lf 1810645) (lf 129752439291926) (lf 1810645) (lf 1810645)) (lf 66528440393785)) (node (node (lf 100617059360903) (lf 1008906383028650038) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 9371900847131911159852) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 9076689898154307928120) (lf 16443547813) (lf 16443547813)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3244369) (lf 13355786375) (lf 13355786375)) (node (lf 1071952929991475342) (lf 9150485859658302554128) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7584096273) (lf 9372026971011221946454) (lf 7584096273) (lf 7584096273)) (lf 9298240007368016167084)) (node (node (lf 11745222791) (lf 3506559) (lf 11745222791) (lf 11745222791)) (node (lf 105015777091735) (lf 117659824472116) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 1146892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905641205941)) (node (node (lf 12819095695) (lf 16913031292) (lf 12819095695) (lf 12819095695)) (node (lf 8389107757) (lf 9298059819944828796958) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 7305793448880598712356) (lf 14967038111) (lf 14967038111)) (lf 136905775325369)) (node (node (lf 57727112224777) (lf 1135017065582231619) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736550504384708614) (lf 7822320302841473335342) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 8560262136579375169606) (lf 16040911015) (lf 16040911015)) (lf 3375389)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7181033515) (lf 1144050655733727352) (lf 7181033515) (lf 7181033515)) (node (lf 4899512329) (lf 8265105214304626065460) (lf 4899512329) (lf 4899512329)) (lf 132506789388489)) (node (node (lf 756683911430455428) (lf 3440993) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 64324987412501) (lf 131951999451166) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762089264516544363790356) (lf 90169080578056) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114718439)) (node (node (lf 945853788350218387) (lf 10940039198) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 35737953558569) (lf 136352327729216) (lf 35737953558569) (lf 35737953558569)) (node (lf 136903762043081) (lf 6789149498030877360148) (lf 136903762043081) (lf 136903762043081)) (lf 69826975162455)) (node (node (lf 1351717) (lf 810742501865848876) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 7896107275837910876200) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 129754720993336) (lf 1876131) (lf 1876131)) (lf 139104597278908))) (node (node (node (lf 4630585349) (lf 3391803) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 136349106503696) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906121) (lf 9298167919530025418806) (lf 128107668906121) (lf 128107668906121)) (lf 16040960235)) (node (node (lf 95117487743115) (lf 3285391) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025317) (lf 139649252048936) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 9076626821371245559816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16175169768)) (node (node (lf 30238650327059) (lf 12214362166) (lf 30238650327059) (lf 30238650327059)) (node (lf 136901614280873) (lf 123159664394326) (lf 136901614280873) (lf 136901614280873)) (node (lf 1827027) (lf 134150351650836) (lf 1827027) (lf 1827027)) (lf 140204310323415)) (node (node (lf 8412526040113556504708) (lf 864790088998453300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028280) (lf 9371756731943835041836) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852630117) (lf 134155988795496) (lf 7852630117) (lf 7852630117)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 3342661) (lf 1006706695) (lf 1006706695)) (node (lf 11142328842320922066958) (lf 9371756716550672252944) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 129757137633420) (lf 9150666034429723279432) (lf 129757137633420) (lf 129757137633420)) (lf 139104127639725)) (node (node (lf 96216999387275) (lf 3375485) (lf 96216999387275) (lf 96216999387275)) (node (lf 30239992635415) (lf 109962840309806) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881991) (lf 129751499767816) (lf 122610110881991) (lf 122610110881991)) (lf 112434528969722038816768052)) (node (node (lf 156134677839884) (lf 15033172003) (lf 156134677839884) (lf 156134677839884)) (node (lf 1564843) (lf 7379472335485979164702) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 8560036937906308562980) (lf 6510338135) (lf 6510338135)) (lf 66528305946681)) (node (node (lf 8486285992611741450374) (lf 1080971125167358006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565910645915652) (lf 8855446056262632734764) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 129754720993336) (lf 7047274567) (lf 7047274567)) (lf 3178765))) (node (node (node (lf 11208417415) (lf 3391829) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 9298113855443775946768) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9372026976508780085344) (lf 1728595) (lf 1728595)) (lf 69826438324271)) (node (node (lf 9346855575561) (lf 9664225296) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669463) (lf 138550545711156) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 101164599672846) (lf 1777753) (lf 1777753)) (lf 139104664330421)) (node (node (lf 15101075615) (lf 17047249022) (lf 15101075615) (lf 15101075615)) (node (lf 16980123837) (lf 8855446048566051340318) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 129753378816036) (lf 1843297) (lf 1843297)) (lf 136904835801273)) (node (node (lf 92919941079177) (lf 1135023665269669972) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023060679) (lf 8265096203806836424750) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 129755660517446) (lf 1908841) (lf 1908841)) (lf 3490077)))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 86871082516496) (lf 11745452171) (lf 11745452171)) (node (lf 5973286921) (lf 9298167918430513791028) (lf 5973286921) (lf 5973286921)) (lf 128108474212521)) (node (node (lf 900812294115631236) (lf 3162467) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64324987297813) (lf 94569274638376) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771155) (lf 91268592222216) (lf 134704738771155) (lf 134704738771155)) (lf 9372026984762366017710)) (node (node (lf 3556941829) (lf 11544059948) (lf 3556941829) (lf 3556941829)) (node (lf 66524816023605) (lf 117661166649416) (lf 66524816023605) (lf 66524816023605)) (node (lf 136904298930377) (lf 118757188632596) (lf 136904298930377) (lf 136904298930377)) (lf 140204444672243)) (node (node (lf 88255274414894044026257412) (lf 1008900880973791267) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 8265096200508301541416) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 108864805060676) (lf 1892515) (lf 1892515)) (lf 1720444884563640414))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674276) (lf 7822176171160722800656) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262138234951729288) (lf 9298059838636526469184) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1941613)) (node (node (lf 11611021453) (lf 3195253) (lf 11611021453) (lf 11611021453)) (node (lf 134702322458773) (lf 105564659515436) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 8560172030501967134728) (lf 65426915254343) (lf 65426915254343)) (lf 16443662515)) (node (node (lf 47832447049751) (lf 13422362659) (lf 47832447049751) (lf 47832447049751)) (node (lf 1116994424628740264) (lf 139652339056726) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8389402717) (lf 91269531746326) (lf 8389402717) (lf 8389402717)) (lf 9372063017957968363702)) (node (node (lf 56628540203047) (lf 1008913530995081268) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115624304824) (lf 7822284272944942678060) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 1949806) (lf 15906709733) (lf 15906709733)) (lf 3260675))) (node (node (node (lf 2617368583) (lf 3342663) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 9297978747454954586128) (lf 131403384971431) (lf 131403384971431)) (node (lf 15973728454) (lf 8855446078252865290324) (lf 15973728454) (lf 15973728454)) (lf 132507057823917)) (node (node (lf 96217938927759) (lf 3473789) (lf 96217938927759) (lf 96217938927759)) (node (lf 93694038668630720082395158) (lf 131953073193006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415255) (lf 82472767504396) (lf 135804250415255) (lf 135804250415255)) (lf 136905641320629)) (node (node (lf 1279072875734794252) (lf 16107462768) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4362575925) (lf 7379481342685233922078) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 118758262374436) (lf 6376054815) (lf 6376054815)) (lf 13872496543863466033208)) (node (node (lf 31338833174565) (lf 1144021519950659638) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369674949) (lf 9298239971626505338924) (lf 15369674949) (lf 15369674949)) (node (lf 7986798631) (lf 7969885260326791331908) (lf 7986798631) (lf 7986798631)) (lf 3211535))) (node (node (node (lf 40134926016521) (lf 3408215) (lf 40134926016521) (lf 40134926016521)) (node (lf 12148170899) (lf 9372062961325334003728) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 9372063014101892137072) (lf 16309199059) (lf 16309199059)) (lf 140203907735787)) (node (node (lf 79724190736521) (lf 810737552788455440) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505322663) (lf 116560447045686) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 1163278) (lf 53332287348809) (lf 53332287348809)) (lf 9298276040563618382004)) (node (node (lf 15033958558) (lf 1080971123556745246) (lf 15033958558) (lf 15033958558)) (node (lf 1135012671898681516) (lf 9372026940224896368670) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101305049) (lf 118758396592166) (lf 15101305049) (lf 15101305049)) (lf 9187586568371679461560)) (node (node (lf 128105521160357) (lf 1135024762163740739) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 9150593962542034059310) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 127557845188696) (lf 66527500509225) (lf 66527500509225)) (lf 3440927)))) (node (node (node (node (lf 1335431) (lf 3277107) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 98965710602256) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147973) (lf 8265006136212335362102) (lf 128106595147973) (lf 128106595147973)) (lf 136904835670185)) (node (node (lf 11476770955) (lf 3309923) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740197) (lf 105564391079976) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 118756383326216) (lf 119311307415701) (lf 119311307415701)) (lf 7584194665)) (node (node (lf 117110136283283) (lf 11678277678) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719541) (lf 138551887888456) (lf 106115288719541) (lf 106115288719541)) (node (lf 1117015867454570696) (lf 1212436) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 140204444672215)) (node (node (lf 99517145063557) (lf 1144008874291871788) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325167) (lf 8855446054063609479208) (lf 17114325167) (lf 17114325167)) (node (lf 1990851) (lf 127556637229126) (lf 1990851) (lf 1990851)) (lf 14093884494345342271550))) (node (node (node (lf 11074084997) (lf 3473729) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763625100) (lf 7084333429808762830864) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906611397) (lf 8855401031261475225664) (lf 15906611397) (lf 15906611397)) (lf 68727060930605)) (node (node (lf 25840603766799) (lf 3252619) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002839869819446395028) (lf 123156845821996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 8560181037701221892104) (lf 65426780905495) (lf 65426780905495)) (lf 1108019665060905138)) (node (node (lf 100615985488007) (lf 14227767331) (lf 100615985488007) (lf 100615985488007)) (node (lf 516147) (lf 139653010145376) (lf 516147) (lf 516147)) (node (lf 1024093) (lf 101165136543766) (lf 1024093) (lf 1024093)) (lf 9372058511608756486326)) (node (node (lf 96218610196615) (lf 1144013272338382900) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 8855337969871575646252) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 7305793459875714990136) (lf 16443613413) (lf 16443613413)) (lf 3416479))) (node (node (node (lf 4765048839) (lf 3244363) (lf 4765048839) (lf 4765048839)) (node (lf 131403384938639) (lf 9298023783451228373008) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783495310) (lf 9372026969911710318676) (lf 130856783495310) (lf 130856783495310)) (lf 16980484325)) (node (node (lf 10671480971) (lf 3383707) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407757334) (lf 100067638165556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653068487) (lf 91268860657676) (lf 135804653068487) (lf 135804653068487)) (lf 139104933028069)) (node (node (lf 1288081174635470862) (lf 16643981379) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4094074925) (lf 7822239229252087496734) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 1343524) (lf 17114603743) (lf 17114603743)) (lf 136905775554777)) (node (node (lf 57728185999399) (lf 1080969471201927232) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 7379517380278345973806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 118760409858116) (lf 15638257863) (lf 15638257863)) (lf 3277077))) (node (node (node (lf 9740205152083120300036) (lf 3359067) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16308920467) (lf 95668115193886) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 7305577260705321746440) (lf 16309182611) (lf 16309182611)) (lf 16175194343)) (node (node (lf 79724123619464) (lf 963859940119330832) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925142) (lf 136351656640566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 6789077440436839301140) (lf 66526963769429) (lf 66526963769429)) (lf 2023543)) (node (node (lf 303139) (lf 1144003926154002462) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 8264916056523206393896) (lf 4362592287) (lf 4362592287)) (node (lf 843843) (lf 7231952430489609371686) (lf 843843) (lf 843843)) (lf 1711436585663037532)) (node (node (lf 1044936279962468516) (lf 1135030262339436640) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 40136939708425) (lf 8264961099116549947444) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205353373736) (lf 134156257230956) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195173))))) (node (node (node (node (node (lf 548871) (lf 3227943) (lf 548871) (lf 548871)) (node (lf 1400875) (lf 1135039060579942512) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 9298059832039456702516) (lf 57729259986953) (lf 57729259986953)) (lf 136904835915945)) (node (node (lf 110510650499205) (lf 3318163) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325255864371) (lf 116558836432926) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610133) (lf 90169080578056) (lf 64327403610133) (lf 64327403610133)) (lf 17114718443)) (node (node (lf 12013723795) (lf 1134996725959720976) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 117660629778496) (lf 35737953558581) (lf 35737953558581)) (node (lf 136903762043093) (lf 8560027921910960783380) (lf 136903762043093) (lf 136903762043093)) (lf 66528440148023)) (node (node (lf 1368227) (lf 819747502097350696) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 8855256902879259574312) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 108863999754296) (lf 1925349) (lf 1925349)) (lf 139104664527037))) (node (node (node (lf 1335443) (lf 3473719) (lf 1335443) (lf 1335443)) (node (lf 11068532865973856059404) (lf 117657408552976) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906181) (lf 8265105215404137693238) (lf 128107668906181) (lf 128107668906181)) (lf 9150666052579047833768)) (node (node (lf 3020038157) (lf 3244397) (lf 3020038157) (lf 3020038157)) (node (lf 103916265447573) (lf 131952670539816) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 7231952413996934955016) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132507124990184)) (node (node (lf 954862087049461892) (lf 12080144436) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136901614297257) (lf 136353669906516) (lf 136901614297257) (lf 136901614297257)) (node (lf 1558297154291384394) (lf 8560262109091584475156) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 140204310421719)) (node (node (lf 8412526040113757855906) (lf 1135002774548742190) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187619047702584) (lf 8264925065921484406828) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 1769560) (lf 7852597349) (lf 7852597349)) (lf 140203706269886))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 7822230214356251344912) (lf 61026049777679) (lf 61026049777679)) (node (lf 14765555852) (lf 9298113886230101524552) (lf 14765555852) (lf 14765555852)) (lf 16175177963)) (node (node (lf 9961448974183116652550) (lf 3539321) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339772698647) (lf 98967723868206) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 118756383326216) (lf 119311441748167) (lf 119311441748167)) (lf 66528305913909)) (node (node (lf 963870386419851410) (lf 14362632278) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548467) (lf 139654620758136) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 135249997512726) (lf 16980353237) (lf 16980353237)) (lf 66528440295481)) (node (node (lf 127005875364007) (lf 1008906378532118582) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734143692805) (lf 8265105209906579554348) (lf 46734143692805) (lf 46734143692805)) (node (lf 15369543845) (lf 108863999754296) (lf 15369543845) (lf 15369543845)) (lf 3178761))) (node (node (node (lf 10134610055) (lf 3293521) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260750) (lf 9298059812248247402512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 184725470445640) (lf 9372062999808240975958) (lf 184725470445640) (lf 184725470445640)) (lf 1957999)) (node (node (lf 11745353871) (lf 3539327) (lf 11745353871) (lf 11745353871)) (node (lf 135802505339063) (lf 123157382692916) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076770979996205891734) (lf 118756651761676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905641074869)) (node (node (lf 999903581552427150) (lf 17046683683) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1024061) (lf 8265096195010743402526) (lf 1024061) (lf 1024061)) (node (lf 2089183) (lf 107763145932836) (lf 2089183) (lf 2089183)) (lf 136905641238745)) (node (node (lf 57728185999369) (lf 1008922877850550356) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430052551) (lf 8855337970971087274030) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 118760544075846) (lf 16577781959) (lf 16577781959)) (lf 3391773)))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 1144050657881211000) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 9298122882434240004148) (lf 48933166948361) (lf 48933166948361)) (lf 132506789388457)) (node (node (lf 900799099506311300) (lf 3490145) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638464533) (lf 136350046027806) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 91268592222216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140203773452463)) (node (node (lf 1220629) (lf 10603749406) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 138551351017536) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709622493385) (lf 9002758786880050085908) (lf 123709622493385) (lf 123709622493385)) (lf 69826975031351)) (node (node (lf 29140078370853) (lf 819749701120606252) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 8855337967672552390696) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 130854232637496) (lf 1925351) (lf 1925351)) (lf 139104060407996))) (node (node (node (lf 1409392645) (lf 3473723) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884133) (lf 138548129792016) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044953874296258756) (lf 9371954895824997842998) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 15906726059)) (node (node (lf 9731940491) (lf 3457393) (lf 9731940491) (lf 9731940491)) (node (lf 134702591025301) (lf 95669054717996) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834291348) (lf 101164197019656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986913395)) (node (node (lf 47830836371475) (lf 13087719478) (lf 47830836371475) (lf 47830836371475)) (node (lf 136902151184553) (lf 131955757547606) (lf 136902151184553) (lf 136902151184553)) (node (lf 14899970258) (lf 6125057705276382412822) (lf 14899970258) (lf 14899970258)) (lf 140204310323383)) (node (node (lf 1368103) (lf 954862087988478004) (lf 1368103) (lf 1368103)) (node (lf 175926223011896) (lf 7822239236948668891180) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852564549) (lf 1900648) (lf 7852564549) (lf 7852564549)) (lf 3195139))) (node (node (node (lf 1543577607) (lf 3162439) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567594852366) (lf 7379517363785671557136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040845511) (lf 9298239987019668127816) (lf 16040845511) (lf 16040845511)) (lf 15906726061)) (node (node (lf 9731956875) (lf 3391869) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258023) (lf 116559910174766) (lf 65424633258023) (lf 65424633258023)) (node (lf 122610110881943) (lf 134149546344456) (lf 122610110881943) (lf 122610110881943)) (lf 112434676543674628493180980)) (node (node (lf 156136825323532) (lf 15033720928) (lf 156136825323532) (lf 156136825323532)) (node (lf 1466539) (lf 8264916051025648255006) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 91270471270436) (lf 8523620447) (lf 8523620447)) (lf 66527500640313)) (node (node (lf 8486322021408760414342) (lf 1116992774085738550) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14295834821) (lf 9150593961442522431532) (lf 14295834821) (lf 14295834821)) (node (lf 7986864231) (lf 130854232637496) (lf 7986864231) (lf 7986864231)) (lf 3195149))) (node (node (node (lf 13355901063) (lf 3424597) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 9371900831738748370960) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 9298276029010826690656) (lf 5839167571) (lf 5839167571)) (lf 69826438291503)) (node (node (lf 1140973581) (lf 13087408144) (lf 1140973581) (lf 1140973581)) (node (lf 100617327796375) (lf 139650057355316) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 118756785979406) (lf 53332287348821) (lf 53332287348821)) (lf 134705544077493)) (node (node (lf 15101075601) (lf 819744752982736926) (lf 15101075601) (lf 15101075601)) (node (lf 12685058221) (lf 9150593953745941037086) (lf 12685058221) (lf 12685058221)) (node (lf 6510321753) (lf 134151425392676) (lf 6510321753) (lf 6510321753)) (lf 1121531563521933528)) (node (node (lf 128104447402149) (lf 1080981571400237142) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503909063) (lf 8265105211006091182126) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642313) (lf 134153707094086) (lf 66528037642313) (lf 66528037642313)) (lf 3522845)))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 1597573) (lf 1597573)) (node (lf 15772016811) (lf 92368640737296) (lf 15772016811) (lf 15772016811)) (node (lf 7047028745) (lf 9371954894725486215220) (lf 7047028745) (lf 7047028745)) (lf 136905372803273)) (node (node (lf 1006739467) (lf 3195235) (lf 1006739467) (lf 1006739467)) (node (lf 93089501971846011145191444) (lf 95668786282536) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319301) (lf 101164197019656) (lf 134704470319301) (lf 134704470319301)) (lf 1974385)) (node (node (lf 5704425477) (lf 11543273516) (lf 5704425477) (lf 5704425477)) (node (lf 66524279119913) (lf 123158724870216) (lf 66524279119913) (lf 66524279119913)) (node (lf 1008925627905638600) (lf 127553281785876) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 136905775538391)) (node (node (lf 99517413531813) (lf 1008900885470511148) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 8855392010868080934952) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 118760409858116) (lf 1990891) (lf 1990891)) (lf 1720444884563640382))) (node (node (node (lf 4630814725) (lf 3375425) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 8264898028930557345808) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044953874296258696) (lf 8265096213702441074752) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 68727060930667)) (node (node (lf 11610988677) (lf 3277173) (lf 11610988677) (lf 11610988677)) (node (lf 6936804533563976614036) (lf 109962706092076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 9076680864566774104072) (lf 48934106488855) (lf 48934106488855)) (lf 16577880275)) (node (node (lf 10256777044238822162438) (lf 13423108168) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1116998273120780456) (lf 131956428636256) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 794717) (lf 101165136543766) (lf 794717) (lf 794717)) (lf 9372063017957968232630)) (node (node (lf 88859811120682653817520134) (lf 1080962877555081268) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 8265006130714777223212) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 135256305746036) (lf 16443580645) (lf 16443580645)) (lf 3293443))) (node (node (node (lf 4764852231) (lf 3457353) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971407) (lf 9371765723749927010320) (lf 131403384971407) (lf 131403384971407)) (node (lf 14899789966) (lf 9150593983432754987092) (lf 14899789966) (lf 14899789966)) (lf 16980517101)) (node (node (lf 10671497359) (lf 3506557) (lf 10671497359) (lf 10671497359)) (node (lf 93696104730989123407855654) (lf 136351119769646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 90169349013516) (lf 135804116164807) (lf 135804116164807)) (lf 139104664576213)) (node (node (lf 1302559) (lf 16107044931) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 8264925058224903012382) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 127554355527716) (lf 8523603999) (lf 8523603999)) (lf 13872496543862660726840)) (node (node (lf 22542605918217) (lf 900825483422752832) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295801989) (lf 9298276000423524368428) (lf 14295801989) (lf 14295801989)) (node (lf 6912794663) (lf 9076689904751377694788) (lf 6912794663) (lf 6912794663)) (lf 3244303))) (node (node (node (lf 9740061023700435124228) (lf 3424599) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16308936883) (lf 9372080975723843518480) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 76974940848136) (lf 14295916691) (lf 14295916691)) (lf 16175194347)) (node (node (lf 9731956877) (lf 819744752043212816) (lf 9731956877) (lf 9731956877)) (node (lf 135801968320663) (lf 117659958689846) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 118756785979406) (lf 66526963769431) (lf 66526963769431)) (lf 9150688575524852891828)) (node (node (lf 123158188507280) (lf 1116999920575774750) (lf 123158188507280) (lf 123158188507280)) (node (lf 1564735) (lf 7379472340983537303592) (lf 1564735) (lf 1564735)) (node (lf 123709958095064) (lf 127554489745446) (lf 123709958095064) (lf 123709958095064)) (lf 1121531562716496056)) (node (node (lf 128104447385737) (lf 1144031964036055126) (lf 128104447385737) (lf 128104447385737)) (node (lf 4899528773) (lf 9298167915131978907694) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205487820840) (lf 134154915053656) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3473695)))) (node (node (node (node (lf 1597575) (lf 3326259) (lf 1597575) (lf 1597575)) (node (lf 59926403964941) (lf 100065222246416) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514274869385) (lf 8855301946572114755638) (lf 110514274869385) (lf 110514274869385)) (lf 9150666052579048063176)) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 109962437656616) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 127552476479496) (lf 134705007206597) (lf 134705007206597)) (lf 1657386792662171752)) (node (node (lf 117110136283269) (lf 11677491246) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107974313) (lf 139651399532616) (lf 101717107974313) (lf 101717107974313)) (node (lf 1117015867454554312) (lf 9076626827968315326484) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 140204444672183)) (node (node (lf 99517413499013) (lf 1144021519279570988) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 9150593959243499175976) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 1622086) (lf 1990819) (lf 1990819)) (lf 140204310388927))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 7379481334988652527632) (lf 1433647) (lf 1433647)) (node (lf 14832672909) (lf 8855446067257749012544) (lf 14832672909) (lf 14832672909)) (lf 68726792429613)) (node (node (lf 25840603750411) (lf 3309943) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857884217955877012) (lf 131952938975276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 9076689871766028861448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2007157)) (node (node (lf 118208171532423) (lf 14228414548) (lf 118208171532423) (lf 118208171532423)) (node (lf 516139) (lf 136355548954736) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 8560172038198548529174) (lf 15101305045) (lf 15101305045)) (lf 2039929)) (node (node (lf 127005338443943) (lf 954863182198366262) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 9298059827641410191404) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 8560172056890246201400) (lf 15906676933) (lf 15906676933)) (lf 3449251))) (node (node (node (lf 9597689991) (lf 3260747) (lf 9597689991) (lf 9597689991)) (node (lf 131404458745999) (lf 9371810759746200797200) (lf 131404458745999) (lf 131404458745999)) (node (lf 7584096329) (lf 9150593984532266614870) (lf 7584096329) (lf 7584096329)) (lf 139104127590573)) (node (node (lf 11745222795) (lf 3408255) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 105565196386356) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 101164465455116) (lf 135804116066455) (lf 135804116066455)) (lf 139104933028053)) (node (node (lf 10671546511) (lf 16644595832) (lf 10671546511) (lf 10671546511)) (node (lf 499765) (lf 8264961087021922041886) (lf 499765) (lf 499765)) (node (lf 15101321375) (lf 7231952429390097743908) (lf 15101321375) (lf 15101321375)) (lf 136905775554745)) (node (node (lf 57727112241161) (lf 963880277192015907) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 8264961095818015064110) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 9076843027138708570180) (lf 15638257831) (lf 15638257831)) (lf 3293461))) (node (node (node (lf 92918464454791) (lf 3391835) (lf 92918464454791) (lf 92918464454791)) (node (lf 8929043885775664726162) (lf 98966650126366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 7231799291609604079624) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 132507192058031)) (node (node (lf 1543675923) (lf 963877532305375248) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 138550679928886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 9002686729286012026900) (lf 66526426865737) (lf 66526426865737)) (lf 69827109511283)) (node (node (lf 319523) (lf 1144001175226966046) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 7379508369780556333096) (lf 8523358271) (lf 8523358271)) (node (lf 876611) (lf 8560118003799113007142) (lf 876611) (lf 876611)) (lf 1711436585663037500)) (node (node (lf 1044928033423917192) (lf 1135030264486920288) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5973286983) (lf 8265006135112823734324) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803303) (lf 135255903092846) (lf 136905372803303) (lf 136905372803303)) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p35039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22fe17681488e27214c45f87129ec30bb419b4f5f86720cdc1cb829f854e0a7c1a84f5d8c5619027adc0ff026d3cee2ee83c108423cea7a3cf4710a53d6621f852e9ea316e47a844d789ae14ba7abc5610a5d3d562b9851c85eb1c542d142f185e20bd41a84f53883a188a45fc887117d073e0c381ce90a3177420e807d8b72189203dc8511e09000603d800100f93d4620e861e9e9f0bac0e745d3877e174a7a6c7e70fe53d2e10b83509df73bec42345d38092174a0dbc17f0bae06da2e9c42707b912d61dc85d3096a0f8a7a4c7370e72178475f4f47910e2022776c5970d29133e26784cb0a5d16be1db85af09060f2a274c3c1083e3bb2273c4e70a5a13a27a2c47309c93d0e35885c30b453d0628f83e70a3138961df8e248603174c25e83e285ff0bfc1a583009e7f16dc3b38624900f019404840c38186201c3ebc8bd0fad3cf62ce85911e77134c1f94f398026003c0a14f37801e051279ac6b10ebe1ce23f1c8ad0fc53cce38e871f028d0b060ce811f057b0b041a382bc9e63153c1c58f2f8f3239d6706815a917715841f384e0912f01c473a47118b061c4444b88cb11753cb62b386810f413a161ce8e8497570d6c1aa835717553cae294814b87321e920a3c14b0036051a794c71f0fbd3c9e1898ce09e4b061402181a49e470df42a88ec499c70c241898af099c32bac18c8ade8207040c09046fb99c21a6c67146f58df6162437a4f2191aa204e45888128bf317342fc4f1f8412093a78ec5c703593c6e04d80b885cf0b9c171835083a30e5c1cd81d09e330e5417c4f178b0a161e2c386949c4338841274f158b7e397a39dc09b01d11cde39b85910e753b8e1a18ee311993c4e2f481d09e230e3c7444f0f91ce20ce1a188431065209646288249e1b1c1c3818b009e1711d435e48b590a2232c45a4f09831208440154f07803a168a782c5d707c30ee41f048b7915a22da781c27306a13c0602481229dff061c2f285a29dfb0424265847e9497156c22b4a479dfa292c3618a469dfb1b143638a6c9df7232c3e44867910e219a77cc84f10c13bde10782609deb122c779c8d310df23144374ef18d2603a422b4eef877e10a4776c03f07b93bae2d186b70a5d3ba6213861e9dcf17643104ee5868620dc771c8dd105506560be8e690329233e1bd83a68efb14f43be87bd919e1ef4770c88b0ae11df629e877c9187234c3aa87bf8f7e230a76fc35b0efd0f261db83c8909f2324427419182fa064276ec061011d3b6e5138a1f026a28523ffc7d10ffd3b66359852e9daf083c04f80e89dab1bb43c64ed38206048a768c56b073e1e9a762cec50ae13b3e2a283cf088d3b362b187310f493b2e30b86ac9d930e4c38a87a490530dec41446d78dd21b5c2d14ec78e061e52762c3ab1d87223c448883e9d830e4c2ae87a50bc20db42a1878f0c5a049275fc55d1d7b0e4c3d344c3898639ac3fa4ebb8ae2121c0a84eb98a921e3a3d8c5670d0e1e9c094c34d0c6504963c6878f0d6216f42d14095824a004c0944093812a003c04947af801a1ec43d74eb78e2a1e9429686bc9d6b236c4444eb3873a1ea23efc3990f451ee63dc87de893f125c24f852e9d6309ec1a84eaf8a8a112a756c27305f53aae0af8eab01d120a61ad83aa8ffb1ff44144eab80420512754c3bf030a012c0154ea788e614ba752c5450a5d3a8e10782328fb7232c3ed48a9919222a244fc7fd113d212e443884a9d43057c0a1802101d11ff646587fc9cdb0c1c54c4805890a2c4a3ddc7bb10091fc673687f09d3f178c2f582629d1f3a3c3f84e9d8cce099a74dc1d10bca17a43d44e998bd2073a74bc18703a13a5608381429d27040c0a14e9181ce099a747c8dd11113a362cb86f29d17039c744c20f04cd3a1e2a284a69d0b159c34987a69d07061c2f581d09d03196c22447d1917a1f423eec8ad0fb9229e45e88a69cff1ac43784e7d8a82111a73dc5431cf30dc43c74e779196211a73ac5eb039d39ce444887391ba21ca738c7e71115204646888109cdf38644454e6d91ba233243cc89110f139ae3df88769cd3212c44388029ccf15242264e6586d6392a731c821118a1fa2730c6c506c21e0272fc62d0cc9397641088c511a5396e10782628c53083c330819b0469189e31385850c5139661198351031a09b414c4e57875e235a72ac0a30c6a392a729c5e10e6922be08f83d7095d1f063e088ae9c6b0d8c71a4e5191b62332727ce191c8f0d7c7234e4d8312062c1a84e4b841e08e2724c3730cc61e42723c53d0d8a1e02714c3791c51391641c87e791a21f9a721ce2d074d39060cb836f04652efe1ad8357177d38fe1e1852e9c7b13cc237848e9c7711bc2614e39821e1afc2544e378c7a089a71ac53d0c7a1e0a719c2731c63083c1b783509c5f14f40a84e2d9c3220e2715c31515c12f761bd837917b938a613782d89c4f14f43c04e258b860f7244ac8e710830e9c3e2c7c510811eb63d688950b053886710879a9c47093c710c8e3103322c440c481591ba205270fc1030055387623984a89c3706741004e1991a2233a70bc37d1c2b0eac709c15d1c2320dc707c8dd0fe1383647287f991221fe246dc8dd11b5382e05182389c130eac703c8db11ba20da702c37b0f870d641d580a7107e054c1d7c7c30fd90eb61d7833b0759380e29b835902a138062a8837d02b5) (ReplayFast.packedGroup 6 0x38d47908224903f09bc0d8881f20af2064125505587161e64829ce0d02b9414672e829aa09f237c70c8e60a09b11cc252504b869a08d2824c5390d861e02823c6c31c4d41167288780a087216c4725041892a14ba81fc70f0f3140f61c2903b8e0a1e6281cc26f105540de08c8154a06b39443cc503381aa099a818c5df039521e643c88e4a05f17140d3502d82561bf417e502b83760982814c5bb034d06960d381a50b0a003c0e650278b76409601e81a89e8f10947a34f538b723d4a70fc0671c3d3f760348fdca04704140905021849e206440f501f8aba1e9246ec06911b940761408192a03720ac4078226a033106c1ee501780f60f22806c5c72019405635a827e9fdf171c0258feea02701b417481cea02321d425f449d88361272807c6310431403602583dca0171334263852e8fbb1f740c944a38092128a7f8c1ef1fe1401e1489006a01316cc1e450078b62064a802c27305f91f763ee811aa00717743b69001884218923e6c5eb03991eae3d587cd0155227e2e281aa8bf300dc1fd8193113e17e27ffc273072a0bf27fec36f1c953fee05a84489ff3018c0484ff78b7606a27fac4731ead1ff601b85b30ffa0a3c42687bb03251ff624283ca86371ff418d4ff38072023a7f8c5df0b763fbe0e781cd035638cc0d44fed8b8e06aa3e8c34d04711ece3e887b29fd7171c0d44fe9807a06927f3c56108b53f9601e808c9003017c04747dd8fba20027f1c65b0d4d3f862238fdf8a5211527eec25d1fb7179474b48dd84ba23727ecc39705f93f5e23e86b9021912de02d84b69fab1b442d14fd382ae05d27e8c22d0c5e0272430c38d076900ce01988609e0b204c40f4e778ae220c4445486188d6218c4308e77109e3c127e7c273056d3f3610b85a2819714b422d40c983a23f2a002c0cb000a03227e5c56902cd3f26318809d813a08627e3cb3f09ee2cba7e2c6e709493f0e2b681749f8317642da86a10c413efe2da86209f7b0e641a84fbb8ada05ca7dcc06101193ede2a187889f6b23447b84fb38fce380a7d8ce070f353ebe42e87e49f5b13dc5134fab859612e457b4fa98a8211127d3c6850d51047608e810c9f4b0e341da834705f1127624e83dc9f4715a41cb81669f330d1418145fb8bf6031a7c6c68508b13dbe13982b89c53176c3b186248faf176c3ad8f6e8bfb38a46a845fb8fae1eca2bcc5fd0af217ea7c5c0970f5d3db62df844a8947128c7124f4780ca23127a1c7390e660e5c793c56b02cd34ce16382c91a653c167b683c89dd316d435086229d8f15a422b4ec189ee2c5275dc5e307e517de3a085f69d573c147a381b69d4316d430f4e9b8ef21ac43bb4e378a5a115a714cd5703ba352246ec5e503992346294845691971f7400648c98bd60fca462c5dd07e522f629b8eba916338fc7c6480b80ba202a457c0411f3122b62f08f8a913b019c750489b80ce3aaa44cc1871d3522461b28e36911f0efc7a1430187720c02443c3a31e4d22167608ebe9107154c763487f8b723ba243ec545115d064e0be8192879b0edc1e64843860e38a20dcc17f03710f8e1dc83e287cb0ee41f247fb90861fea3f7c8430fdd216e448885a906b22444474271906a09c23dbc8870f6d214e44388528fb3221c3ec48579162215a406c8b110192086462882090632344418481d91a2207242ec8dd10b9208e46e88228f6b22b43da482f917a20ba432c8bd10c920b6465882c8f9f232c3e747ab91921eaa2c1c89d0b0521a644d858290bf22642c14527910a149a42ec87d0a4d216e4418526906321fc293447190d211c221dc85f087520be42e843a905b216c21d434390620d0a40fc82f06852076416834284e3207c13847b5903a09c2006c7b500191ece3d9800c8f571eac00647b78f6e00327d0c5970cc93cf60378f3c9f0b01847b441b780ba06da0e8c18703a13c760c28f1c9dfb0f0c77e4f0580ba3c1210cc189043107360c381cc8397061c0e541ad830a06b20d5c1850355069e0c281a6835306140d441c9830e07221f9c3c107e509fe0c5827e88ff0f0c23f41a5830a0692713c3671c4d3a660368e9889bb159c26e4ecd8bce3e12741c3991d9939260388e8290ab1524724480b8772175c0db880b106a215478284f907c908f61a7834d05f508de11b834904793e7e34286a69f3b00fc20f80909f371a143554f998242008405c4e33872a38ca3f6c7ed068622444184f978c5a11527cac5e10c5a168a74cc18705ee3a627c9c18705d617a40e54f918ad211527a7c1871e9d21b6468886c9f1f39141d244b7877212da7c6ced90a5e042423f4f8b9dda1cca1e5c3b707953c4e036818705ee3c4a7c4c5cd07c1220606f802a896f12dc1f14877897e149c43b88c511013d3e2f48f4e89bb1a4c75944d789ba135a79dc06f1e753e1e228852e9f0b0f0403784df07e53e0e2a284a89f0313ec5934f7f871a0bf27bec3a302e1229646588a48fa723243e948ab917a22aa7bdc03b0121174e2dc85d29ef3057c0a24f7781f2023a7bac5671c7d174e24e85d29057237441583429ea317747a84f7386de0afa7b8c55b0aed3dbe35887329edb15e41f04897830e225a257c03b011912ae255852b095d3dae1b5823287bb0efc1ee48478bb6188203dc8471196017403d4f69807203ec0464f67869209827b2c03901f6023a7b1c42b00f9)) (q (ReplayFast.packedGroup 6 0x8da8edce3f1e1147660108148a3af02ec0958fcaa3ab017c79351d3902a092a8e8c1b11af5473e03181c8a39b08d48e5c29d06a147262b5839f0f511a3e34785a2a38f1ca42d151b78a8a46da8e2c475094946b610986328a27144c8d651c386f2390a8e0ce27021e1afc25551bf8aaa05728dec6830d4946ee3e283aaa3730e5c1a851b7879e11128dac135236715540ad51b18a7a43f28d7c3d10b9146b61e784aaa35738d429e8e5721f908ee1a7823aa3531c6439185a2a34f19dc33e85a29fb309cc7ec51a5832e08128d1c20f046946861f384e68cf319e433f85a2a02f118c80b505986ce4162019c3f7006520162078804a1030d6c84045f98b6617e2848c389212138ee2a68e3aa273177c89c50ad862e42b289bc5b9226d41a61b790689ef3019c7bc4ec18a023b02238c3bd08e109c60c182708f6b060c3da482f877620ba416c3bb105910ee1dd843aa333155c8cc503f870a40fa8cfc55b08b546762ad9186a2f70dc48bd517386ce45ca8b8c56722e1425e2a0844aa01300dc8044f538a72425a24ec5dd1ea50c06024849c80b7016c180518f8ad2463a7f5c04b1fd5436e1b690daa04f07dc81348c980e2232278ec04b1e393e561c98ebd1f2a1e928cdc39d0d1e06fc72d519987161e62832c3670a7a1f9c70c815120ca389a78cc1bb1e3140fe2a9903ea32f1c64391912e829715740a5519586ae0e928c9c53b21f946462ab8e0f11b6056c1658798a31f0e6c0738166a31b153c2b84f6d9eda111a8c5c54d0a6e15c28c4c1411f45461e2a085768987130c0ad518591b61e5c167882a9197025c01788caa30715248c0c663089545fe2b88eb50f3138ee2778e3aa0570e54815517d8ad60e7c3d2517b8dc21e2a8bcc6811da145de1a78347032e08d28bac35b209145ce29e8152a2e31a3438d87a0a2df054c8b6c7ef11b21e0a8b2d16508b545ae3318eb8a2d31a1c2d151678ada05da8b2c73b00d611528b1c6350d5145861ce86830f450bd638d82f4a2bf0e7c2b58ed10f4a19ec17a4f27873e3c9a8aec37904120e941a182c50491456e21e852e85bb16f477f42db85ba0cf416d4ea78a8a3a9a8acc5451fe9455e36f878ca2a716cc8a9515580ca023a8a9c03722a53c1e00f8f06a2a70f247348190a2a302dc332514f823228728a6ce6f0f0508c602185c1046206a2423c763108d452e09182be8fbb16c414a87dca293155c0ae51478a7a0d9c3c151459c220ea23e6c0710f99450e409883c9197232c08d51418782115289fc0d901f944f636886bca27707bc31050558aae4152746ce8d0cc944e63b481f10c411ffe3ff80aa9dff18b477f4853833e08ca1f2c80910a60f9289bc4270eda189289ac195079144ce2db87670c3d44162a89104a2630df41d44ed58a8e0dc476a4fef8bd601c47f7512f8c8e194c2d1512d87860f0427150818a6a4202895c5650e4a05042724f8d87ce039c7c6512986f20b54893c3a9224b209441d51238312061c1305121823e1b9c255511f827604fc015511d8a9e14dc418511b89ce13ac239851ea23311cc28284a6a22f08541335115877e1112889c6510c8a168a888c6d90dd6168a887c54f20763ad42b8510d8b22161437b510b8a6e43f281dc3852075442629b90fd1ce215c2883c60107da10ba882c15d1d1f3a3c2b8510391b6383c1c590c702ba199c05d845ca203158422e50ff88e615841f385051176138c37e812b1e6143f61b180a702a543ee206840b199543e665c84171bc143de8058456a1eb0d5c85240d186920d140de80d0a1e717140d650f18d260992134c71d0ac61e92132c269069a0992877c0d90d0a099a876c71d1e5943ae03583f2a1d3195c22250e783760bfa870c68321c1439637e82faa1c708f413147518bda1d42870c39d0f4d42b636283650c7a1dfc46988d51042204c85650df874e43767038798988f1b143638c46a1b7150c3c750d98bd2072a86bc5351cc1435623d810ca1a70fc422b50d186da1e3a867c0690391433644b8458a1973b3446482faa19319ac863c38b0aae1e6a862c5f11b5d419608790649ddb1644776501b8412406a861c70504de3c3c3cc50c1837a071419a50bf8d6e11fa85ed00b0a3542ee4618e269d3b02ec74e50b99056203c11250b78ace3af285ac5c1034d346e08c8d1aa1671c7c3d250b18ff2206a857ce51209142b60c7822506820a62855c66b0f2d42a67668458a14f069c2e285c10f2140ee2a7903aa14b082411350518d964142851c68501b2116a850c6e10f19427e06780a08f6f071478c45838f6e160a84ec7290e5e192632a86490b4541be2a9906ea1370dfc3cc50998626233a84bc3610d961e0281ac55507161c0c81a9046a0bf0dcc82f5095841e0364349839d04cd424e18983a6a12319ac3cd508f832e07ea846c2730575422e22390898b7e0f72843ce430f01421637e812b05fd07060e082f8a107155c81e5081874e41fe7168782a0fb150c3c6507b835e0b5a828c36120a21e0283cc8250fe9417e2a1905ea0ef17940e5507591b61e6a839c1d71aed0346068826090e31fbc43850718f8a231a837c7030f3141b611985c1035541ae1b3853d0c6a1e0a834c1970571419e23984e2a0cb1afc15d506383620b5a830c10f0579300636186c51801417e32c878ea0bb196c05a8238a0b7036478850598c7a) (q (ReplayFast.packedGroup 6 0x2f4c2b38f951d71383664890cf06d22e9c5a783870dc20ed41c68e0ca4b30ebc4725237a46e46c2706cbd3252e383492c53358c321ab2999d22704454cc60f18d76a6131fbc984524997ee48dc9244c93870e0e245b94c918726492a642cc91190a078c649532f88b619f42d1912f0b861112996c67b0f454a3633a928ca6571fac05382091026088a994c0a1223d4c9e2b58e3ea5fb176497e531d8e0e4c3e23784c38aaa130a93ac687261d41ce1ac92749aaf4c746ab9073193d4c7698e81df03ca35228edc163027a04e48ed51d7a0ee35ea16dd1d705b54bbe0c692eea64b45f4768856b0bc24a0290fd21f16114c8e1da839102e5412e82583b4a1570e0485553219ed24c7a957cfb9255e023298fcca51af6075c6ae531d990e0764647531b871e0ed298cc39307694c5e00b802902454c561c883b4a627179434a53118ace1e9c3d28687238d4c3e34691109e5f1bf40958f2ea603199c86352f78e06415296fc3671c5d4b361f48458a19f4b7c867839119d54b1632d86a8a40311e438b86d5241147d632486330b4539d61c585571cea431a867d2df19d6433c96292f706520c748fa85e5259947d610781cf23ea007c98092010c5a4732983cc2b0e06309a962d2c519d54c061b781a10cc208d2964c38b25914bd613982f8a58b433c10792dca19f4b14980930716120ca418e90cf03922b4c97a8cf4a60f4b149838b08a3ab01848ea52a586ce4a92983d301063a0ca4983516f86ce14f48b7530d8362323a985d23722e54c2646c8784a60f2a9456991d115f14c160d88af8a5274a4c652530380720232980d2c525ee2c2297fcf131f9533ae075817281db323c67580ed19b14bf62ed87a8a5f73b5c39d8238a5f3456439b52f786de0ed297ac0bd151517a61f3856108a901a62f4806903994bce3338458a5db017c976808ca5e3188477385db0f454bbe08782b6a5db004407452eb88fe14ba8b4c56722e245a43d352e98aaa0e2c81f81351ce94b2e1c392caa5cf0e2483742a385460d42972cd81192a07846a741c98392433c0368fcaa5c7199c3d352e180c2052296fd2c516114b760738260a5b7019c76b52c9841e098472d80bb0cce4b248a452d9a0ee43643d152d780c23ee40098148a5ab018c0e752d39c1a4242968c7e7029d4b3e10281fd1fb7018c7ed52cd81ce3c42965c66b23c64b2670690c6838304f40e050178b6600dc80b52c78dfa199c3cb52c587464a9a961c71f22f94b0688f918ea57f46ec46c52bd8906370a95dcca5239e35ea95cc55321214ade1078e909c630e6c7184e9187363a4295ac7252567050417e52b1962e01d465252af80be3f2a954d07725514ab683b8e49219e4402955ce3709c54aa672490cf08b14a9e0758178a54b38bc71391f9821e47e2951c10f25214a8657c830d15494a7e03a8b16913315ac1cf8898a4f349e4616529d86b61e0294dc7310f514a6634087a8a43f487c59c5297969e478c5d34e918d0a3a425b3cb4f23262d9a94ac65922f549ce3339272a52733940768cf4a523028c0a650ab8e0a42aa121c2430f2d4a3e2b088c8a51b191c319528b8fca464a944c5e10e794a1e0cb8236a50b196c11b515f9da219d48af50f5a1ea0d5c408926ca5071a1c31951ff817a47fa940ce3f02493f76051815298ab2f348c98c54913322647ee91c8a4971a04925527f8a76381293ec56708b549ee32b8eb8a4f32e840d88bf6a4ef028c93ac53b02a549ce05d845aa4e3159c3409164a4b349645d8502da33240b40ad526b8ad21a14935526f8a561132936c839075549ae073845aa4d3062c9025267841e0e74341916123ea17a472d52658d063b4274ed0c71d3a4522931c52908953a2e3498e8aa4c30d2c15b525f84260d4292ec36f03421b9415c51ff9c1e20548ff882aa4b7199c05d8fe6a4b32f3c8418b4ea3c7155c8f15185a30a092a92bc6670d4d49568c88840a4a71c7c90a5251a3562e9a927c63d04120892926c1a10dca0af2925c5670f4d49268d88ba6a48f46c45d84f1381c63c4a922c619032e07f2921c53d0f054906136882a84870d0412182d6a47f0e1c0ae488181ca220291ec2751c6148ee29e8367246e0542905c6e50ee90386070920aa47302f41c391bea46f395c7135235814e46c487a922790261faa5cfd235244e2e7a91ac319061a30aa88cc3cf223148ce1e88448a46301b40e6522f8de20aea916c8150fc948ae37882bca4532ce41878af8a44f0c3c5c252259c8a0eaa911ce11075548861e78448a43f0c64552521d8c5a08d2789c0dd00552266789889900d23c9a7eecfdd113201b40b3521b8082048a90cc1b1061a35c290bc399242b159c3d2521398d646ac5e75211869e0d247e6520f965a04d4545520d869e0d2415c520b81b600aa904c2770d79481e15c82bb008e06a275bc2770daa3ada745c39d1d15481613a802aa4071b943b8520186de38c472682770b4547fe12482cd02b145b61b2853d22da46c28fece0f02b947ee3f391b0a3f31afc15f51c78e5e471a8fbc043057d47d613191ef04cd3f367268fcd06a147ce0218ff6a3e3010c78d51e986f647a28f7c069039d47b672283aca3d7185c35551e986f22f7a8f3c27706a147961df83c1085d478e05e815ca3c316242c28738847708ec15f51df86a2393410985a2a39b0dbc8e651dd8342) (ReplayFast.packedGroup 6 0x4caa89cc1c915f20c2457350cfa19e2ff41898c1ca19f0c241868bfe98e3398c14d4c638026006c0464c5f8dc6168a4c4c53d06ce4c248b9489f847208d4021889e8d1f1a3c9838c2e8d1f1a3c638870718c51a3e382870f18bd1a2699b88368b070d5c11242ad8d121a3a150c8db2135072695391f706e24ce44c490cf27464da4194832b23ee2cdc15686eb03922ce49da85f1054244e498f42a1807e152422341c983920e3c9b491f706e20a841a88329063a160c44b825304aa11622c1d3690652433c0758583055a4e224c4d1f706e24ce407590cf03924da41c78329063a49e49d1832b23ee2cdc3758b39276a17c44c49139a27236ba9dad38b16f9262607581c9071e4e8c9b48329065647dc1b88e4d02e60ab436c86eb01ce4abc1328ee726d6355c4c453b3801e048a9baced326e94ec61b880172222011e15d804705714ebe23a852ea75b3b4c8c753ab8e6e374a9d4c025002e02e29d3c5570716056a9d2c3710dda151c3c85191871646428a4c38b22914e8e99991f69d0f0f5c08f8e86a7431514226539f807e11229cecb39164613fc58b539b9c8a4652914d22916114e66342845aa72f15ac07393958d26116a950d2a11611418635f9060a7272cdc8d58abca6e30f9c955c561255547de075937123ee0c740bc51f7a3ee4a9a9c6c0e727193e167c2939199ea03bc672538f8cce02ec132538d8d0a0992866d0cd04c94d6e2cb858f0e7147de075937107620ca40e4817326b647da9c4d31f154947de59d937107660ca41d880eb0392433c55e938923ee4e2e0538ce4a3ef49e402091f6a713433c5e68abca70f14142399385879e3a1a3dbc13d0f6d4e0e2de8664a70322543cd537f842a0282131c189030e098a9bec52908b54dee790877ea6f336346a8822119bd4dde83c82d4a0a7431c1c5855720a54dd615b85c503514dce0df8264a6e34da4953536f8e1e1e729b6c38f19254dae34586910b454da61b4931b03914d9e239850526cb15141e784a4a6c716d431093618b1e19929afc8db26020e0c70788db22920b4405d882b040e099a9aec13d027200aa9adc34f26b3039c8c79357a3a601b413053558a8a4aca168c3850aae4664168815aa5f331c41c28c2aa3a7474c13352799e3602e400c8215222e474e13085e5039d403e1b890a0972b027c8074583a60600e400c80b885b73c9c26f84588493236c59c906f1659072695381c90b0603ac1b890cf06520c740b98ad3049222647688b950cce0b6a4d1c5491d72192c99242db84122be455289a3070206c48e94249a19e160c18283290656072456980eb02e60ec418e8371134a2af459e8b3915f22a9410487050362268c40a882305b609225d3d1d5011d07262c190cf01d605cc0e4839f02f20ca418e92d9172a2e9c1049279185a491c05387eb102622448bc8c28a4f30e7c96c8d7b03622a925d3d17917e52e565d38bb123a22df20e4c0eb0b0605cc0bc832906560c749aa8b391b722b4c0e492790d862be40d88ba3172a1c1497c8dbaa6ab433c2c180eb02e605e4194831d26aa1afc9ab81c98b060ca418e8391039235ea9abd23724f14d561c88ba717622df40e491d0a6a721e425f535188f614ba167c2cf10394d3e703934d86ae0eaa9a5c61d011d4d2676c86f0a56b0e5c95a52e79ca24b9a9a3c2cf04914d1670c9048a05b155c1c58e0f11b640b2859c3992165171615b85c505754d0e1cb82faa68301bc0a4532f88b619dc99741c1872e070299fc635089546e613991b886871fe41a1533d85721704903533b83fa08140318e96932f152432b87908b07160c1b88997267315243c6533791b64662999c37124f54b8e9138226a52f170472f5185871220548c252518c6a3aba5b6c37f0755160e075817916762b4c9288369132e2db4053820925c609cc94b41b3836a06cc2c1531580ce050a928d25116754a5e1b182b9057606340879296a4a32b4c1b4899706ce2db4053820923621fac4098223031a0ae41a5827324a1090e1c088db1046090c41552e38412029c1b191b10fca1fac40982231122063461482b907024902959c5071c394a5e999814ca4a30d9c5b680a7041246c43f287eb1026088c0c682b904da20ac92589a4a3ff017c04651e38896439622280451e353dfe2b2816697e72fdc9288bf2932f265c9534e238cce3ca2706c73b001e3c6a5b7c56b0d024724766845496af38b47134997932e2dbc1b483931c9a254c5ab4c5584e64aca4cbcb6f18aa265a649c369076931b633583891c46424262ac36926292fb62a28444979b1afc91b4b738ad2116a5b7cb6d0d7e48dc59d4b6da19e2af25b3c3ef08a926961c08389185d268e4078363014e089c31a8eb893330e1c707881502ba093c2a592e2932f265c4cc82090dda1b841b490cf192649ec4d18273071a26945b98b6716da1f9433588db102a092c3cb81af21c9269605e820906c6029c4d28c6d18b6464c3f287eb102a204c1278699044d26968f187f30fce4b2c62a49a39926268c5b78b7316ce2db45af87e511b642aa4d1c20906c6268c3f2919318aa4b2c62d49a39c1e47fc8f18c2e9333265c37686e1134626945f6899916af49d485b4999a3261f9446d8e0f17ea2d5c5fc85570716056c09591990dfa1c145ef82731efd265e37586d906d2433c4cc8997169e2e9c7068bcd2596)))) (q (q (ReplayFast.packedGroup 6 0x236ca0689c917fa08cc81f8199181a463c0739328939302c405b89b3136a50345fe903f2582303211ec36b0c52083c11e8297014608cc0c289c5278a0d7c8738e2f18b127164a98c50852f45cc59d423d8fd220841af836b041e08f490991f715f209bc4e290e7052e0a6c62c86c718dd27161b5838f076a1fbc46c8629138a18d492189fd13fe31424e2c36b071e083c8d181eb25b908f63f788d906d618a40e4823d070a503461289c5139231462a2856901ce3c444f3d3af26d508f61b587ef11b21f9446d94111c96468c63080b70162061411e940f184a40fc4f386cb1675279e4f392c118a130966168f53184908f6197838f037608f49638e5aa8231fbc46c835f0c6a490c59d540f8fde23647138b3aa81b083c073902a98c315141b58e4b234602dc058818501ce1fbc46c87e511b60e3c78886670f36152c2a981670206318471386bf25662cb2630c9ff223e3182a05c35527c150261ac83aaa6df154c9b753e3a7c633aa83cce2f1c4e043c83c54078fce4f12a02d3c51cae3d4aa01c65b0d59500672293c4a7ff0d9c46f88e710832fd442053fd830a061c0fe53e3a7c64a9a9fdc391066a0ed29fcc3250769455e2a39156a7c72a9411393f727c531c608c8c70a7ef0dac8b553f5833202dc11b53f3844e4fc61b59212a7c707249f18ae6a7df161434a53ed8fca236c81f93eba2b22cb29f4c5071e894f9e0518232a7cb23343f2835f1c5e0a34713429786be14f414b8e2e8487090c46653e3844e0dac9098391076a0c141978b3d06be2ce457c826f15a64f8c4668e4716754f8e3828242a7c30dfc9e5c31507514efe1699198a77b195c3c45393906e236c8374f058e0a3c129b9c37906fe30ba10fc21f10554cde17a92798a9249e2983c61b0d5930ae0fe8c2b040530466088b08a0f718d434f4227844e4a9a782c385061609bc2ab919920aa430c47080bb040e209483d8260844f03ac0b98227260e3c120d7c207035e0982983c36d1d72197432585490f1a0e3c726856901ce38fc76c85a326d64dcc55252cf871e4a6e19783b4a4f31974929c6dd0f11491e1cc929a9fab152475c878d0c9619747ea5213871a0c8c1da4f059e0a33aa8f1c5490cae112a879c5490cae478a871c6df0f113c1687192a684470a3c1428f0504450d061ae8340a1cf046459150e3844e0db48718391134739344d150e3957a089c1b6927b154a439c56989a503922b9c59e8209014e0d8c59b90e30cd6237c3cd852121fa1f948c28af8934b26945ef838517f1439e113832307220db41da50e386c61f9c408881d029a0a2614482229d230e540dd83231d221fe44729199218e1bf433390e29d230c8c1c585572292056c05d812b1d2240aa83cc6bf25653a461a78f189b9f0e649294227844e33aa608c31516712fd61b39078972b028c9284227844e4a9a12bc2571729089e1138b3a86831f943f5882b10260d02113c227157a072457393bf23612fce7238b38844f2fd45528bf31822089a615c03d21e530461c88c2a844f2a945fa8abd23621fac40980a725860d945f98391272618641da8347256a089c5fc8bef0aa646c43f288db22da48dc31a86bf266e1a921a0c3410506088a113c2091b9e089a11ec1bb047a30448734c2b876a0d1c1a48f191823057c8154bf5954a2af474881c906ca2fd45ed8bfd0412029c8d887e50fd6204c448822724263042614c66723092fd65fa8e9117e630ac1b28bdf248e082405387eb102622441138223185218d40c68619259e1a92615c26f1d2249e45694bf59d222fd498393bb18554cde3b887958cce1bf43ca4e9197e60e4474851f796720c2c57c4bf383920c8c55e836523ee2fcc5ed8bfd0412029c8d893370fca1fac4098227242718d49099179182d484e8c286670d512fce8fb8bf324254be641988d90efd2fce55e80a723621fac409917917e608244488b36a4270cbc1918abd17ea2694104836523621f943f7882b11b209bc7238c2a9d1b16f474651f7865e0c8c55e8e8523ee49ac99b51f7a3621fbc46c8e47242646c43f788d90fca0d947238c2b25f209bc9de5127954a2cec89391f719d64f2c1c68e91876a0d24748939285df0bbc13053df846a4f7602185bb03554f6e13d8f0b8da63c2a9eccce51e4a35729ebc1e51b154f5670788db205a0d3c74e53d3841e395446f87f31d39373e31a86ac84a319ac6e7424d84a20cfc12653d18b7608da9e7c6990f054f3631a8448a3ef47dc59d53bf967249263f788d91c8d47de9e5836726124efc56991f715792fd65fa86c524914f2e1b58861224d44e657383171671449e89c8aa49087449c42151ef8bbe47ba9e4ce2f1ac64f1e14a8e268dc71b8c3bc5139a272364a9e2c35f0a7604640a850518a7a046482853c386f20ea272ac3670a7a1f9c70c8e54a783063c66f8f251aa13a761c58e9ca77f46c455e53bd9056081c74842978fd21fbc41088d9052e1e0c0c68635046946d61c191b4a7771b1491b53b98d8648da9dbc3670a7a1f944668e55a2e639543c153b587521afc5ab504f8a7a413c84153a3841e4e261cd9358a6d31f9c0a8533783922ea48d58c109fdb012c7f6532b8fd2208414b50798fce386471782931c4d12be257803b0036048216cc1350aaa0b6483c815aa6130724573530784de49e6104836523620e043f651f7831e) (ReplayFast.packedGroup 6 0x484c1b6836b1676159c859894f12a62ce455e8241262120961af853d0c7a20ac85c88cd05224f8a1a9c20906be0e04137853d0c7a20ac85c87e5119a4f8c14a8e2e85af1b1c63842418d8a18f46e885bd1b99088e5738b3d04462d6c59b832f06a626941208ad3071e0b8459c42418aae09bc1c2832f060a2ce41af87052156430c82a88e10482209416b49a582d22a2a1a9c32315f1088e1a98b5b04462b9c59e836d076a0e3c0b48b37151645ac55e881795f2205c5694223966e2b9c0b48ba9068a0d241b58223167a2cec54586b5119a38d455e4223934a088c59e4ba9876a0e3c5d48b3c97b7383c411882b02b2090416a4ba996762a2c2ab8ba921222b4a5d4c8df11ca38643fc8af91ea646d49f58b2284472a2c2ab8abd044630b440b8bf6844718f4569909104464b1c46f4b5b80e628a240bc66b0aae09bc1c293e90412237c3f9881686a701cc909838d068e0d4c1a4836d06d628a40b48b5b037603641304b5b966e397c60b8b5b182a2ea45ed85570a7a18f48488f079ca21e0a72fcb371b262a2c59e902d119a2af472f8e3517ed397e2ab838b2122237c9638b3a902f205c3ce94130495385e13793e89b6f083c16fc35105be0982605c3b5066a09a479989b31a752e0689c8aa49367483c57c48438b6a397a226c35b1c2d0bce17991f718290bce3628c0a85db36dc78385a2835b17040d641ab83560d4213fd425262909268678b8517020c1c5c44229873e4b0c1348148844f0bb419941ab85e609fa076c379108501ce075817901d605cc03993d904924b242a3839306d63b448be83b5044e074c0e480eb01da1ae49fd8e8305da146479380e308a606ac21b929f273a32720d5c093282a0232076c24927b20dac1c98e4d22fa01cc11381d3039226cc9ac8715035645a2039c0eb02e603b41248393044e074c03982290b764bc2114c2271672431459b4073849245f41c993d906d603b411381d303924fec1da82eb263e03b411381d3039203ac039844d261103b6124839327b20dac1da8227039203ac192826902e645f43b28763136609242b5917d07260dac0e98e8525b23e540e980eb02ce09fc1a8822925ae4c140764f9584923b440e980eb01c6114c7f28437256126ce9ec836b04920e4c1da80eb02e645f43b187651c9a09a4192822703924754107823506a226cc3308f94a3ab0924768839303a603ac96c8d5723aa318c04992e1011a3c9ca0ac03f28295096010801b01d13bae71f8eea9e0f3c1c01280e8a82b114c21753ed8316009c00e8145060506ae00b81aaa6b3197c36e878a8d730e4c1b692f10b6e16d43c542d987060c2413782d884ff041c35c827ea57709bc8ebc38305b140de1af853b206d0d066da81b123ad09461478d5c844709449db8dcc82ab0d04111815484932cf41249308a24f077c6bd424981d605e49ec916b049112be2f88daf15a619ac6da8fc11dce16dc3c542e186be3c12124d3d906d650540e480eb0492083c1c7912702e60d4425782e127f512be107836b071e03ac0b993d326b1092695d8b3b16722b4ca028e4716460e244669159049111362b48391095e32949578039007a357414a844d1b714aeea0a9127064a089c95d8b3b15f2501459193ed01e645ca95dd2bb260b4c14569536f870a4dba9eac39527a94f669ec930898171b0c6055423831e3572746c6c50c7a36e47468db2a7b350549ec8abc895f32942578d1ca7b3089c0c781c9014e4f62a10c18f15794be61ae821d05220a0c97c502fa05e42d43c5541f8e4a0512a0ec36d27a5506e1378c70a8330db48ab5417848e35eaa0ac1d3044d30461d18c1115cd0a6e1aa829a85c30b848c7541385a6056aa08c141231d4fde38b93f6a81f11e4297540d8e2e11e427053f98d7e1dba9fbc721225d4fce2f38eeaa7df0e0c1c58c2ea7d308241ae881ca7c70d843c2533b8b0a170499d53d3871a4fe29e3c7031b753cbe1ca81bb0716155c78c8f2f05f50a2e408881d051608929dbce5f0c5a4fba963c20906ca204440e8283249d45ae1b9916aa24b09bc1bc93c3224a0b5a0ccc199258d384670893c293fb39341b989fca75f0dcc1a85381864e0bea9a5cbf50fe54ca69e38e2e90870c1c42153258b861bda638c35f18e24f1296ecf4d247136de011801d01d119361cf8e4d0c9a1e3a11ec71d27d1089e9538ceb044e36dc745823c9b6f36dc9fb8226a5930dac1c98e4d21a2193632693249b6f2a9411e822727e636da8fbc6c718b140e631a82369cb30e0481c4db783922b9c1b592c11b6e396459d4f958ad645f435c8f949cb32b4c1b5839323ee39641038e5d86be2be41c0826f10664b2272cc35f16721b145f98e5d1cb136de05192dd052d36b62b385a3238e1a343d4444d8dea15142978ed9092e1bcc2de844c8e8f36dc3a38daca5bb1fbc964c8d917e54b1e05b823297e72fcc59d52c187264a6a894c6bb08f609fa11ec23d1679448e1c7836b27a508f611e8aa49d3b09ec17d4c6183760e549644c5186fe4e02612c47d0d79271613789c4981b4ffc3cd49ff8736039c89149c9a69607ea4e2c307225108f611e92a6936b09f41a849b38b3a00a413f423d847a33aa35ace0f11b63a7211ec1c9044e4f8c11e836b071e083c1a88e4d253618a442a86b50dee0dac31489c4847b0dac10781c9047a30544da89b3276e)) (q (ReplayFast.packedGroup 6 0x140c70e423b86de065c11d545181464f32a27d2df1e9a056aa26c5f106221d62a25c35b231a44e444588931c321f14a24d29d0e8a0ea2a23c8c3253947de1ad863d20fe4d32257c657095d22ce8fb88b28d7315ac35c8ed122fa1974325868d1dd54cde257917d0c964cdaa22c36d24f5510e346856708a91ba632e86e90f2151061c5906ea7970d549e54f0f84123c3c848543f8a9a13dc2b8532b86be05426ccd32b08b110461c49138880f366420884071b2949161969244a2bb037c9bf4c2584fa309240dc81b22b9207e1c0881ea1ef158487b51038aae440a865c06f219550f658184fb160950ee6ab9434a84f0d64a134d7f9afe222a982c54f260a15c2a1ccb1f09ea2cd25f0c37f06f60de45f054378ad2035c22d5435954250ce27d8a9ea45f0f040c3922ea86332cc2058cc29f0314047c044a38572128c15b542f86ca1e02a16c36302a550ae3f392c6a8530d1417e54279f1e054a964c5b925912dae2a785510a9a2daaa10d31507b950562a785511465504e2a88ee0a7d71f9c8b980a306de08e41a790649c1741948b9834f1c154f9e4648458a47f02f491f53d98ac2138a9acc06f07e5006600c800f0171293e20b8a4ea6932d1c2808b1ea6573f9c1f95243a486288a940d2811445367674c84e09b3336641fe8d9ca3eb1b940d085c89937168c10991f487f7327c64c83fb19354c562c283f2a6130dc43c85305a0ea2222975c54f21354b861a5834505714afe83b81cd072e04f47e550639d860eb2082c105024529a60c292be94cb418c511411d88ee0472527ca6514d2443c5274049816e0124224459d878616742c9873509c14b2602283dca58f0d640a952bf831208d26c4cd89193a07846aa52b186b62db294fd00d08914a0627d8a24a48713d4513522f8bd644ba907c38b220948162dc83dca3ef1f149a651df960a13bc58351d986fe317a8eacb2909de2cca8e5c38d071e3922024c04b009145fe0738172a273153c8bf50e78a921112867c275219d438e9a482bea19f09dc97550c387160e0c5804d4d830a3532831c50114594106059802a823b09d408e50398b82409215ac37d075503a67f584a7056a1292008c011001e03a27d6cfad1459126624c90409f7b0dbc8ef4f9588f21c9c2724e8f89de3c8a6bfc7e702a5358601381429a9b061c0fd4d4b80760afa645c5511d1e056a644cf9509ee13f45904c85854a472a0f3c2731f79077e54d8aa9061e2a720eecc8b03ba077c0ec81e51909077664581e703ba32120efcc8903be352a645cc8b1a9a07540f08c849a9b35fc0eb8ca8991735846a681db1915405654f8501155101261b78045009208ea7cacb3109de2c9a799c34f1d1b0d2415f4d779d1a35c46bb81e7191d3a367468c9f03ba325a746c1df03b6362a72fc3f30b2211fa72ec6c3217538be2dd8e289b6f15b40bc4d278a6a4a7268bce4d240a0d42683ce2d0759341654784fd150d317e1ad92bf253930b68ba835b1c85305e27e8aa0982b0fcc22a4c0b8ff205725f9ce0f17bf20dc9a64bdb870e44125e3c38120c52ea6340856700be45040154b81958213dc55d4b5b80ea4c324fecec1166213d458d49e785761ac42e2922e938f00648ec49c38b3a164c39c49a5a78a3d348da49a3870e2f6a369c6d318bd230605a8eae912b279c22d47b186fe22548374753873e268a35cc5470ace1ec43c4878f0dae0d1434687a6895f151c8714353a2e2159c1a9864b0f610d4e7ea933706830d143d2422395ce0d04111839306a6159c5ad81690f4a2ea41b58c0a86a70d042b390b3166e088c75e86870d1a0e4c3d286fd06a60dac5c08aa5095e1dec35c89fd2502151c04a90e7167217c468b44af967217c459d86c50ea6393c4604353966e088c1a0856721662a94257836d06a512be11183410ace3af4343868d166e42cc1c987a5154a3a0c1a9902f0d7239349408547012a439c28c8bf30be2341c693818f178e13cc5e0435396722cec8568abc835706ac0b3434195ce2cf45d4836b134a2cdc2578b5b02d2088c1a989c306820e3c06c820f06a2474c130801b112e4054468878c938712bc57c435380e60d4c1a08b3b22462a2a1a0cad30cd60d021a9c21b1386271c5af8c2d06a6448c5ef4bf7831e34124d2c223154912be5738b3d16b60e344d2836d076a2fdc1118b37283a2a9460b84af1829305e06c8db6982b2fcc4d24bf7844626941b6902f154a508c55e4bf3a83a2ce24d2c22317e60dac4d24bf3966e2d6c9e98ba902d22a2c59e8bf315a6448c59d4bf38aae424446f8e1917e52ea611189a5954a50846ae88259fd642d479284488f67071c34882648b0f046499593c486a719ac1af90c711be23943f387f922e638bc8a48097022a044405580c10f65090677385d90b0d088e1118e850ace2d6c0b4824115ce0e4c18283b506d60db459b835315162b4c1c38af916762af4137820910490d4e8598b3b16723a3455e424184822b9a14bc3670fce38648b99243014640e2120cb5b02d2088c2b383930f4a3af434686871d0a09044d2829706da2be4137894f12a62ce4092854705ae2c8a14bcb3b166e0a5c1b5835315a50a5e59b8ad315161bf457c835304de475c4a78953165a2ce439392491cba168c14b820703364f9a1a9caf906a62af24d2c393065e09a479989b31a6d09061c98b370646) (q (ReplayFast.packedGroup 6 0x16742d083c10052005c0128ba908ad167689683c10b3a05044c048f18a960f0c1e0879509c2153c2a883bf085e10c42c9858b11fe23c40458d890c4123c61e0912d11e2057c22b48ff88ca25623cac54f0a9a15442a583c112e627ec22a84570d02035c4f7846511fd013629e85710f2a01344afc94b09de250a3cac53d0ae20f041e18795009a16a429484e11b12250c27e895e9b131c744b64795877e36244a187950fce38648e092de9b131e541b387e71c322dfa3cac8df078622ec3ca85e89afb395c8a34d6f8d0211526afc6bf021e48ea61fc55d1c7d16a61df9115088e18d4203c0a322dd01361df83c30a8a12945f684470d7e18d40518988805b105c2d4802d07923bec02640798c5a18bc133404d809a03c420b807887f7101c1fd4c3d86ca18f429a878280f70fdc03d9008879700dc1e54b938a862e4a61cc72109c130d6973914698670d9c7219146916b017435784b5116a1b32610c4230121307e07a93029813015c077803298070e2429a913897f72bcc1878b0297370f049f94b9780be3dda5c9c36d0f192e46195931a93470df41aa826f074a268c41b42ef869e0bba5c6c37f0a6a512a5c5c3710a8642825c3c839107e2e0e3f38e19106a2dfe45e8e2693c30c3c9e149df87261e923d6d2e503b60754646431b8f5a0ffc18d47ad9bb210246f3466983aa35ea207ceaf07b90f363b18d9286370fdc6ee4195832a16e43b08d9b0812369a0cac1950c220c6c1e6927918690f3618d86130c220f3493c8b90879b1d8c30885b5063619a41e69279180d0f368bd8b1c86370c6c0ca86130b7216d42dd86110b4a1d8c5c38b03079a1eb45bf840f061a2fea3d6c3cd0ec618442dd85b50b72184c0ca831b16061eb45c183071b8637346b1863d22a51eb63b18611032a19a458143cd86361d8c30885bb0b6a16e43098195170e2c0c37e87250e3e2e2c1e68b930cd30c4c6c943cd8dfa1d6c3b185a50c2216ec2da85b90c260c6c0ca8b8716061c9438f8b8b06b60dfc1e68b8d13be278418990931b8637446e68d63106e1b0431b88db20121e5c42286690f590f36308819516061bf41e64b8b98120f346014b8796060a042d286fd081e201c57987250e3e09cc58a8b1f24ba0dfc2a98ab70f3218f451bc8df1c32451a403c30d153d103e6e18dcd1ac618f401b9134880b489470143f989de462a1e6c37f0aa64374958431b8c16184458c87610eb6182c2dc83cd1bba0c6c1fc8b2f09ea2c947348b3687f313c4597431b8c16184c0ca831b154e1c94585830d15f50f36309860b146e0fe4553860b032a0c6c585830d15f61d6c3b186110b762e1c3928273057232ac6cf431b970e1d843b186110c1616e430981951b92370c1e6831b187e30e4890840e879b1d6c3b185b90ec2184430581951b9230cc2028c45257a374218dcb870eb61d8c2dd82bd0c22182c2dc86130ec237242028aa7164a13c45978725079a0c6c01d840f1b8510163b085b9170e44843ad87630b761844305861324f210146e48dc306b60af4087840f100e4f0c72292de900f2e2c61087251891103e1fc840f1b8e201c6574b8b97162d0c38f8afa97171bf41bf855321bd2e1e3058ae90c22182c58c8b870b6a16e45f64b878ec21d6c3058613032a49e42028c1f17162e5c3658b9b170e0c1c6b74b9b8e4a35f45cd4c1f8ec21d6c3b1860b032a49e42028d5f18721b2c61f8309183e1c9461e8d7d89e237da61fcdc909f6467461f4d5f8ec21d6c3b1860b0b72065493c84051abe0c4c2048dc89adf1d6c3b18dd09abf357c61c83131b85357e3658ddd1b8213c41898309187a1c9460f4cab868a0d1c76688c905f110163058b40879b101420788971abe075c6be431b994e120c65541958b6a182c3ad9453032a2d046b787610eb61d8c30885bb0b6a16e418d8195079a514c5174d6f8eb618442da819508c6514c58e43cda8a62c741e68d671b110f36a29816f167613ec5f68b28832b182c3088761032a36f424083cd02de35b46d343cd8ec21d6c3b186110b7616e4309831b1b7a024c6c483cd0906333c6b781e11ba136f60ca85b90b6a182c5f68b24879b0f3465c4d658fce4b7a202c40f080a36f40f08d649cd314fc2528dfd8a5a15da6f1c36925c20ed26b6cb25166e13ec58c4d6781f611220cac5b5032a36ca5bdc11917ed06563b087630eb6169430885bb0b6a16e4309831b146e18f40ca8b9d1f522adc55e84f509f62aeca2a8ab896f3151425241958c7a024c5bc8b7b143218f403a8cb9191a32bc667803709060a440ca4b7b8c7a2ada5bbd40516250f366b381e11b8506560ca83cc946f1d846d3431b8ec2467418d43c780364eca18dc7610eb61d8c30885bb0c1616d42dc861328ae0e8c2d2873f078e0c6c6b6863d146e50cc39f83a31ada18f451b8b7716f30dac8254b7796ee2de427a8545209a2dea51bc07316fa28dc5cec0b5046d0c6e6ee8df71bfa37743658dc91ad20e8c01b831b03250f1e3b0875b0ec618442dd860b0b72184ca2b83a30b4a1cfc5c78b9d1bc637747348b97078e35a46fb8dc90d965162734cb8f173a378c6ee84811bfb35a46fb8dc9006e401c73483cc9bc713ec27a8b9728aa2e6a6b6cdfd1b9a35b46f18291006e516618d9006a8af184c3ad85b528a62aaa968d2d1111551562a2904ca8a70db43c54e1d8a7e) (ReplayFast.packedGroup 6 0x282677283a694074fa441c49fb8a7a509a4f7c0651ec9278e2c2873293ab311c6008c06939b0df41ac8537138748940a949a9869e0d2415b499f8c4e176c0ca86229303005c057904092f72a745548315153125d68ef8b0892db005c2e08efe92cb004c79b495395ca0fe4573490986320eb23fac35913c1005e00b8908805314dc8c68ec303e5005e2b68017005205e22cec0d507363a22014c0291b8216723f5c39b2065167600b859d02e90f062ae87a083e70d64478401792ca005c3f5836b0fea254c01483c108aa11642b38561017607cc4ba8a0913de452429b8e0f11124ba4a1f89cd27a6280a0f9c99f078200a422c80d9017611542b3854b12ca005c733945b03e6278c969914892cb05a44cf49598ad63af22fec38d0bf924ee18e8eac9243153c848491999ea505c6da4903871e396a47fc6190d551fae88a80170052196435445fd863a40122c9c6c3285d162e2fe890303aa4cc2221c6170eed0efe1c48f0e86370db494d404d87261e8a012c0d904c9005e48c802907820efc00b8fe0803f0d949a2401780520f047ef83bf088a18d422c80bb08aa159c7c880170bd2007c3fa895312b251144c084ed004a25ec29a8365229a23fa012c4ed12da259429a920e803f1fd44a9802907820efc34b801f014638ec29b8363009a50b44b287eb21ce204c31a90a51242036422c4017802e007c01483c1004a03dc22c4025802e38ea00fc3bf088e162c224401780521aa400b893b063613b43fa89531ade51140148593003e00942218a1302d214dc6cc897b0176483a221c6350fea254c29a914711ae20d449d831b09da110c71f854b0ae1009601483c1077e3f8200bc0290782005c1df802501723f824cfc3c1005211542b487f502e526061e0801f077e4794218861b1ed125de3de878292131fd44a949039ae207646c5486181aa46223a5c32f26451d1e1b488608e8b1bf49fc40298052413488a45a99e0e431a014c5a9005215247ba40298b52240c4a9802909da0f0429b804d1212159c34984570b3a26a405d8bdb28b51d061be934c8b3316643a08dfb0e8a372a3a0c7410e96374a2ccc7471ba1162e2cc858b1c2125ce29b8bda92230dec1d549038b5200a42ba8c3e91df02d473e45a992b216a43fac55b0a8238fa2d4c5a908ca254a2d4c5930b321a544e1802909da199c2c583c1077e16a447780d911a2115c22384450a9615842ad80a3016a254c33289030fea26044fd899f06c6054c3f28e0f236a05d4a0e89d4920714dc4a948f9a83205d23fad3050ae20cec6bf45a9938613b41e083bf11de03644688457088e15842ad80a3016a254c2d48a0f0fea25da2d4c5a913f6267c8c583630a6e35fa2d4c5a90feb0e2c3cac537260916a64b988831d6a462a253c38b26090f0e87d90f8829f028c0a741f3809a284a014c3c3078216748ce8953077e00a421888f8805346741e083c30b3a007c00b83bf011e023421781f303f205e41e185930b32270c34a859d0052240a1e1c029233a164c2c583c1077e3bec218842f0c42022c0b94029a33a254c33385990b261fd434a919d12a6270c3fa83c1077e0f0c2d480d911a2115c0148561094e14dc3ca888911b624422d4c31b0b5224ea4e1c3c10ad2039c22b490387820f0c4818567072645f422b83b502be0d1c9ec82f91385244648890c712d938ee2cc858b077e4ea422384491c23152433240298052005c1df83c3262e3f14090495f86fa50223fac7f5264e152488a47958f2a257a4a5c0d502f1250e18383551c2246d23fac7f51f8524be1b490928feb24442b389df0dfa373c1c98269129624bc8da81350fea39ac71d894328324452a33c28f1ad13bc61c18135261d278e02689a89207159c1e0801f004a3bc422a48f991f2240c23089e291f3119422f88f8a8cb1d848be5463874605d2a30cec30751517e1cf8268a8bb186c047545b809a25ea6e6c31d1b9935be1e085671add5166707923ea8af159c34a8458a4c349841da54558a761b1c71e545386e619643c5544b831e3542826c549209950ce1a2924aa7e74f14438848ea34719648d15059841241629f0ce2d22614b961bf92e490c30c7443053b383520af28a0c36922814e4e34086a8a5cf1b0c84352e586aa4e4c9f051d784de0c2c38391d69ccf0efc33180b51ccd4af62ea81b8a10f0d6c8435177a2ee41a28e0ce4502a14506139831d057544d61c682f8a25b0cb40cb82bca2430e249825115809a2592874c37f2271437e44590dd9c323d4a4afc95f0ae142861b6909386560ed2826c3bf21d1412e2a18f70a00f150c7bbc55d0aed3bee18d893a8df31be43bc4ef78ab2138a734c38f1ded390e2ac85769c07158c2974dcd86d24c62503c56713bd24265038465121137062ad914086370f041df831a809b01346e083f70782367a6e0c3bf1b3535f66be92de9b7b0dac9604d898302060c40e4b9186d22e425d4c121095516a61e0801f002e0efc218842f0c3a02322d0c10f25bd0136026893a8b3b0f042b480d708ad013602683bf0b410136445859d009a13b429e83c10b5214a44a985710aa2153c488896d1f22115c34080d712b2119447748ff8f2a15c2478c37f0751013602689530b3b15042d4404d877e1674026888b0b431f9c70c917328a2451a2cec3bf078210bc218854b0aa2153c3ca88f10c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x323c18489851a4224aa647cd1f030a3542643c1d3002a06144798fb9031e33fc47b83091ac527ae1b4877d076624940c28187047a23cc0c7898b990e35440ed8d48847b0ecc0c3818502d208f44c289899aa2325c0eb8d70930b0c5c4ad48f58d8a1b2c4f5477d930a244c1b4858d0b3e0ecc3be89890de51df64c4896111ea1df44a748f582de23aa3bec77d11ea36e23bec08b02d224dc4ad9327121a14042a8877c93134ff430e8619024e24dc4a7845f12a926160c38185130a244a322c6451c9926161d981fa8c8b36cc00a802301d602e41b48187030a37f41d98d4d0c8a335c66c8cdf03aa26144c58291131119166a68187030a19140798c97190e07546474dfd876637f40758f889bfb166c2c68665002a03ac00e945d27f924160c4818b06d60d4247ac905120e1b1447a4d4f8cc60dcc5344d3d82322492699c36b0cb629a2698c187003a009c0c5814526860522697c93107620ecc7264d23860e0eb211ec23d1a43061c00e802703160e349888cfe847b0614495823d06120dac6a88d1f831e2452689d2b11a2320e4687c7e71c323f52681ce190fce0d846814d0d86f20dec4d04d0397ea4f22680c6350dd127260c38015003a06144e493fc99ff061c0c5913499fb0df41bf897c852f154c84d829711bd049e093893f19f714fc2888f7098fb14fc7214c7b8a7e14442bb4127824e2494a028960824f16542c68187002a0074013818b0a86412c27685110a16145409383dd07e633ec63e8937124a251c237816b028a243408c90fb134a31ec35f892b01221e3419392fe98fb412c28a8015003a023c67d85950a160fcc288858d07ba009c0938925126e046463dcc7b080610346914c7b98fa0fdc63d4cfba096144449f44a99bfa12a267cc16b11d5268e36f92b2858f4cc4492823d847a3932121c53d210d08f667d8931058e009c00a9331024200741218969073e0e740a1890d123a33e449f823d128e04d44d1423d8ac608f267cc187023226946868cfd128e0b4c38e8d1e848733ec498826f058e061c121891d0736243467c896122ae24fc63886bf20fa05d267cc55706f20d7c9ff91ed277e3602121c79319f608fc1d08161058e009c00a93310242090c4b082c7004e0054998812122ae33e267dc2c7004e00549988121003a39341c8838f0726050c48e896904862584a0c8cf9927e0464689424386be09bc0c381851a4236046b18d3d052a0b4c1218e26858f009c998801d058e050c16483911c990b26492830712610b1e9988d2f124a009c00a8121030e06141848913058e33ec67c82c9052234049a28cfe858f0c244898187030a0b1c1658d031a220a449a28d0e9a5f4cc40c381851a5e0b1c492828f1a9d34be9988187030a34c4697828f124934c60c2933706120a4c14789131a6234cc9a2c75b27f94cde4929331802a009c0c5818505720adc3738122a65f16540c3859f03160be417f83990e6526de4dd863d136d4c9e4ad89250d8a258298ec55d21c14c5e39884dca623507c17d52ff868a0be2322c0a7130504a632281290f4e14a43c783490c651f7e6e887dea5ab1cb43d052d3860e506a955c6830f5149d60dd8eaca4d3019c03788d0a4c3099c6bf8260a42315841f38456a41f13cc98e51eda28a056a8f2c3cf1cf907b60f692d4a38f14e441851a986fa488c91f51a7a556116409586671ce9049609287a4a32f1cb439385a2a31b41bc70381f2a2d314dc8c6515f8aa248fa83fc0a725c6442a374c35b20fe0eaa24bc5490dd215a4752847508b6115c8af9033092e1e428afc45b08ae40cc5f647bd8a9e14cc3de8f52a29b0f9c9ec496d841e0984725896d046544be2ae89dea23f0d648e081f2a22b1f9c70c90789acb043c6b247a18ac61e8271cc7e71c324b7c71c8780a2270dc43c651118aba150c3d281250f4d43ee29d811927e543e634686870b4508ae115822f06a1427616582c71af1413669c82c91a693e2600a801d01193b262b38ec8808310042338ef91f11005e04d8041002d40e67f59039089141068f690fc824b17843c7862d02493ba638f814a890b176477443cb8b6612141e550338c5a178c2d1501d8a6615c27f0c15d11974b7c46591729f8b155c7e24fdf8fca23347ead173228e3f360518635212d3f161c58e0f11b645243cd80bb1f7b199c8cf4f759b9237e41648d828e2711bc2a684c080b7016c25e87129c3f1ce40f38732802f005c70f4f37802e4cda35cc0170d713c4e00b8fbc9937005c64d4f0f802e49a268bc0171a2d0d4e00b8352912b005c44a46d3802e1b4a784c01726b936b600b8dac9e0f005c9fb4eff802e3f5277dc01726d50ab600b82ac9d87005c93a4eb5802e4cba744c017234d399e00b91689ca3005c97f4e3f802e4c42440c017110138ee00b8f1281c3005c0704e2f802e3f32708c0172421374e00b915e9ba3005c8e34dc1802e427217ac01705e9366600b91969aff005c77f42dd802e0b72324c0170c9119e600b86789adf005c8d44c47802e447a61fc01722252f6e00b912e9427005c88848af802e3c2236bc0170dad221600b8884824b005c09245a3802e168a015c017005521360fa8e2e8f770da493045f7806e03ec8a983c90436213445787bb2039172e032841f07e6456427445a78b96169c2fb49778a6a153c4bb4a0f9ca24662081c03b0205) (ReplayFast.packedGroup 6 0x23c182823d12620d642078961074224aa207c58d0b3e0c7c19386f2875b2d5c1d442a984521afc0478305047a16342cf873f05521bcc18f893112c224ac1ac83a196ae4f0a154c5b3011e0e8418f82a9081e08f40ba82290d7e0c144a3892525ca25a40a586fd075a13b480343a1855216cc2078229011e08f44b783a10dda24344958947127e1d6e09a920e87431cfc19942a98b66103c39f8229011e0c1411e8175126e0c7c1548e4d004e00740a1896f047a061c1d0839d122a2474495835704121fd46bd875b1a750e864b7818707420d641d488371c1e236c4b4890d129f45249c790c6926f16342cf89ff0ded103e11e89311396260c0b58229011e0c1448a894f123a0d5c29b837b0752101441f810f0a9220d4a1f8947081e140427e8937223224fa207c6bf00520eb44b482c78dfa45f2150cfc5106d08a6163898b045223ac0b5894e845326bc4c5822906e239341bb818b030a0afc08785f7011e0c7c64385b3060a0a841ab83a91f6620e2114c229011e08f419985b3081e321c2b6898b011e0c1411e8179130632ac29b8cd901ae462266cd43f128d32ae44987c507520dec48e49af931608a4047823d135e0ccc1ba83971c9926be4c5823d0ada05e44c185b3011e0c1418f8d0d122a14dca1389af18662582643c22912b531f62a493bc97e713f480e496f86fa0de44b7498b8b66023c182891506ae243489888390fce0df411e818502ea15045f989611866262c8b94bf3802a009c0c2878d06e204844928b6f9a3a36e414a8d5c93ff140c63e49eb8a6a15c24c6c10f1c3908a611e82291261260e0c38189073627aa114c08f065a049c11e822902e9103e1aa8357131908a648a89cb081e023c114832d024e0c9c18289830c32195c35649b78a9e1e6a4c1c983129d08a60c3801d004e0614114917d1e4e1d8c07c81fe93070d5c4ff8be1075220dc46d891d12aa24844b4440f804e023c00a832d139604842cd858d030a103c3328db91a3a35746d98295136d103e11e808f065a0dd4093894f060a061c0c4818b030a18640ff898301160d441bb89610b1a00548408635081d272e16388ea93930824335918493571d948be480ba07e24aa150c98f133a0de41ac87050752447c41b852105410eb63aa90710759200e8fd88388ffb150c2bb46458a6a317a2fbc39f1c9916ce11e8930858f24540758015004602e49c541939a7a24fa047c23d1262023c1638d4d27fa074c0c3818512b624dc045861b085a10ac21288eb12aa19140c2830f062a17dc2d981931aaa202c6a945b39b2e202c6ca41938b6600dc0c98803109640222fbc187030a35246b98d750ffa16cc2328d0b129e17dc73e46459b0a361c6a890171ae10b264e583a8811f35341fa859527fa1634163861f0bda08f4498895b122a0d5c16489ab129e140404786450dfa2724495830f13c2272e838875693931bf40c3818b05f21cc41bb8969269e4baa047cd4d002a00741fa808f01f22dbc0a089cb139224325b7c50107ea0074013892b02860c3c0148b6f12d1272e09581870316050417d890d06ee2fcc70049ab9a9a005400e808f01f216549fe858d0c3e061c013818b02d624341be89ab0256050c4e482fb073225a45f993a69393135426f8731234e25a24d5c37d12b6191437e89ab061e24ac3988969269e46624d5c6fd06fa26ac39889690d1207ca4d5c3570b2a061c2cf892b0e6a4c7448e82091ae234dc1d2875b859a3b92322c18705fe1912164cf47002a00741fa808f01f203ec2ca858d0c3e116446886a108950b1e4e48d9327fa353430c861d058e03e411e859b0b1a061c0c5875b0cca15243c6900f068a049c16482f902ea4e043928cab02c6115a3adcd4d01f64ff430e858d002a103e2078448858f03ec2cd858d002a1d6c16386e10dce19941ee8448858f08f40c3818b024e05d48be82c7068a0bec6c982c9859224aa163c59b0b2a27fc34a8027002a04840c4818b030a0d441cb82c7135626844e589d30cd63362322cd19125508f611e8391071a321c67f83450316061419582b9056e347c66f81871a321d6c322858b1225347e00e8e9299ff08f41c989690b3e08f41c9838d0b2a1cd466f8c87071e33fc19489131a3e1c144ad4d1f830e35e40d8891c99ff167c11e8393071a165439a8cdf0722061c67f8d199a32347c8268d369a3f0b4c84e8d709a33364484e8d3899ff00746b04cdf847a0e344954cd7830e06146ae86691b25321e11e8391121a321c11e839312d1323e19789c8990f08f466b823d071a323c4958377190e2492647c557047a0ddc0c388df0fe6323c0ae4cd99ab634641478d8e991f02ec1bb8c8f0f35335e1c7891c991f199c48c4c8784de4fa448a4c7784123b8a505c4931eb126ee2878f7093730ae46af82b68c8b0ca49fe423d8312062c11e836d06a108f611e86450c6a39344dc89ba93db1a643cd49bb93360da44c68983280a3abc4c849b9847a19144c18ce5135f06144c5c2211ab9260e00a802301f602e211ec6451c9a0ecc6a68187030a08f447ad31f130508f61b48d4d002a008c48988f503ae02e411e892491eb061c0c282211315075e0c3818519b231dc0eb8cd68efb1df450589bb0d8e27b23bec8f5135e1b0c4dc46459c9a19143be49eb81aa09824c2c1851ab91df61b4877d076624944f58c8702d2)) (q (ReplayFast.packedGroup 6 0x85a3bac4730a0e15841f78c38842f085c7858e2f0da6182c3ba43db8a0e0f6c29f8f7087b70f6c0b9426387b61a140c3826304ca0e3c66fc0d902e1336e30c8f9a87b71a1423985070736463c0738f8d256e04fc09d8cdb04524e341339117005606fc1a782170da6337c35e85a307b64df42524cdf8ac23b3422e4cdba31e504423985070ac24e3466cc8971b39334e1b68efe8f2315243c84cab8d5618b43564c9b840600f40fe45fb80a6025c2fd4c8780e23fc2606d15911911f7607f87dc96af1c6413d82fc94d314b476792a32709284623a8ea48dc706543714a0d91a2227427149f78d7e4c2a4f9c5b70b6a1e224f8c50f0aed274e009800f029127461bf854f1819273e11b89cb9fda11224e2cf09231d27061ac8ec4937b0c54482499386aa264a389c4ef0e251d6e1c1875a93770464a2a42ef86960bba4c6c8dd131926c629f89ba90871a8442149a38a8e268a4d7c36b2635269e1ce92aa92770e3449d49a1869a38424cec64f23590a2e1ae828a9337088497c415586c6055241fc36720f106ce0bf81b2903720fc40d42df872a0b7a4c9c307224926461af9328931f0dec87a498d8bca4afa4c3ce89193503b61aa80ec930b0d544e2496f873236b24b4c5b52675258600a93b092b70d94927464d86e619324aac3991c7d251e2b191970f4924ae2b1891d86da0e4c092491588c211945c7490d88e614148a64125824a3af2485c561273109a61c98268920f1bf45034905a8c215c2480c0b525091ffe0c48185016a08ca0c8c32d024d00c601887ff032123f675d845691f7061c4c28d7b03b236ba47bc5950b1a4ff46a6808b0c3d23d6482823c91e71afc969429b860e09bc14d40ef86b20df42a883ab01de384a202c35902321012475c373234523a61ac84048f3b1cd40c38d7b1a7636ec48c82d313411d7e1b9865914d11bc60c3801d030a4c820ebc509234105ee0c5818506de0ada091c4f52315008e00a8027004605ec281812303ae064c28585030efa16342cf86f11a59075e4b0853d004605ec281850b11d20c142c6859f0de2009c00a812303ae14241ee84ed0f3a256c61686c306fa0dfca2386fd0ebd1e7629e8991208223ec3ce8c3328a2509a3cec37d0f3923a62c68015004e167c0c281232455202e0518e7c8f3b05ac486475f921a45f44b443ad824238721a0c6bf13190be629d911e82f7008c2ac9186811f0dec8fb40238046258429e808f02f617dc4ad82f9062a24941b78915068225548d58cf886834c7448e8e0519f10be64b08023011e05ec2fb853d05f24c9c1b7891502d6410447542f99a0e389a0bdc027003a05141ac817b12b623a44a3890d06fa15541a082f9226230b48f68281106e20e409781331c1e1f9c7f0434192b60c14187932f12550be629e835905f22364993878085f30d643e291311219075e0c581851ee5008e4b0808f0aba165400a80270316061409390b300460eb40eb82f90f4a1d7c79a879d02460d0415f479d8a7e15da3afc08f0aba42cc0118961075a049c998834186de14f44b7891523ee255217cc345024e075c2ae90b312de4cc41828359002a009c0c581850aee14fc09193b5057d075e2ae81d706820be20ebc015004e06140eb43ad811e50cc1d641d78a22048c0eb43ad824e157400a80270316061499882f90aee14fc09182bf0ebe3cb217cd331002a009c0c581850a221dac8a541d78eca1d7415e4023811e45e4047839f0b3e049c2c6859503163c4c2ae90b312c214f400a801d004605ac05c82f904521e740468379075a261c05381d68f3b005429e801d045202343e183ad830e061447a42f9920223dc479863d06f21ba2135c46f21f5091e18f9274811f25844b4808f024e091c18281850a7a476495886bf1072359415e4247811e049c2ca8187003a009c2cf818b075a1bf439e832126620d141b782f9028a091c508899d0a7a05ac820890a848f009c00e8145024e4cc41b78185101627cc2a9899b030a049c405837f26620dbc1a28187002a062401188fd02d602e466d919502be20dc66988db0f3a199c123826b134d23f6053816b120d202e1bf83590a7a264a1d6c08f024e202c1b78961024e25a41bf83ac9017023c09388fd06b2251c4c7816b19fa25a41d4883711b6202a4c7c9af12c20dfc1ac853d075220dc46d903f131e1f0c47b49af9422274c4ce890b06f24e6c8d843ad86b2062c0c2853d075a47e488f4993875a418488f421d906e20e441587e7043a50b247ec1870642264a047c08f12b6167c2ca8733030e23f418289939a620bfa47ec96906fe23f48c689f291fb25a41bf859f0b2a1ccc1ac81870316061429e897d075a447c35f86c5021e26c415f834506de4fb44c9904102d623f24bec37f23190a5e3e281f2811f0d640c58185011e28444fb89d3141a272c1bc87f5075a20dc41c86bf0d8a383c3f389bd236a4b7c4be810f057e0dbc4ce91b102d6242a047c37f011e07cc41b883911b61f9c4d7906f13e630cc7e69172811f256c1828185061e0c644e889c1130e1c0c14b808e9397274c1878a0c935f27c481f89ce931715748c3493f87463f4a49bc30706b6470c3c045b386b60c549f08e60881f39bca1f43a189ee322a154cd3b05a636ea114c2a912b608f411486bf011e0cb419383a10dbe24c4492892b25a624fa1d0c2290d7e) (q (ReplayFast.packedGroup 6 0x25bc7b84983930620c605d815d0ff2239498085e88e3b20c44b18a09138a0df41de83bb0a72284c8e3885d0fe623340ad917512ba1c744c3896a8e3b3ba438e892d026a2522509c37d0aae15544b589490e3a25748ba8c2d11b20c3c3e2892d262e2836414891e941325bc4e2893302de23b4504854b0aae15544b5894907ce3dc47428e830a562832504c3670a720ef41dd91c710ba1fcc3f288cd247e4b7c87e9173123e121c48b80a30f0a18d473249ed890e389a4e2c9b1128120c6418896f077225241f38de693130edc1de86c30a723bd48ba4987877a0eec686852693070f9c8d3471d92de1c7445d88f78a563dc2418c83112c614f447b49819eee25aa47bc555077a0eec293885b0ff623948da892d1dd225ac8a480bb1dd225ac7de90c6906320c44ae487b826a130443d87fb236920c64b1853d106121e647b8879288120c62aa83bd07720eec418885b107221d446b84bf0dfa1c0c4b5912f12660d6c1be944892df13b428a85090a1e25244ae89410eb624b42aa83bd077225bc25f88750a7623ea4b7c6fd0e06052c4b54955873219224a3c3691e0524c62b39298925746247a14925823a0b9248ec37f04120d5c5044887910e25ea489c36b253523ee1dd83bd106123de29185210e0612fa47acf8f029922fe3258032916b0c3c1858ade912b2bac1838b0c911f01ac46242f385e6304c62b86cb18dd1d261bf835b171a14d41d487490e9a4114975488587c6116a440c65b1cc904961c9836d0a920492427c53513fa15c2425cca503b635ea422c83711b60dfc2a789ed07b51ffe06a82648fbf156c22a47dd95c204645894015802a334a092c01502491e7600a891c8ebf005449546f3802a251a378c0151389005e00a8016892f005424b46d7802a1f7a369c01520651ae600a90f88cf300548cb4649802a44422fbc015130116c600a8f368b5f005435c45ab802a261a2d1c0151dd50d4e00a83528b3f005444a459b802a1b4a2cac0151735163600a8f08896f00544b744b5802a3c1a241c0151dfd0f8e00a8efa855b005415643cb802a3b0a17ac0151d690bb600a8e8885cf005473342e5802a3942153c01512a90a7e00a888084a3005471d40e1802a038211ec0151ba508a600a8dd0832700546e04191802a0bd20c5c0151b31062600a8648830f005433c4185802a35ba0bdc015188d049e00a8c3e824300545ed4091802a284a02dc015111d016600a86d6806b00544424033802a168a015c0150055009e31a92568047185c1ee401d81ae05e200ac015047a008c0e986f0802b008c0e985950b1a061c0c48185006a007402c801506720cdc15388fb263e0b9c14f8625085a109417284e6802b016401a8015004e0244090401d8046335c019801d0046074c19b405999ae008a019c02319ae049c00ec17b006a008c0e98187003a009c0c282c300661cfc0a28d7b11f6335c98f8d3b0ed21d8c7bd84251b7236ec1fa8d9f0baa1abc02d403382f6007401381450046074c2ca858d030e005400e81851af623ec98f8d3b0c4a18842128f63011a016437886971b3e366c075803319c905ee0118cd7006a008c0e981891ebe00d400a8027024e0c840904127806a008c0e9833101230abc140873f060a008c0e98187003a06146ae8d7b11f64c7c1e68db90b621db47bd842b084a36ec6d383f51b36367c24188b4806b008c0e98187002a00740c28d1d1aba23ec66b931f006a049c39f87690ec61db46dc8dbb1b4e0a5424385b10d5e1b3445c884b01220fd421585af1b35049e0118187030a4c7c66b88fb1af635740e985950b1a007401386251ec60fd421684251b36369c6cf83cb00ba175c422884f096e0f8c25a8d3b096222fc6dd4031806a1f72011c0230062244c114836b047a061c0c288f5076207ec07d9322806300c401189130452166c2ca81890b3e062c0bc81751306049c3af8373275e17dc1cb816102ca1a543ce4127804605e401889130452005401387ff06de048468e81851aba16342cf86f303222492018c913045200540c4802702f639040908925006206146c982511a3900c609381851226061c00a8027031208a40bd8e41024224940c981ff01f203ac4898229043606146d78ce51aba33d42d58030832706143b48b6e83230a546dc417b824e244c05a8228824f008c4898c8f02f1008e01189131a9e08a2011c9130452008c6998cfc8047244c0c38185024e008c0fd4127824e008e0118d2e824f049c48985950b1a061c0c281fd0c3e10b42158425024e16542c68913030e06140fe861f07ea05ec2c6859f0de6244c114821b002a009c5d4819282f7049c2ca858d122623dc2cd859f004624c40b6936d05da2622093c91304520624013818b024e0644834817b1c821b9c90d4d098e3a47223bec3891c41064e2c6859f0de600540138121030a064c3be8d0922a6349211ec189030a3dac11e4d0d8f8a4ac24c4c59b0b2a515c22b4031812e00c23d6c7ad1311342e2ac850b230d33fe1d18db699fb008c4984cf99c1e3f7a4f8c53f13e1336e41b866720e93366340927c98730c6497341e786de079a3bad04528810f6e29a86e885df383c46d93a7210a4662131c4730a06139210bccdb0d0a1dd42b08263042e03641ed421788e6141c1328217112e3364833421784ca141c39283951e8a099c80982ef0692) (ReplayFast.packedGroup 6 0xeec42d88d72832258c92887828f831e7429b83bd0776447444588df12ba50fc81d8949125a2f6c1c58389121e1f048c7891e97b71e7429b83bd0776153c73b895d0a0224e488e888b287e252446f888c941324cc3ce83bd0776447441c835916d9281634386f293f3183435640598a8e01643c449e98dce45024c0c79d0a6e0ef41dd854f0a4d1b8e1c985671d920b9c37187a492ff1c7c859852d12fe3cac794867b0cea049c929803292ff09ec89e49718e421c5c019495f81464cfa4abc2150b19098e1de83bb04c525461de8c3e861711e490442d784de0c2c16b41298cea04a248bc01d1e4d1f268e484730ad61f2479348f587aa0f5c35c88c78afa116a3a1c7430f0122e646d888c9153154c62848a58aca05ec0b3401788e648449c280171d9d12d630b8777096a3b2a42bc857128122363cd88798cce17a243bc4f7129121ae4a084fd12b921664b5894104d2215e27789488ff725ac64889568fb7503421783d105d91f4e35f91408f9f19ec96a47c988a613aa3e3c39f0e6231523e0c141121d1ee68ac89e88f3b000c4a84759877a0eec2a88e768e3b199c06c8fe68d9f45f426a84df1bcd1a7e2e190188ce715342998642881f14d42078e608afb15f47524643877a16061dd8e768afb11dc128457b8a8e1e7225fce6b111a15c220cc56702490ede2b3879c86031dac3c6429580ca4c542744003852a000c24083010e3a31bc49c4295897e000c29d857b052a0c041db83bd0776149c42e87ef10d64f14246848b021e1afc4a489272282106225fc4bf12d515ee25f83010af6155c2aa89f88af712fc14a816d060225c42a9897e897f12fc14a44198af61c3c4964003800624cc20c896b097f05b425f890e8af70ef41dc8bda897f00d44b18301129244bc37e855d0e3a0ef41dc83bb0aaa24e429e852711f61fec43a91b5097e24b48598c46883310644ae8cfb1281106614a857d0e3a05b42bd890f077221e420c457f821e45022bec301129115ee27c893888330ef41dc83bb0aa61c0c43b4301860223b40b7829486034674281830112810d0632d90968603467428584ed1412258c14a871d288a24e42318956852b000c4994263a5be14f47d740c7a5fa187a004ce190fce4b7c1a08e2680071c7449c8003233a15d40048917233a13b439f871d04c633f40634263a33a05ac2ba855b0e3a0edc1dc852f1422124c73e84451bb2196c09080190bba3d941e1400992ae156c48b873f0e3a0edc2f780090a5e402c28d84931b35000e001890e8237156413140c7940a2502055c1571ef901de2a08e8519b249c40088e7d1eda0f72001c00312ae002c2a0855b122e1cfc38e918700ee02ac4ff8cfd12c502ae28d89630cae12643c44077922e0ef41dd853d1fbe262442e89410aaa140c4a4400b89da4672003cfc51fbd000e0018d0d06b20df41d588371f8a26044b54003922e1cfc34b85ef08c615d46868009000e12040014009876e0ee43ef8deb1bb2176443f40078aea1c7485e4003922e0d6427680090fce02ac00185210bde0df41db83b9000e10648dd8858801320e415a400786b20df470a84ed06b2245c34b855b0e7e02ec22b8007001646ec4634007800e0532001c52109da0d6448b85ef0d2e156c1be873f0e3a0edc1dc8315226220dc41c883d1076383c42b87c10f7e057420c87590176118c8cf84570cce000c47a8007814639f47b68f51060234aa001c2810d2e0df41db800700060a3414a881d001201dc0e9862702363782004c009000e15ec2bf87c90f8e22943e980c70412190c34f40ab86b2245c2f786970e7e1c741db8009000e000c2be857f0772257c41b8839107a20ec7e287e71022215c3e087bf02a24b1c20c80a308c639f484b863500160a0418a8759052a046c0e980770f921f1c3e788a90156160c34f82090ce5046e3138fed1ad5002e2c0800b000e000c2bd811b0fb61ee43e488b900ee1b3c18c87589a1b0d64669c37d141b343c936491792ba245c2a08cd309da3ddc0b58a0d12d5334e48b8541077a0ee40b5890f19a625ac7748f77125a142c4a4887b8aaa21ea66bc6a90da2061a669c91702d628364878fc51fbe258c41b8cd6938b3ffc4934917a33a334c7be895d0a2223b468689630a22142c1de83bb1282252429c917912d60dfc2a994050f86271442e8927122e24b441b8e331419343638e8cfc9a0f1a0466c917121d61f7a67ec5410cae478c8738789008a3892672c4b92331334e4768cd312ad335e8b58741122d334e38e84631271323e2a0855b231e039c8cf84570d224d6426c852e98df25042788948988f13e44ae4bdb91f64042502cbdb12c528062e1878893d328044f489891409304e01f9154938b0ef41dd8553208640fa4c0d00712c525e672383151a0d1c764e289810e3a304c82589789827157c4e287fd1302258a4e2c981138a13b428a85090a1e2574623837f18262522623c71d077a258c4b58941121e0e7c3248371124e30fe36390fa98270ef41dc85530e064d4c83749819302143c28a84ed138a25045edc98912b926064c08d1313892ea631a86a2930315044c04b9b84e64ad25b7d1b70c6a101c7674a138f0618d48db49c5926605b44e24a0992ba14f41db83bd208e1b0c77a49c58e3a243a4c3c3cf236e016432e91c50da525be7e288370716502238ec71d0a86)))) (q (q (ReplayFast.packedGroup 6 0x341e287898699a72cc418a8ae498df006c1f94107820e098217aced905e9319e1ab84fd1d8926764ce80328fc74d3455d428990220d541bd820905124fa209bc137001b1f8c0064c5586fe14dc3e14c5382124d02623c6b7021211fa5f8cc890a32369a5edc0b723051a2634487f4873b466c341839d0c3246f43d1871503112f1e1ad8bf52261229e2d688a6852f222c4498bf5052d190e1af815285cf159c17387a5032a19843728642972b16247d04a098c6a49ba4fac66b0412461446649e58a5e278635d847e91f70dfc47d48a7914e3d7247ac56b142223d24eece3511233c8444849db873a492a4ecc7e71c15275e1b2879c8f831f0459949cd817225224e2c0a3131d26fe31a8444916f249c68341dd812607723e0c7d30f8222dc6898b34916f0d6c45b939719a62a2245bc5fb15a122ae55d91f7165d19c635786711156217a366c5ad0d9a22dc43449ad81ce467a4ccc5210291190632088a7914e217a4c4c22922f91eae3d583dc8bf734444144003800617ea465c003119506ce00181b2801b000c006485f8006217a434c00310d11ebe00187ae8e23000c388498184221632499cc670d86314a3e0c7d3144e2c1c3e0898112c624ca4c0cb2f130205b454491231d0a2cd24c0d1ab157525ae46482648f832c1c3e98a2715a21f040b68a89017a324459a8cf922911f0651387d3160e2b44597896b166205b454480bd0f8246ac59a8abb07263afc897836b0bc2118c58a8b6f1642411ca0288cd15ca2664103884e92d72cbc513816d15121f0459a892708c62c524b1c685233a1f7c21086aa9267156c499495d89263a924a8c32324260d1c78c4949a12e422473e494186d64f4a49cc5390d964f8a440cb91071e0dac32d820f1102244c9ef86ac92671a149cc86ab111e1f7a48fd097123e39f2496c6d50dca0bb2493c5410a2a3dda48fc0112111245e1cc924a818f16d4063490f8a2a3dc2481c65b24410a2e70c828b1dbd23ee1bd8bf08fa705e43e98b2c91f309bc5e3457f8afe4b7a3e9c7d319221f863f08a2691db222c462c7e71c3221de8b98b95228d213e8f38e1e8fa72ccc0b98877166a2ccc2a78b310a6a0d9c3ce8b210fa62dbc42747d39112222c46d87e71c3240f496f8e611c4e2bdc08787d315c922f65b789fc90ef289c1c8892f15ca5014590846110d72dbc58a40279112222c46d8e190f36009c3c1485d81763362077c0ef1399216e72a888a90b309cc83243bb863a0eea42bc6671205211632d8eca8fc3119459747c195a24b2c59747b98ace0b9a3d5c01308fd0b9e3d2871505cd05261bf8e092121041e08381488f3b41247378bf2829301b40a447598cb215a442a854923c6439c76c85c3093e02dc17685ab07ba0fa47c8474d830e099a367c617118919ce5b792428b63014c2c0c0bf077b1f9c1de4527906e222446683a913d61d3469344d7a7ca4fa21dec00306ce14f496f815301fe00bc3d542d18716383c46d82d110550eee1b4827320ca098a1dcc273063e3cba19dc34927a50b2642292b0858f055c0b942b580061b140298e472476235c07f8115075e04dc8b98f8b0fc1098e3f988df23324e9c37e812b0bf9000e00182630f8245643ce8003077621aa001c00304c70eec4ae40038f3a0ad42a6833b058e276c4b5826300060ee43678916858f1e7415a854d129225ac16383bb04c60e7c90a87310f3a1bf426b898906b20ef4187837924964204164869d0f71135e4b182c7858e1e742d882b48957028ca1342c7858e1d544a043bda2b226fa163c2c70f3a2544339826312d615ac2a4852f12920ef426b84d90a4e47221dec2631f2225ac2a482630ad614bc23c86b90cba4c2449342c78f3a14dc1de858112d6098c19d879d0a9a0b1c4ed917913ba12ac4eb875513b225444d683cb0bd11d562a38ff4858f1e742a682c70eb22522163c3590d7e25ac13189e1061e20ec3df82c70ea91d6649682630676000c00ec01d23110eee4b5826328be1e741dd85b18a9a25221ddc5b10f3a14dc1de83bb10ae39da2d8c75912c616c413147598eb21e7429b83bd077625242a68e7710ba13d43f2893922e61fee0518ece8eb3517c1314643834246ba293c4531e4d12ae22f879c86770cec131c263121d0cee3ce833b02d223b423287fa856b1e7429b864284c71e7429b87590f3a154429b83bd0776098c43b83670a4e216c47d87ef11ae222c71388bd056a21644ec426387760ef43ce85370aa2216c46b826309561afc713887790ee258a131c79d0aa221dc087826312c512ae43b891f09da12ac1dd83bd0f3a14dc2a8885b11ae21dc47c8635228e0f3c7c189e508e613d44fa48f98f3a14dc2a883bb077a149c3f7815301463aba15ac3bb077a1e7429b85510a4e1f1415a4877930221dc47c854712d61d7c499496b867625aa47cc79d0a6e23e43ac498182ae000ca3148f982ae000c0ba885986761e7442c886a90ef1e744c0885710ee055c4ae800311f126063ce85370eb121de3ce85370eb21f0643b879c867728243e0833b28322f6c48fc36712c50cee1de83bb0f3a447446f854f067614dc73b894110ae13ec446893886771f0450489810fde1e7429b83bd0776153c73b833b07160e241c2890f123e24b41928bdb1282215c9e281410e4a27125edc79d0a6e26043f7815301461f04504854f077a) (ReplayFast.packedGroup 6 0x18368b580690c1a36dc2b6873522b229942b6851f0c511cd61b589c28c5328b437a8d548c1b36dc2b684e0831338ec17f40698ada05cc0348e4d1b6e01a44d781890ada06668bf832906d6083c0cc8629071e3c447348e890bca07ac4da8e95006516ae33a8e9a84f733bc0788c9c80d316ac6db856d00d209ec976873484f70dac2b2809304f6017c8ff8e3b0bd20f9c60f8fe507a6111c11b852b0cc213ac50285e11d02359213dc3910aca3e140b341cb839641dc2ef86a480d33eec2d581891b6e15b4034865b06d60e441da85651ae64b1433e91590d5a057c229898d100a09ec30693fb16ce0aac23c82371eb201ee6bd8d9f1b3601ec6ae48058a3e189427185b91ba101a66db85ab03120dac1c883b522d635cc0af80690bd224344c6880508ca3944155931e900b1194553406986d60e446b9815f076a15942b6862700d2456428f891503b2369c155900d012a20126b9c56502ce4a4c09d813f1ae5172632d93068b571cd46db81890ada16ac0b983e70bd215841b5921322d60e444e1889d121a025437a85c9140a38442758e531dda3f5c32d93f504a138461f385e908f6384412885d901120f4c21945c987a219840cd86150b9116ae39a8db7031215b475a92c50b5605ca75ac56d0ac236dc753836b22d6270c2328e508b571584753851f06d6484c44e84531d6a4f64502852b0cc216aa39acfbb1b6e15841c88167027604fc69780b72721139e39a84e68557067c14e82ab21aa0942761c60f00651cae31685d90d421a5213dc38d11ba183417687630e5609ec1814eb5913a114c75a851f08f24f6275ac4530ac2394c44e911a9d370e4c3794e9584264872502c39314093a4e1c68eb09d1339a48608d2e838b0714734493b8e6224ea737caab208e2a8260bcc17155105ee7e5813b02f538fe2da93d08a5314a42224e1f8ac6491a3b1c15f0ec534de23c915a8ec700441b5889d25b6019c4a392fb0e7641b2034c7cd00d2446a3a5d2d10ae11cd623c87348b574fd469b41899b6e0dac2b68189041e4b3c9e984e5a71205ca0c4d16b031113861b5874a831336dc2b6836b264606242868db7065e024c19583250a0e13b413492ad1c3d06266db836b1cde38fc0c484e084734f7c11c44e19d121d8c2b08db706d64f4c19587691c7e17fc30585ab1a4e138423c84e502be0d3c197809325264f7432d82349d13500c71fcdb706d638fc737c56d264507666bd8daf03b2357271fcdb70ada38fc0b98e6b87ce0cbc195836b27a60e4473586118ec61842735c42f086e00fc95741db83b603cc66e48bb97062232308c6110c0a384445d4e679ab646da728cb25168250145744e4da8224e8a721c20f06d641b47324b7f8fe6383c3f38e1911122dfa71fc46508c22c6271dc15f02e538860cb920d1c8106262b0850d0c2e0f9c35586ad281a19f40c446f99d361be270fce1f1c4201d471d930d15ba2bfc58087bd15e938ee5678ac715b61ef456c4e2195c22c7c58e87bd1625387e54c8aa1155a2aaca1a87bc900b32946cd88051a39234656784fb159909fe1f3850d0ac209fc71b852e84ff14ac1f3914d11762344392827e9c2b08e42e082329c273ac46ad4d659dda1a546ad8d649c2311e48948e0ba4be00ca270d12909c213941f88e9497070d9c46f8b8311c937f62b190e09ba74d4414f4dd18a5611126e0c5611e5a1a04268845496cf15842d582ed16cd36b6372860b0ef135ce05b8d728f4319e43d04d318dde34c2292c52517e5367634686b91ab647726ccc3791591365e3618c5e9b2b20e44884d9188e6141c8954d8f87ae02dc224465f86e614ac23c878d0cbe1e3a6c3ccf501e232923edc50d0fb52f1e44588930f8a2f1a3edc56107ce185c3ed85e894cf299c53749cf816e4fd44e74d859c1e236c6bcd14924e6431a533ca4d280a29da522ca61148a50145334d7384a234ba6b8c4551eda1ae2697cd2f016200aa6b7d14f144935961098238912b359444a8afd062a2b726b5c8dd1ac1359644a8af09ac70dfc444925511252e6e1908b9a9aab291c6fb48b59aaa289244ac8b51129358613983029ab7198432780329a5f34bc0154d5589fa28b2536c5350a6629b26a9cfed0869353e1e984469a9b1b8442a448f8d86123a6a4cc85046505ee09f8d2f02f534f6580830715dd34e67a98b2a9a6f094423d8f8727b134ce1f7872109cd34c61ea8b789a5f22bc0504d2788f21af2692c4791175197e32f86f69a432d1c27e8b2a9a331b143658b269a0f45ac3e04beb9daa2fc24e1c329264526b62b68bf091f73224596464d8f8205e42a1864d20be195c47d8788830f061c35448fb8ab6112c87282f48c03180435547e38c960612326cb2f02e205e42ad87c10a861f8c32689ad01ce323c68c868b1a0e115a326cb07144e1f040bc864d166a0dfc47d8abb269a20dc41c88db0fce43f4290909115a126664cc90fc8fc72c1c51387c102f2193459a837f11f6270c4d686670fc620dc46d879b0a421f0c55d49c3944e2c1c3e081790c9a23ec59a837f15764d3441b883911b61f9c87e91930a4242445f548fb8ab6150c42a866323061114051849f1162463c47d8b2106b214ec4e1492b9c8a4b1a326c55b0a8614bc1a985af22fa3b44803864d0d6e1a3435c8efd08fe1ce44958f6d00263c6a68fc3e9288534661f486910fbd)) (q (ReplayFast.packedGroup 6 0x2bfc3878b329f4350145674f4d9e9a48fa7c9cac10e062aea7c8cad70e062b427c7cb450e062cca74ec39503760c9c0c28e9c9cdb3e3c1868e6c9f1f2a6c1898adc8cab182c32a86ac9c731b2c87d47a786ce38e20c9c55d0732052c3d381930e521cbc33a86ad1c7e00ca761c39902961e9c0c987290e5e19d476186ac93730dbc0cb8273063e26e27c6c30d15f939069228fdb234938860cb8e411c42357c4d44f8b86fe48927c4d40b151d3e1641b87549f0318d49c94f7b8fca3f727b9d0471195280e1bd830704de280c32f4f6f81764bca479c8f316452476183826f12393dae58492e51ec700745964f5f8eb62cb27aec273057d3386189835528020e92344c7050d1125ee582811915bd221e5a3831915590c5e4bd888719c20c5c5864f5182da2a4a7a2c3050ee53d0e07f88ca9e8314f48fb4f378d8a0c541214f2f90b249b208dc12b02353cae5998f1396924ba457f49598c1600ca36bc5850dad1cd61b891b912b20c748be86310e5e08a404887350b82483236bc67b0dad20ce19082731e26079c109925d0daa12da383c7e50fde236c46c93cf218d130e1c1870709851c361c4841110661c2438688689e430854015485986422162615c0d50d0a4e348f593e6934f0e4c49746518c320c9c35586ad195619440c287710da20b746154981830a1dc215cc36f072e0c84139908d008e0ae492f925d054606144c047ff8ad6269c34180d50ffe0bdc7934f1383ce0c840cf920c909f0dbc8dc439d8d060e7479492668433213c12b8219138e3c9a788c36b033e3c2e18e8fce9e130dac0cf831d1edd3c1e1b4814712ca09cc18e921326e935ae06c81bb21e12e3670c87e72549067e0cb836f237208441cc827324be06840cf82290b1a47246b58f2692af255c8dc48698f6a21a24c0c9811fb11f561ef87128dc345ec370933c8f5f1ebc3ea47498e0610423a1c35b06fe153c5c687490a4e20e446d8e190e864baa781c53523ed35660c7863d1ab11966a1680a900050cee1c790ef0676196215ace47119a383c9d382b522913bfe26f84d30edd11762b280e707de11720cec19d04093bee1a392b49deb022c07e48ff86524c6a475c37f2699227e1ca8f028cb31a1447f86588c0319fc300465981b243320fac36d26360e3c107945311d6196477a889f03ea1ab277ac65923993bae1a490ee9dcb0c749b644438a1a110a76fc08503fd1fb63f690fc9a0f1b84900917b0656341c09386190e421dc23a2c6170e893ad645c87e49d3705042fe44438e4a0c942214e8999222d225b1c5e916c539ae56084fd1571394e05d812b26e12d9e1f38b669ca319548ee4e4d8c1e1ab2708c66722c536960b48a909ae701ec5624d55951e14045424d538bca48c2699c08501f924ee1c987311c3e24ec18e90050d1a48c2683c36d0dc245ec94a892f06560d2c99e4cef8fba025468e4c1f959a140456b4c1381a63a5a605cb1f09f62caa5c3c56d1ad92d9e2b0910294db0e2453e4a059f022c6c27e8b128a0b2b3c27e8ad6802f141400b41999dda0662158ca05216d0a8e15882a2910f0e8c4434947871a251a52bc0691a0d0a5620f8294948f107c6094a4580be307a51dc20f2055091e1ca8246843b0d8c10e49d986ce445240dc357103524c61b38b868b5f0d8c83f45478a8e16ba3bec0bb0ef92456a03889c900b02ec605478b82520dc440280910a561e2c32881270cf2482244ec8df0fe621e6863925b2291212e2df86ac900b0dc4048878c85b70e7c06b868105b624c23e4c37b11d11d8e1b7807a8eab0dec9a6473586e21bac3c5465f86ae233a314cac120762aca272ce491d2e19f422c41999e2e1b4a034cdb700d20dac2b68199242618a20ccc56d1b6e01a41b5838f076a197c107819909c9197e1b592cf0c5339340b9461182821cc43e44069a2b201a2270ca2d221e287a03dce19100901a60348db70a6e15b427087470c2222d403d8a310cbe18a443c93048c530e14314465f8a3e369a308cdb70ada0dac195932289c302540348d6f1a390aae28f8da480f736dc648807a84ff212c6c942419a6635920f2c1e51ab901ee03d84e11b6e090413f8755255a0e341b583b5255a0c7432f82aa84ff36dc270807b255a0e341b5827f08e60ed4155d2ad0ac21f347c982e909d509fe6db84e100f64ab41c6836b076a09046db84e100f64ab4034831d12290906270807b255a25046db407b84821d546db836b0ada01ec9914241a2b209fc03487351b6e0dac45a8a6d00f60ed41c98391071a505450d8a2b0ae222246bd88db0362424452b407b84fe1cd403d84e10c2215b428f842d03b23f9402f921080f736dc1d8856d04fe138439a86111e82147c2f4921100f609046ab84331fda1d8c155817280f717a47418a05066a0f440d0807a8c2301a445a8da684ff45ac8ac8db706d613843088093113a0ed41c8827e913b13843088db70126143473592ed242118466db856d0e6a0dac9e984e1113a4c8c28683e706d60cac1d886111aa6355a44ecdb70e6a0dac2b6932300d236dc9408da706561db46ab900d07862912402d06b13b11cd603484e1142d18a61c48a3a8c1b19ac890427fa5da09fa270c8051b6e0dac90984e1113a243430644e18ada36dc27080690e6a02546b7916b0c51245604a8d6f0c512016908860c8c531bd45168a471a59) (q (ReplayFast.packedGroup 6 0x387c29b837b102e121c2a688aa890f0d6429b837b18be23a47628487157247dc5924e1f86f6205c8ea89c10a9a2cca40bc39f0a8a205c60847c788be2c7232fc3050cbd1cc609c811c82830e7c8c48e1f0f8e1cc40a08d61063e23724cbc30b06e215244cb80d70ad20bd2802d00519fe359605a836f01ae15a422d84570bc6380c6b280b50cb61124728901189d203f241fc545107d40267398712a00b05fc67f424f8ad2035c1bd80eb02ae116c333824f018b14dc1bd82090eaa23a441b8839102a3fc43f38f1f258e025c01780c49fff2dbc55b417f81d60d6406b817f06f62dcc333824f875620dc46d89b7158905fe29b837b02ae08243aa88e9106e20e440a87e7258e00bc0528ff1018a199c5b940c58496093c0bf80c49fe304044154fe58e0644e27ccc0391e353dae28f8a051b4d3d7e10485ae8e331c649ed4f298dce4d524e0c53713813c562a4900e9e0b196c99a49cb816a196c4e589009d5b2be459e870f16590a0e1ae838705053546920902c8cf71c7c79487710cea19ec2cd46598d061aaa10fc53d17be30cc10f9426834b19646a885ed1fd206946bb4e9da0523fa40d28e799b5e449c6524e03918228446ad4ce1972a11fa66dc5451d5e3c54223499b84de06c48da813526ed0a1e1be8829106e20e4707815d0b62056a141c2090c7a0a1c141899b2035335e83588c089af237c46d84d6996b0f542224287a1720a1c9bd8224985725fca184993868e3e624bfc4090826105465a48f380de0512040c087010200aa3d7c0d72421031602a87af0189049e09387a5816a460a166c0b52301049e1669333024d009634280248047195c2a487890da212bc93c91e3088a0bb405980230d451e8e2a486570f121b4493d834524f204a40c8932d0065016632b812924f601641a2867b0f46176c35142858fe60a149f4478b9af643646dd46d7a21a0d1402d41af8ac24d442fb405ba4c6112402d87a4824f0b34a228abd15ce2c240ba8127059a2be42a48657035e2ce425788f30f1106be57c826f06f2195c1ae82d716461b5c59e940b0e0a380c41b899301aa0e6c0d7882a8daf04a48be8ed10bc20162093c2cd288a2c240938abc8ca3152432b927919ae1e22093c2cd0ca2049c0ba80d5231230aa093cae7024e0ce490f82cd154a195ca25878b0451194658482cd0ca225fc0938ad3167a0e245738aa5095e3384591465199b605d416691791679049e166865102ea1b5c0934e4d81ae3f2a66dc1750daf2b9c7b58b38824f0b340938b3c84533c74224412782521b5c0ba917d0e5208a40938e4c859b0b3459b4c2f97f230bc0d88ba28617152473c42cd859a05a41854b7b873603542b4918f19b6304240bc39f01ae3f2c756813d027217da370ce9d006519666c590291aa10b361668abc877f0cac1c682730dc10b36545830b102e0b341c790a106160b341c78fe51fe22be459c870506c64ba48cc905526be2cb447287e50ff24e9c096894d047e03ac8ac8b230a761962166c8171ebe3f949f78af9167a2b4c2a48363059a403c59c42cd8cd608242ab90ab1cea0efc47182cd20ad205e7f2830b1ebe205c59e838f06da2b9c57c835d1e0a2ce4a0c831b16460254552902f16f5205e7f28ff1102e2b9a7f2c30b0e8e3f92370c36d06361b827f8cf5f16793f96111830a9ebf2a2c7f2830b1fe23b5457c8b230a92403c3af8f5f16713fc67f2874706170c2c5844fe5844605d2185cb3706162af273cce791fbb035c2b48fdc9fc3035c2b4844b1fbb116c0cc84569f0b1bb49b34f638a921e824e4c0d71aa51bc606a91890ad2463c22d813d0272115c2fb8ebb22ba111c1e986f0927f0e5c06b85691f96116c09e813908ae17dc0cc844a8f430f5c223430b927e152418587a1151603541cd89c90aca3dfc66dc52f09b2115a4e4c0d513920e6c2a48c118ad23f724e4d189167a2cb41bf85690aa64d3466d845a8f430c2c49f83590f422b4c59e8af913923e123d0c35907462cf43d08a8b0aa63d8a185c9bb127e30445698a8b06f64d3441c830b0fce2b9c9e28b230c22380a608cc11127e1d4c5454fdd81ae3f2c2978c531c6d1d4e1b8875298230d6449f854915a62b9c545837b18222be418383a510721f9c14493c501463ab45914c1195a60dec5738b2d0a924b0c6088b39074a3f6c41c8b230512028c756c8f5088d1e2e18980a30f15398e9a885611fce115c0cc83f10f510a263f3828902991f8e2a4844b1eda1f8a3d0cad302922cf209bc113026d0c2e2b185491aa64d4406985f708963db4325830b0f41380e57c8ad314062b9a6a9c5630a92116c22b935107e217dc7b686b908f2380a500d0b11e3d26ee2b388cf81b24e52438ca0108891f3e325865d04511ea62fb844a8b0708243aa91430b051e2e14093c08d93063c5c246c78f9e1e2a16ad03710e226ea109c213250508361068e63206d083608c820c85370e6475690051aa61ea2149c315119d0836363829a83670d9c13781110d820a4c364881d05aa08340d947f18fe246d21e5c37d1e810c2e34383cb0d7219e418542118422427a7edc46f09e630fa0c1c181030620aa536c38b14d93f5636283610ee93f4e3878afc9f2319ac7c8448f88de123a7e7c6670b513f363828af69f7b19ac2d4464986e219225adc09316b53ee6447845a9f672b243878ad09f5f) (ReplayFast.packedGroup 6 0x14dc3e0877d260a09c4884866b14e11df63e084f50efa490c5b78a2e8efb11945a0870b96de2c620edd15903b61c2c389cb4308ca28c2385c54900d214dc1c4870b0e264c143358abe8e27403c735470b8712153c29b87490a921c2c80788b483b701a40ed8ac503b62d245a191ab1461076e034854f03b61c4c3be8b8312422afa3becbc308ca28e2389c3890a9e14dc3898749a2124c143358a2a8e270e242a7870b250222ec104854f250229ac908866b0ef91c2e1c4854f08ca442c75a8b8683b728bc037c4651681005e00b890c804f4ccc29b804900de009c3e081db0a9a2d241b3870b2316222c3f38e1922e61e0c05186351d5e2c4459583910f3a24bc5a346419a1246dc22d8455111e1a9a0edc3890d2e14dc3e0864106ce1c2c8c59305082225dc445866d0cde1c240ed470b8ada13bc27a870b0e2625d421d8c888e27196c2b4870d9a12363c463470b9ffe2ae2320c7c1071215a429b856d0c824c1420886fd0e061c3c333845b08aa038c3858b450d9e3f8a385cbb917ae2ecc1958e3b1fb1190627b8b0f168a10ee1c8892e804f4ccc3e0854d004e2d2421d864108e313bc595443b86c614dc2a2824f2316222c3f38e19285a257c3c1424f89ea2dbc58f4027a6661f041048389004e084c138824f191109c61c4820906c614dc8c59305082225dc444888b112619b4387863f10561f9c6c4870d02020542127c21b0ada13b44ba84ef049e0cac5128617179a1de2109c7c10a9a47541094027871215a499987c10a9a08241b185371a12116c22a80e304e2009c45e918b221210444bb88890dfa1c0c38786351056296c52991b704da0e4418e90cb1fb1009e2b48d0908b6038c22a93330f8215341b185370d9e1b9c21d84ed004e462a21dc56910fa15f2138c7c104e210ec27b8b448877153429b910908221c0c53942718d9e28bc5d48f5e80df0124034933322b201bc39f82711cd62b1429b854f0822443c37e843b06ce1e745d78e9b176910ee5dc8e9b176509c6024806f22b24ccc1388b4914624ee4595427184120d8c39f84b10a6e153c1c480c5260a10448878571221219b437f8889111620ac3f3815302a202947f887b504e210ec73b84710f3a28ba037c06f168e1f6c5188461163d19068848a3080df4564034838900de2b042a780c5221228b2062c54f116a281475a910a80df01a49998b9b0fb645640378ac315660d9c1c4854f0d2e14dc0629305082215c44bb866d0cde1c2c44581db9c3236243c085ad0c8103169008b9b00d213b4a1e928107220da4195929b1b5a024c954943505da3f9c0d887ad192a36048f881da80df1f6c8ac8b9b0712153c0349333041201bc062824f2212287a127c3630a6e13b4a1e928107220da419587ed246e4a6c6d6826d0d7e481a062c5690a9e1f6c8ac820906c60e2429b80c5260a10442b886671112116c40a882b01764d1a062cb9b287a0e441b4832b25364aa4062406f973601bc1c8836906564a6c954824f14aa1184611424f818a084e8848a2e818b024c900806909da50d49408dad03621eb405382ed1fce47c466e406f94ba50f4884404980922b1c02480c519fe093c10985490ad60e7c06b8457102e3934608852f00de04e423f85f70b124044223424f818a33fc4e4824e8def13dc3a44631a2fa15243d18c7d00b2195c35886f713e61ab2127c0c5009233fc109c0d719b2084c40b824f15ca2b8c2a689311051093e1bd8c0f23aa15344e04213a4222ba422f8ae0818b012467f80c506f6035c2b4845b0cce084c5778537260a2b8c2778ae4842715a406b845708b6178c1ac8e03049d03162b28359009233fc075815701ae115c908845b07de199c8ac80c5156202d40bd8fdd1e2e11242e580fc82f702d432d929f1201012667f8049042605ea185c4f715a1084e109856b073e0c2c40b8630861720cc109c21306162b6c29b874315b1084e56d85370a9e0dfc3a18ad90cae4e9456784fd138105ee0248cff042605ec40b856b073e18c606b84571c9a0f7c0958d65159e2b4438981859ce6462a0bdc18515ae2fb46b2817b072e035c2b48fdd08ae24fc726845b0bc649a409c93590d2a17dc3188449213e0f4c2c6417b81ae15a422d866717c214dc0bd4bed8dce151429b80d70ad23f7422b8a111fc224fc22d8bed0bc61cf40518be10a5e509c2498f44830b061456b4b7395b22b445b784f51599061606b856916e606143338d091c3d061606b8b730cee24b42b48457072e09cc1908e4d219604e409e86170bee1dc40c592330309387e29b8be102f6359656784ef15a1342633e8a1105da04841ea8bec8427012467f883304260e8c2b6801c8427159406b845b2422199c5f0853722b223440bdd30515b5012667f804902f61cfc2b68213106745f42b5839f01ae115c72692111d991af639f84f71d823224243cb6f166505fe1bd89c082f735940bf404999fe40143a984870ada01240bd8213902e2fc20bdd17d1da2178405a81410e4e22646ad928707460cdc57e921915510126684853510660dec0bd86450dd21afc31a80b50ad60e7c06b8e4d04223044109845708b63fec024852b24d23aec1e88f0f0d72064435e417b873e14d41bd86450dd21afc31a80b501ae01240bd4d099c3e22ae05a92011b3a3422243d179090e2d1429a837b167e47dc5604487a8be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b3e66c86810ace3cb48b880d308aa1c54367878a8f470d9c5bf44d18c16480c2688dac8f1704843514735869a0d1482e8a568def2a1427d8a868cab14cc30645fd94f638d454843bd8c7a0d947de40bf8a6e0e1c2a88c8b220a15c402980bf111638641de45f987960a1a1dece35077915ee2b085491aa6398a286c56121a5141642c8262896b241c987443b80a63d0c0a8430b8aa2383c8c88e0102ba509c88f812d096904de1b1942d014a0544017813682632b1c0628131004e10ec53e8c9115b6141456892e9061514166488adb06560da46838ad9125e0d2c832889c88773c5456c853515aa29f44d38adb14da0d9c38392df087614145b98d648a0b043c44e8f291c3227b4567443b9e2a2b6429a8adb0aa215c421d91391f66222c1b48858896b00bc00144a7810203f2098c02715ae29f40988adb14da14dc45d8ad1096a10ee253925b22090c2e3a38ac882632b5c0988c1f0a0a0c2c5b78f8515b104c629b802714fa154456b80c506d215c44458131159209cc18e906515b245ac7418ed51d723c1c21d41318a6e009c53e85510ae2222c70c87e71112383c48d8383236a322c8828ad1025a04c42b181251ee62b6225acc1f21fe141221dc7cf0bf90b9e1949318818b009c7e140498a8a0f3c9b391070db6048422240278092009c06281691595031601380c5143608662328ad4818b45e410c81690189086601380c5158e511456c856d288a0b9c3e9854d087614d456b8adb0616086432d918b221e222c564831d27d50b9ea22843b15b22b5c56d83670a9e45643ce8ace84770d9445342199436442455740c5804e01245654027818a05a4013804915bd03160138a1d004e01240628adf192208ea062c027009208640628a5705ce293429b86f714910b9e52b82e715de0e24232850d18310b9e52b84b505cd143629b88ba818b009c1728219004e012406284b5a88a2b7a062ca1d0ada2bbc55882e70a9e0e243e9910922b20312250c53511750b9e5758aef15da13dc3818c028433009c10c82e5943a08ee2328ae8847337746fa8d690bf2379a10cc049004e2b7c10c836b07220ed44898069108a196c2b492c50c8219544e786ad1c520bb41ee87690472309422288af24d20b9210cc049004e2b7ca228049004e2b7c10c832f153208ec74e81d9263e185c0494219804e15a410c86190d5a1aac31a86530cce342437c84ed0a6e44845338bad22da306a13ac1fd193606b210cc0270476086454c423b8ad21f344c68454843308647f480930c2e162a10cc7ad205235da0f3c50d0969047e44583f8804f009c024811f02d214dc0f38b0d10662c1ca1f888910e60e7c726812b01ae15ac0d084570faa2c120f3c1690ad60e7c06b8e4d0256079c4558b070342115c58283df20120fe20f3c16922f22c2c06b8ab50ea62c3c61e81a111ae2c1441a83f908be2c1c9088b028343456440b411f8432009c6db811f03421cd47888f091abe28ba0d0c53714ae153403483690ad615b444c8a1f03423eb4516857111161f9c70c81e7145e15ec28c89c31b0606c450b41e78ad6411c8b99147144a028c31a8ea511ea49ba0d0c56b073e0cac4ef8dbd0f72285c0ca81a10b15047e10c8a571b6e01a40138369073e08ec39a92c304e60c740f38f111e12043c35f8275023e12848ed892484eb153464485370ae2222c4369065168a38f4594423b913208ec8bc856b024a01ba11dd17904ea14d452b856b04763a9447a84650f162cfa11dd1790ada09d43bd853514ae15340348519191215c444587e71c3245cc96f8e27228e1ebc051810f0d7e18d411d87a3036235d213ac56b073e0cac76489df1b7a0b9c38d87b9133e356c92e924d23ea09d447a8f008f1750fc44587e71c321a1e8b991470146282210cc0271b6e45e44af83690ad63b448be86870dfa28e4182831d065208648ac8125138222d43c58a2d1cba28ba3c5ca3514a206c43c54a39804e36dc1b4839f0769270603789c113e61b0c91b8465157d27ce55c91ab1649270659f8997a3562b024afc369073e424a49fc4ed26ca27f2498c56d1ed508662f0839f043124368848abe8b272c3c5828ab50b262c32463c4f7161922ee27b8fe4914f153c3ce487d9a1211523d7cafd208e2bd23d1ce6f15511b3655c90491581009e01389970d991d2681f8af08d9b009c29b80490efa0e243d18169161e1d2429b854f286e199c3cd88df1c3215a406b84570bc62c2c71a8ab51c061b323d1c77d0712153c29b8169161a2c3ca1b83670cce1e6c46f8e190f06411c31a8b051182084c55a8c3d16151df60b48b108e93084c2b694370cce4c144ba87db28791b362b694370cce4c144ba87af2879084e2b48d09286d076e2a785370ae2222c70c930506ce25dc3c08d89114d009e024802703b6084c38945af841218d42d7466f88ca2d0a109c5370712084c33786cd0a9221f498284110cd61d243818abf1a9a2cfa3a4ca5717911b361c4854f0a6e1f043f69305082215c433587030e1e222c585836916822cfc42c8afa8cdf084c76a84810712153c29b87c10efa4c1420885710cda19bc33587030e121c3c4458e190e920d9c4bb87811b121b323a4cbd518e630c437382b884270e242a785370f46084c2a4874910fb403c64442138f82084c13887ed89de28943dac46516491e8e76a83890a9e) (ReplayFast.packedGroup 6 0x1ec06a80eb0736055c11f85651efe462409f813b0bee4dfc4528853025e34cc19b845709be225c04b8a05182e0fb41e980811aee3efc224409799ee339c6fc8d831eea025c02a85d5018606e2429c28100f617dc429937f0ada134c699887290a7083c1b7885290e717dc4398ea70a3d21ce1e9808108924d8c219483185023a1403d456f850201ec6db85058a920efe3788b7a874300fc223412f88e63a1a03dc0c506d201ec2a6802707420cac4d3812f1e2a1d1c497853706960efc1fc857110e613b427a86e70ef2185c4488a84877f222c25090651e25053e2c485850e7904be013813100f603141d089a7065615347dd80eb077e15bc1c682730a6e20c424089e910ee043c1c3812f0ae213d40a7854d0ae20da4282824e829f14dc5a48b1d04c63b3c3f3814e906314dc1b484b11062229c4558505168522ae1b4850512ce11c405f48a796822d248ea860c906315345468a9115262a1c5c192b88adf14dc41888771e2615bc27a8b6f11232c7c9748af290ef2a34548845f16de2a121dfd4190a6e20c44a083be906321cc1fc84ef111215bc46d8a8d25722a4a097c8891116383c81687e702b646fc4b38b49026604bc46548178a6e20c23d7c4f7017d130e2cb8732874303143a383a08943419454843a180f604c401384c310ee12841c38f130a6a1ebc240881725d204d41d08b4689432a3c5408a9115260e042504877896215b45f548738fa62a1a419cafd25d22d1a2b7c3870a9a15c46458889026a236c57d92b91601148e7e384651f59130e062841900f604c40138833070e1ebc2408817236a04d470788891062148c29a856f09862d1240bc92915fa2bfc27b85350f151ebe2588c89102e14dc645888b026a38643d78afe906715345478537152250fc1b3888b0f3a1f9c70c8877150d20c62a684b1287e15c445e8b44902f0fe42a684b1191215c429a8b288f43151406980cf0bee1e8401548158ace14ba402c08b0c3a08123fdca83236a2bc23eacb29164a3c0c55c47d395ea4ba45954125816a240a03dc131004e0314092807b15120e1c2a894450a6e0da464887d306564f4c497834b1666419446f87f31116056c2b88b3523323eac6c947d38aa214dc24385711112222c3f38e1916661f4c8b991471c4e028c31a893324c636123e9c487118a3b8203dc131004e031409287d3165e1f5452b8a890aa20da405a85370ff620141958815166a248446f845f00f6312c76791d4902b15c4306888b00f631a2402c537090e183459a47fb8a6e295c1c3856d0726269c243910501761fec18e832925b224642b3868d1c062fc23fdc5510a6e15c4445836900f62cca3eac7a514ad1f4e0138131018a049454487d315760da43ea848706562cbc29b8b3306c608241c38e35119a235446b882b10260ebc136895b25de05423eac7d5165d121e2b688fb090e27f23eac5370aa215c44458e19187a2cca3e9c5371e2a15243e98bc9170218341db8bca8fa72cbc78a85490a6e15b41db8b351242183446f88fb13fa1cd63f387fb28591c0621d815a8aff480437f82ed09a3182c0edc6530d5904960ed8735018a049409883870afe456426884ed0d9a0cac9008dad0b570bb437f44d1a88a14dc2b08551220a15c405d88891116361470c84d116922cac8238b4689a30cac268457f84d2158c75e85ab0ca627e47538930824b04c42a8812522b215fc38087d3170e302c864845f17062c4a3e9c387024a1b34195855106d248442f480bb0cce05743f987f70ff220644728f1f111a35ca380c57f0a6a0494075897301763f9c33391211686259c05f457f824a45641c385510afe1b3478a8b2916822d2427d90c9163a239440292108d9b15446908701140915fe4b980bb0af63f9c29b866722422d22092c3870aa209a48ac81250afe13b450292110bd202ec333815d0fee206478f8e6b016a36743938d248aff15848ac853704d215442b691050ae2322c05d888b02563f9c9088e190a3e1f541b386cd187a2c948238b3e824b45642b0812504d20e1c2a887d3140a484405d815d1c1e22242bf8b288fa715840928537070e441405d92110fa51f5605a8f951b391f4e3e38b408ebf1c1c0a84735804e3eea1f7c56107dd134690085611fce115c26882ec87df11548b283ef0242112a380c831242115fe5f98b4483cf18cc01941db818a04c401381db0afe09a41958369125e0d2c39a81e715261c0427686f71b5a1b9c90386190ef11c0690086ff0cce14dc89046ff8d521aac2fec5ff024115fe1348f1515220cac5498a8d1242237c70c8c3d06d201ec53d41db818a04c401381da859b13b468280491aa9076e54782cd192217f48ac8a931a0a0e242a785370d2e1044890910f0ae21c0437f866d11161f9c70c81db06ca50bc3ce86bf0afe2d722fed445152108ee53d8a91150e08ec54942e786d20b9a166cfbb151a17f41668537151e29ec54880b50ebe456453c8d05150e183436190471526234c49d87bf289a2a023afc3291c4117f61668a8d043617f4466881508be2a1490885e90176199c12b8f1f128e0e0454042cd8a921f4c3af82cd16a11d7e3e985490ebe15842bd935101a6033c2fb802b08963d8c3318d0516a614dc30647d38a921d7c54682090af602ec549854f18d91eb6104889118791e2e1b38551220a322c2b88e710875)) (q (ReplayFast.packedGroup 6 0x8ec5b5857104ca222c1c58e19260a44e42e78f8f1f260d944bb87811b1218e42d68670826f025c140807b13b612c410a8537000a0a0403d823b0aa215c44458e1904ca09dc2c985370aa215c44448e0f274e4524029838b11161f9c1ac89051ac60c149ea813684ef0854002823b0aa2099429b823884cb2d1c5a48ac513ae2caa11cc281047201ea11dc23b151d08e62a885711112236c707838f0d6a253c12a82531fcd04de57a8929026e2aca10ac097288a04ba0f6c38b0d9907962e78e191c4e1abc70c8367228e389c6c4882b0b5a18ac43441bf83522c7204bc0050ada05d4140807b1722025a0d1c53506ce1d7a097c0051f8504761be838315e103361b192e32859025e002828100f615b4066854502ea0fb404b8627023a13b44fe9015025e11cc07480871ff2076208ec56d012e047428e8da6823b45640664097827e0334002828100f615b40ba8ee5071e0da41da81a3028e047476a8ecf0bee03dc1e7854507d6025a066c9ad12620a0403d81a9027d02be29b874a8143085406680af014106f631e916e8353036490841a3a6ce0abc9c3419d998212f46684163a42215846e9413f8ada00140b9402d8a8a2de4222847502410016140807b000a139c016413ba6d2222a083c1ed01f900160028107065636da083c28100f615b42ea402d850201ec935802c8187100c6f240858a56112a016c28100f63a14140807b0ada0e6c002802d010a035413983210f6e2e6c8c7856908ae04e486585f726fe129a042c3210c0102063b382bc807b37ec6f584bd1a8500b60428005005a030c140807b0ada0cac0bc81b901aa0cb478a839b007a02048c79389020e274c7698e8c81030e6c14e82a51fd616ec8f98f4b02c500f606a813a805b030c140807b0ada0014042832b02f206e4196802d0ede00f40a780812512463c9c48277069214a2040c0d50fd609941a783491e9e003c1e381a8807b1dbc06a832d0e7e0e6c14092011efe067477f872126ae3a641a78349134200f40d183d9010239e4a1d8238805b030c140807b0ada0014042832b02f20354196813f0a2e00b444b8ec682c7199422440879b5e0794652402d837203541cd8261069e0d2401680fb2072021c0b1402d81aa0e6c1308349069e06e407e80b3005a058e9d682be805b39e47f58daf19ea32940168d9a827f0a0403d80d5000a0cb409dc39b1efe04fc09d819d26ae17dc1a7834901fa00f601e8d4a81870a0403d856d000a021419587d902f10216140807b0ada13541f68085037205e2042c28100f613541f680050ada05e4042861d0c0e030c28b81bd0ee61cf40b181bf03de4eb415e41bf84ee03541cd82610692463c76982ba82c70a0403d80d502c506f6002861305021d2403d4163816634ca061c0050c260a0403d92010dd5021626a828100f615b41f6817901aa001429b839b010a067406187790ee213b428b86fd01163bd428f8203014602bc39e81bd00561adc0b181671fae152c087874a82c713b409581631eb210cc1ef81bf0a9a12fc26241bf960e43a459a40c3810a3c5437286d501861b640df89a10e7a1ddc28b808b037a3bd410280af0566345a36cc20303fa03ec045929e833b03541cd8f7f027e04ec45285f726fd0216042819c8c13099413085d913411356140807b0ada13540dc85d5a6da05e226ac005050201ec3048809231e13542ea89d31da61b622eac0d5073604fc09d85f726fe22948e9834f0692011a26ac7790ee213540a789d30ba92026140807b0c1200143ecc6e50e931b54375c3e3286d1b667fb82bc8c130a0403d839b0ada180664981788bab3b4c9d9456f81f60e84845452993a63b4c0d4c1a9057d0e8605983a089bf2acc81f8ac4886b1d2458842e989de13d4589408187363dfc09f813b09be02041e9843484cf3c347e98b46830f180409089f9030d020679091d2800b0014140926b00f500ee1b1853702a1001601d828100f600142b683ed09ce05e202ac6090c2a00ca002c529050201ec2b6894b050201ec002918e8077020425889ac800b0154002828100f60e6c0dc82e906920984133806d0bca474c80981390bee4dfc07e858d273e40e401d80c305790ba602a80050a520204258828100f60ba4273c545077d0ba60dc839b09ce09cc09e8139113e17dc10a80fd0b1a4e7c81c803b01860afa02ac5291b6d0016294808109620a0403d839b02ae08fc2b683711daa1464644817919ee03ac8c780050fb2202402a81071c62139a02ad18f19ee0dc41cd823f058609cc09e889f02721ecc7a58215005625847b082e91bf2360c02a92bc89cf0cdc2734529850201ec073828100f63a14140807b07360da41da8529041e473433091e724c114a6140807b02d21d1c040918f0a9a12c496b89c713a602e49498fad0a6e15c444488db146240fc50f451f837e182410144e793a64dd4083c34f020d0206140807b24d602040b4808106d20a0403d84e70f8215243c686eb0db2039c2b4888489cf0a0403d80e722b24624140807b01020fb474285370ada139c908851f0126189c67b8cc71bea03c452744e7a4222812271c4e709c50fb61b488fe81030a0403d926b1b6e15bc41880810a6e2c1c5988b330e862cd20dcc0d50736083c1b7859d016a479c4b640c380f24e0a04bc4570a52111c07d8079086616d433240818502) (q (ReplayFast.packedGroup 6 0x292092c6cf09620dfc9728b450c56205c28c410781aa0e6c2ce820f016a24042c98a3b0cfe041c13040a5814a0494268823c824b0294295835f096219e433d852b0a6e173c25083f9102e2c9a052c46b000a049425780a5161e0f641098b04814b00142358125095e153411c80a516920f640bf824f165502961bd83550d2e1534075866d0eaa05fc41b8839051213d446d80a48cdb2b0c1ec8213157112be258856d0cae15242578687012a1e2435693350a2e0ba481487691a52519c6e44239804608e456c83f902462b3c5b78acc824b001425889cb22d6186429b8fe30cce19b45658b1107124c1427a91df024a2c0a336c5370a9a12cc1bd866d16920f643158b2b049e15c2336c53709624c1427a89d123aa049458e44b395b6274456c446b8a9a12c4338841102fe084c6444411961a2c4446387030a6e1042052c46b25d61e6c0528863096619b4416911c8d0f195c76545818d0e2ad228cc2810ada1bd464485191a3237da256c40f167d04ce099858109591b3e5a4840f168d1b36277860c8d7b2ba41648aec869f03a49ea8305069d1ad61ec8b248d5f2b5c0a48b3e890f0014098848715611a969618afa8d0f2aec56292e5158119ee587840f161919e65688ad9081e2b5a2e7c88b0fce4f1444987c506f6348c2e783a90c564f2c1828b2915562bfc5a286190cf508e644987c511160d7c5658adb04722b62338cad115962b6c9728ad68cb30f64582463f8666225413393aa8c7301ec0138a7e85df0e2c70788db05de057486388c91edd0fb679183ed256118c62b381370f42116c3468e028a3f47f428f40c191be1fcc44580c1231518ae1af888b1082224a250c37b094118761af85370941181e2e489ca8c034f2c71690d68bab196c460817a8b9f0d5484c45ad9db230922c9c65b120214a405a8ffc8b0f15143d4457d86be161a247c539091d158e2b4857c8a97194c4fc452ba66618c2294c9cb10490a4e1aa829288bb1a4422e4527a1da22da286ca05273904de2a281368423034c286407b850201ea056c0ad042114962a489868a3f0d6c29344e78ace35c226ac5391b2d13167ea82b4897f1f9c70c84be856b413c15a44bf8d0e1e9a25ccc3d097203fa08bcf1d216a3c949d041138aa22e0c3d183670a66068c848870722924e9c0898117000645ca25dc35f0a66046409d44b981d2233209dc551027615c2256c38b220a12e482a44a7a7aa23321a7c54f069d12862a684f71379121e1ab87551e460fb6074883687b3437c1fc43c7a17e3cb21a7c37f12090d0e32b86a8864343b4367430b8d064584168c7150dfd0b3646f87f3111603042b8400d86fa15441ac85371e4623a41d5800d022a044441b88391c1e060c3f38e0102ba000c963421f86f2087a159c26f068646d2157c4f500a503fe2a885370ae2183401d40a98196066471b403b9112383c9d3888b0fce14dc1b1803b285a02a407f80af9c1e0e2c0c180ae854b284435c83d50cba439a13bc0a32856237a132c83901460a22074ce0f11b6030667293a6801b03a41ac853706fa15443aa8f8b106e23a40a98e0f11b6060c08a8111014a38040ae8799097203040068f5a81d324741ac8d2301d220da10fc35904de087a11dc0a30c8508e65fa88f0843f0c1c10f4215a78a1f9c44584fd0a4a30fa0f6d03f1c0e348a0c3c8c3285d06063618774826f11dc40a405392ee18fc029412f817a4bda096c8cd11ae383c1d7815b1c1e05740c1843a81df09cc78c40e98a6e03bc1be830b03020b42057d3a70006452204cc49322b501265988fcd166900160978049050201ec002856d06de083c1c7936d02e602d46a44097951213d45424049809215b4002828100f62e440ba40538ae22224707888b07164c1489c9149274e362431585cf0e1212ec42f8e77013220ba024c053025a3b5402489fd0d7a2dbc5a24049825a014c2768097050201ec23980491a6202bc9a486830ac63acc393872d0cf2268494640af812e014c276812d00923b54057853701d214045818743163902be0968053012e0a0403d80af0d0637f475e89fd0a5a061c36d893e815f04b476a805309da00140578a8f168a2b045a3853506ca03a44fe8b3114264ba470c826315f903a676a8b450a6a0014547854508e61e9c44e40af825a3b5402984f7090e001404b805309ee04dc280828100f60e3c1b4812d1daa1514276847300924d2458e80af15e609cc1dc826301d22e32057c535126a120414080af00f504de1668a88825b025c140807b13b6014c0028d05191207b469040af86ce1c149af8f3120aa1f9421d40538ada00140ba8097050201ec0298683042a154409b854506d237f41738ebd1b9a4c6411d852d22c2194c32c85db1c523b3c79a83cf014612b408780ae80a715b40028175042a04dc76a8481050209940968f2b0a6a014c4198b30825b3b540968b45168e14d411c42658a6e0c74139828100f60da42a885711112222c9ea9065169104b629b8ed509020a04029c5510ae2222c3f390c3191644140298265221e04b45a4896711950996494878b15fd085604b81371daa0014140807b151e08544ed8a9284771a0c1b48dfd05ce373498c91610d4a46dc8f08e28842b001454885350a9e443c097857115020da44458273063a128209bc0970d2e0014140807b047e085409b89db0a6e) (ReplayFast.packedGroup 6 0xc2e1ec840f061510461c0807b05660dac6488ae9280a2c9428c8b3f04d24b049e98b2f08222bea28cc40f22b22cba1c0c07b05660dac6488b4115b22a445768465145e0e0413492c127a618c4599827715fd0e0605a851d1d9e1f1a159c2b319220e0428c8ad5155e46ac0b48a1a8a330acc0b482b3004e0e0428c852b08ca2862295c2b3004e0e0428c83670c7a30f410488cd22da15aca028e59144a3a9c50f87c1258619c228cc36719222afc28c8169145514661048c91246e442c36287e5167e39643524381856632445a0846502d228ba159c5190ace277c37e8dcf216e09a464883810cce001429b82b315622bb453f892315d22b941b3852b0aa20e1c05f8c3d09de04b21c0cad514fa2b645648ad1155e1fc461e42b385662a4453d836715022a34104826f07023b8c61e42b38cf60acc55d8ab3236a4d2c95d42b38cf60d9c1c38209056630f43d688cd11ae028c72c83af19b64f1457a42b3965e0acc57d467b870e2b0c5998aff04120d741594519a16e324400285371f7603ac28c813115622bb45758a7f12462ba41c380bf1c6a0d8c27e8551025914667dd85370a32456428e83611a321e0446688d71c1e20d433a815d1f4119d65478215150d05762a883870ae205740ad84ed1ca6281228ecb45042a2ca228cc5670ada19d428c813719b617dc3d0845707d614744fe8da68ceb14dc5998b45042a50fc594888b19b61f9c11d4671945e103c51642d18d020b44796413f827e2872336c3271301196619293d31df605ca328c6171f3518fe2b6861da4d605ca303d0f305e9181600c8ff28b9f43f49e28bc48b271f9c321458184123962184c6050eed093637e828115aa2a9c57d81ab83620c24413881f1032081c12680bb035514ae8af80bd070e2802184c30911f1076e30781da8a2738bc35485b50d5514163f28e0f02ba02ec2bd41af8a92478c10881ae89a3036448544b584de0c2463844a5877e05d2250cb3f1fb62c92157c131070201ec31c8ae3026a13bc25a427784ee0aba208caa704ee2a321a7c347285109de18482768687181c2ea42af934a2a82142c38702b60a14a27420b8242082a13bc387133509c60078e9684171aa4356867512b10096342802501b24f9a0f2c18d201a4f3411241b382421aa20c2c46f1c7105fe36b8c7c824b2b2c56f8e171569040638d932c815b02b40028125015a009c002810115da014c57489bb05922bba092c16915bd04060568505004d02b60568123020205a40d08658815b048c4dd8123073e15ac08083610ef6014c25880d7286e06847e584570d1a04ac9ac83d9159e0dec41487d507b623a43228837107202d40568635022a0a34411882b0892082c1e981b30b1a2bd2091c1010ef6014c0b480d70ad250dc22b85e307b2048c5858b051c062ad466d863d080d048e08083d9286e15a406b84570bc6199c2588123231e4d644e88b6f1655048e1ec877b0a9a12cc1bd89d10c562cac12789ea820304042a684b1024626ec0b481a115b22c3c8ea817e82470d4c258812303423222091c549073e15ac2a680d7102a3f2c22b846d02560f7c0c284c0820f02d433183731c9504060b480530a9a12c40838101161e2d045a4853706be0dfc0f6814915fe2b64a1b86f10cce15148ea930482030a042a481231622049427684f508e2040458f41258a9215340bf83bf15b5048e2a482810962048c27684f5024a477c58181018dbe0402092c54900a615341bf9437077e3f74333844b0f3614dc13b41238a92014c0918b0b0a6e18341df8aca82470dfca1b86670f29041e091810716222d1c27b831520c6462a083c4b100a645ac2c0835d0a920a0431f854d020e231c27b86f10d5d048e0928b0e820f12c42a48107077e19c2083c54d02fe1042080cecf079e144c0599023094903063b686ac814b51142958fc280a7001405280c100a632445774053814a511429b80c1000a2bb41b381070a9a04044408169156229fc157805315c213bc5b78ae2820f00142a681e515d504060528005288a030457683670a6e153431c813107164ba445d8add15d60e344a0832527a62ac41a38271055e40b427781068183029464880c102020f640529445081e0c2c19d80a482030294060944516920cec05294450a6e2d1445d838b1b49030608083d902460304595824f11da462a060c005014a51141ec840f061612bc1b085370182014c07487e5119a1e0c4c88635266a14a46ae40c1957223140604123800a0294a22810107b2103c18584af024615342588a9314fa2a1c53d8a6d09ae1e6c33388c523d6222c04b918a86172c9c4768816824705a40524101814a511429b800516922b641af838911762d142578ac3041205a45488f13071a0c946a887e511124f143218123165203160518ecf16390296052800502022bbc56f854d0a6e0d64062868306160d0c5758aed03cb1e74a1f88ed15c5041e57088cd14262b8a080c005014a2b7c1bf853706b213440808a7f25d22b74250834f17be2ac2080c0a5000a2b7c1bf853711762bac268865115da0d642a6810715622f7c46d909b0f3640fc33387eb040e20ac95888e90202079441c44d1814a0312257c65b266a272a250cc610b25014e29a854d00a511ae5b78096847308e41ec840f164e2a3c5e3881684732d14548837d0c3902962b6817524d6)))) (q (q (ReplayFast.packedGroup 6 0x2fe11b800d9f76003405f8133018a14d4075915902622b4456a84b905662abc70c8cd68263014c568813122b2227486e8ace826702fc0068fbb15b2031429b813101d61e948ac8aaf15a2014c1598ad50fce03fc32184f501463b3c56640c582622b3c20784bb278a2b444688b670fc902fe052800d9f76003405f83670a6a01ec06291590266014c462894515ca237c3f982b5218e45246bc8b310cce02ec22c8265251e2462099c48106ce14d41c3817b056604cc70c8d890f16284c27a8ae082f72cbc22f886a82670d9c29a877b01d604cc97482b30342093457d8e1916160e341928a13036a13d458c40c58aa201ec062805302f62b8c5728b830f4621e20bdc053070e5014590893d113a158415a8d85164e4f943ed93e902f62ae2062c07b01d603145748ae31246044a062c53500d250140628b25164224f415a866b0c1a0ef41648b271cea117c2768ab9160a04ac14380b506d60902132d1b723d618d47e740c581d604cc35a40bf801a3eec03d80bf00a601a45778b35280a456459540bf801a3eec03d80eb00d22bbc5a18967280a02fc595824f0047456459a400d9f7601ec13280c50046014c00682efa2b22cca006c05301d651143d281af15762b940068b0680473eec13280c500f6014c1ed81af00462c8457282151661031618480c505de2ccc5a090ff0f8d0bbe29b91590f4a2cbc55d892108be237c39a8b14818b14dc03d82b30fce0bbc5a08aed08be031432142ef870e14dc45d807b0f4a0bbc2438aeb28322b7a177c53705661f9c258855106be190c0518ecf05de13d44fe8b192832052458142ef870e14dc45d92e9096215448c5860d1e46222457d8b3f16160c94177430980f60c241ec83db96662ca448a8aec87b3152403d856d07b208442b0857b26a202ec06785f7005625cc8a484470ff20f4c47290c91ad90f665978b2115ca248492c93c4861314dc1ed83d9081e0c2459443d995d21b3457143098a6e0acc3f38387117601a42078643164a1f4c59380a30c1a1f8c192801509da0c2417442659f7601a41328b491f76014c0d783ec84cb01ec13283d9080b45641f6c06916690f6603d8265070e15440348aef16922cd45958505278909960348aef16862d24207835f16561e945628381168e506458883d904ca1d521c0c53700d250fc44587e702a6028c1c043db87b60fb41aa835715621e9457643ed8aa2052459285331d1d0f6e258856d12ea2c2c32a8b0487b301a45a183819d9e117c58f433d867a29fa166ca8707b229fa159c55105990abe03486ce850f17a458942458fb6302a11bc0691525087e7e394190c9906d61c385510ae244848828889048a35420d0c3610a6a0fb2099c53506c20e1c2a890910cd60ef446f8e751b1204ca076c0691461029656d8069800a01a40d080ed24ca009a034c411137603b40988639034210441908069014a15441bd81a101da2bac42e851e814b02940768aec814b02940d0c005034226ec0768ae901da119450e406980d203b456f41a181da18e40d0807b01da04c40da821f0aa203ac1bd892315d22bb429a91f7050d087e2a881a100f603b409881b506f60d4c13b87a515d62b8c558853318cd06d6076806900f62b7a0d0c0ed004e1042076c2af046e0a04034856d01da517c961817900a602942578b0716662bdc10f8aba81db0e042029405055e0acc05684bf073e08dc39f80690f2615b472681a102562c845678b25127a00741bd8af507b619140768985036a18ec31b86c10e21101615782b3097e08dc1a98ad903420dec2028b28897f01a42b6817900d20abc11b80ad28be2c1a207c4ef09750cf6a028a868617222c1e784be854b4e5c56a4237854a08dc159830b04ee2c9a185c2a5056608dc3d28ac100d22c349e287e710721d544dd8ad6823f1f9c08f42a5855e0a940d082b2854b0abc11b82b3015a08544e48b208533085459242778ace04dc3d082a508b508e68848ab4846f0c2c159840f047214ac159830b081e08e413b80b506c214d436290d70b66180418a893711a60ddc19e88210532063411b86610c9e1bcc544898915ed08e60568238881f01a4586840f280a12b6583915916091046034916684ef09dc1c0c9bb056509de157806906be0acc056830b070209dc5868ad71582280c57e4277a1ae23344bc827715690e06a0280690702104479b837b0cf218445674411964e18445984381960a1844583430b855e0acc0d0851c856701a46db42af80d23f0a13bcacb0b022bc2034ce8500d109362568b408357083c1b58e131cc901a620c806882bb284468f8e6680d305740b4824d08ca057401382810ad60acc1b58393143628bc1b38069258636f44ef8ed1143e285c37e8667035501a603486710f81093615980690f820574013856b06d632441c98b4106ce103c59f92c31b7a277c7688667049905762b6838102ba04c4a028acf02e618c4159415d8ada33ac208838100f60acc1c9815d04d236f44a08fbb25b20c2c13b8ae50c62501459042779b7a01ec13b8add0c620aba13bc3d90c6209dc57a430b94f24744540415d8a6e0c2c0ae8a7f12462b9457580bf09fa4564571415d82ba14ae598940522b22c9a0aed0d7119a235c707883502ba19d428cd159151105762a8857108be14640ae8c888a334564435430b861629fc49187af15d5) (ReplayFast.packedGroup 6 0x41c1af806923162b14056889315261f143a08b1128322d1c034805307022d0a03dc00d029201a45958b3509762184549402f80f600bc058811f0a9e14dc2b888891116236c3f38e19034207140e58e61038e1f042a289d9043228b20e3c069207e137c8858a1e838b153c29b85711112236c5178aff221240fc52b8ac28343153c29b85711116224c3e2888911b601a40d0818917ea00a411c843514ad06265878aff060e00a208fc07b005e36dc0d781cb023e45643e040b1805e01ec6db853706be071419282370a9e15c444580b1039625dc31a87e70a6e190c05193a11e3a340a058c5370a9e15c444587e70c86028c192800d072a15b45179109158602c410781ab0cc2164439181c70312498211bc07b005e36dc0e28537035e072c08f87c108e6141c2a2912b0f4e504c11b41cb801a295c1b5885b231507161af8537001a07140e5854f12ee15c431a888b0fce38643218e61014628b47328219a2122b020e5c2af14ae01a45188b4727762b120e2c537001a0e540d7854f0ae2222444588db0fce190c5178b450146029c5618a570356220c0e38856835f01a45a4417b82f6039c734417b841e0dac74981c71ab602c2017c07b02f6153c0178db7283214dc2b888891116236c3f38643014613848848629001a198c73241a19442348c50f402f82f6153c03d8db70a6e0d7c2b8888b0fce190c995802f02220684a22854f035e119448641af801a15b407041a18a9e15c4444836d001a08fc0578a15001a039c24b417b9b6e01a451894450cdd047e034854d1462442456240e18cc602c6058817280f701ec29b800d023e153c2b8888b11261f9c3e2835f0c864cac9e280a302aa35bc4bb8bf5236218d40f98ab91cca25ea058c395041e0dac7328351016e02c413c80e1038a00aa08fc07b029205ec3f788d900d234e45a4407b823e153c03d8a570a6e15c444587e726564f146b79109157101ee08f854f00f62894884916b1571047e29b800d00d205246db944503421f9c44585710aa206bc08f8465002a319422e8b74835f00340348a2714de28cc22e8215002a29d20d0c14902f7295c29b80690b9e28c20a4c06900f62caa098c30105fd031600286bc814b46dc58d4027963a0b2458c401d835e05e2006c01d018a00348ac8ad0801b03140bd800d0ad2007401384b1014a04c405f8678826351140bd40a5818a05ec0068569003a052405281310395052600680ad029103160bd801d001a009c13280c5159e5014a228ad8818b007403480c501d6295c0e58ada818b00740068149018a06820bdc01d02f608641264265803a0034013807b159d09360068169029105ee00e821902f5072e5578c55159505ee052801d001a05ec0d08a41147a0b2452141a1804e01a4a1b8acb0cce12ca0bdc01d001a03140568a1a818b0074006814901ae03145684149803a286a052c01d014904ce22283d70ac500760068569029205ec00e80bf9422342437f401d82f6052409980eb003a02fc0068027039651143e087db048250140d0424188c22c720e5c3890a9e01eca228b2903962ae488484d7246e13b417487450f31072e42281a188c22c4a0bdc14902660074006802702f650642328b4108c21c2a0bdc0eb08ca2c94a02807b1682295c2a490d10b5e2afa0a4c13301d6007405f8389001a009c0a4817b22b206840dad4450f81068629b88bb288a205c4768b4482f703ac0bd8a57288a147468c9405246e2ae20bdc537117601ec5934149826602fc1c4800d004e052429b8465167e456445d8b2e829311940a44155a78a2ca20a4c299167d04ce00e80bf0712153c006802702d214dc0999159144e22ec5169419145e231444586730ae104ce1af8537050235bc5128151280a1f9451788db12425114515401d8ada4a9c05f8389001a009c034801d0266048ca1b8667136e237c70c8f5313a212b2099c00d004e02fc00e8389144250143159169144a4564339401d817e0e242a7800d004e01a42b6813306aa05240aa8123286e199c4db8c5111be239c18387e70f8a1d5400e8213278a2ae48b58b28803b2cbc00e8afa82ab02fc2a7800d004e0d540a483890a6e28bc515875923c62864051820902aa509a099c02700d22884587812301ae031458341318cb61c3208fc06908ca317410a8c74818b06bc2bd40bf801a009c03480bf280a2cac0118069017e03140988a31001a009ca028b2b0a9a047c562824f2211047e03480bf018a04c4518811f001a2c441c88133108a196c4a08913163e2c0455681cb16b504ce03480c50e2604c6034877d0019047e034800d004e5014595877b0d9e008a062c069001a009c05f9405165615141bd86010c562d1c0628b35049e462a062c00d004e0d84140806908e627642838839225634f41d440bf801a009c0348b490a6e031405f8b1106f645ac56287c31462048c01140bf80d22d2400694451686119405f40c580d22d2400680271656046406287c9162103162a4806922d6434456286351ebe02fe0b48a3080f7047c9e2400d801a29f405f800d1f7601ec53f80c502622a448ac85351512014c546846b0c1904c629b835f0a320e242a7805311762a34547814928322a0a062ca7f0712153c54380c515220b347a987bd1512233445c86f6818b2a1c53f93c50fca1f9c46d888b12420fe454681af1511)) (q (ReplayFast.packedGroup 6 0xc0068ae9015a2b9422f81a915c1005600a854f002e14dc01180eb00060034574892314fe0e2c0138aed06ce044c891812d187a2ac2013c023000603ac006823f0ada041c558803b01fe117c57081a915ca254c27b8ae328322baa00bc0270006008c00b854f01d600345768adf15d229fc083837f15624d3407f883701d2117c46d8ae5111a2b82011c02f005200b40118003001a15b4558910b08c245b43f38ae10c6a222c34291b70bd2254c571402f9b6e008c001944515d900b66db800314ae00b40e584ef09ea2b8c5b78ae0805b000c6db8023001a07d45764029800604fa013c77b002a000c0628ade8047000c172401780d22bba00ac06915de000e00b80230006005400684d116de00940064015802e00340018023280a13440298b208007008c00b8015000600a45b79159004e13d422f8b2e804f00b4075800d16322c540568097004e12e45819123156d00b603494388053008ca028017001a2c940148b210352117c5894029802e01a40119405165603ac00680ad067a068c25c82c912f6448c55c4023802e0054001802900462c7427a82ee804700a41778537005201a45a480ad00462a42014c00d23aa2ca427d81be802f005c31f800c802f00540018017005200b4017806f0f82295c8ac940513e501bea02800d09ea01bc05280ed16de02bc55b40ed801a2ae4057d16d0c6a3e9a052c4b10a6e00340528b6f118a4adc1598096814b2114174406f89ea1ed45b78465163100be0018015002e00b4a02802f0f8201bc0068217144901bea028a2514562dbc22f8a22805f12c49218b6f144900b6517802d0f8201bc3ed8240805b28bc27684b109ea475458e83cf08ca2d0430b842f236e0fa4323859b005900a600b8015000600340d780ed0052295c3e0802f042e01a4122402f80d22b148d58b42805301a41278470804703a40118ece802f005400184ed001a14dc0148017005e295c3e080a50a8a11cc5a28b6f0f4e29942308465189a2274935868516c50296006856d116a1434735910b0ac20f9c90887e52206039c682402f8a6e13b42588c8913fa2d142a2830b102d005e10a84f70a02295c3e0802f002e2dbc3628a65246e2ada00bca2f002e0902017c51d144a2ae468c9236805301a4690934916de2d2200ac00d00520e3c1b68015020e15240179419063650741da878d205e0c1435f811f28462a8403dd41b153500be001801500f645640018015001a00a41af807b005e0e3c0348b351662029457b816905c22a22052c01500060034014835f00f600bc0348b35020e2e042a4836d02d22a2474890a728462a8a017c00d09da12c427b84f5015a00bc4fe8a8f25d203a40528afd0fca03643258a690f66115c292845a80f700342b68c890352143200ac029288a00a403d800d06da4b3c0019419015e295c8178111002a000c006856d022a11946b686910bd1047e5598a95096a2ae208ac0951432285c6b78bf682231f84057d4450fd901ee0148003015e5114088807b0a9204548ac807a822b13b400680690ada14342b083e702c617a49089351001e1a44073814309c502be0149445000602bc08a8a570a9201ec08f800d0ada22d4735850d22161194a0887e516ce2a3203dc56d144e01ec47d411f88e63eec2b2852e822b000c088c4b10a4502be00180691a424d240178017144e01ee232821e805f01a427b8b46805336dc2a4800d0ada1292011c7e50475000e006802f00f6000c011854f0a6e0d7c2b8888911161f9c32193c5014602bc0148111070a09bc982882b0cce081c3f582188053153c29b857111161f9c9e28e1900d206240e28e6117ea048c0148b05160e20fc58640af8a6e008c2a7857111161f9c9e286431112236c1af800300f600bc00680af02220e1413793051056199c10387eb150e50640d0411182d22a02057c5370046153c2b8888b0fce4cac08793c511261f1444488db00f600bc057910f207e348c5868b0513462c1a057c00d020e153c29b857111261f1457888eb1565008e057802f00d22d24a02811f00462caa057c02f000615240068069077e2a4a001c02f01d6000c2a8800d047e14dc1af813b0ae204540888889111602bc2c9400380f600bc2a880eb001a08fc034853706be04ec2b881150222222c4b390c30fce441464580030c8501ee01780eb001a08fc03d854f0a6e0d7c2b8888911161f9c321932b278a028c08a8111015e05240e3816904332a1c5488545267e25da0e3c00d047e03ac29b835f1112222c3f386432656045408880af00d207140918861160e0a5c59941c595060a5c5484149801a08fc01780eb00f6153c29b835f0ae2222444587e70c864cac08a8111015e224c3e28107029250740068069038a048c4308b0711d62aea0e2ca8311d629ea0a4c02f001a08fc075807b0a9e14dc1af85711112222c3f38643278a4cac08a8111015e236c0a481690343028c5438a8f0a3212c4441866701b21164767896a8293003411f802f01d601ec2a7853706be15c4444888b0fce190c9958115022202bc44987c500d205240918861160e334c01441499f122a0a058c0b51cc901ee01780b100f601a45a48023023f14dc006806900a6462c0568b4311162a4c3f38e19178e190c8a38e351622028c31a8e65158901ee03d802e816302c4017840500f502c6017807b001a) (q (ReplayFast.packedGroup 6 0x12e69e28e571271129e29e83b3877a12fa1cac01d00460d5639b8dba86770d6c1b281ca85c3087c1788219288a4a9a006c00d05c10bc6268821885c7049c0bc42df9d6e082a144ce490ace45c4609845684df0d54053828883b30b3481f811e8367007414340c38972030c25d8cba809b05bc02641ab8b12278a026c1b30676147c0b48301035608dc02686fd2332237c70c826f09c106ce0d9820f06d601341c780d905e209820d9c169009a06ac27086fd0602129c10f41ab872a138402687470e3e06ac4d781b3022e07120d9c04d0e5e1ca434181b283570e3c026872f0e520b8c0d586830766144a0d5c04d05d606ac1ca874705d6049c0e282df1fd2076442385b50a19071e28681c4825b071c31e812c894f0bbc11b8a0f1c690e560b483011ad63a4411b41ab809a0e3c7348e5b01ee17840d5404d82de049c026821885e736a434c8daa809b013425383250e8e05a429e82170482093418084c5046d0b7e73c9029263d0ab63a38222822f085c126821f215a0bba026c2ad094e0c8c3a3804d038a0934177811728450ab63a384a7064a05bc3bd86f5012a0bcc1268d1b05910136107836b072a3ac4253804d05be0ab407b8e14894f14740b7812702d2146482d821905de087c180863d009a08dc25391468a3f1d1c126451d872a3bac1da45198e8e1a1428c41459a4e30940a2451982de088a286c24d04320bbc6ac821e805f1504017450582de1382280c1b9024513f600e864c89f7275469642b786520ada0eec1d303b90e2608d813b0712047a08dc37f06f6046a137ce47042d007600e826f05b750148ac82c884df0b6c126401d803a1a5c01d826e803b086410f9445003909be2688219028605a413280d723120b6c12681b90472087c109830704de414416444d1824e050a1c0c12708c90b6e16d8027028606e410f42db87020b6c232438188ca06e406b8381043e48442ea438188ca06e41c082e909a2087a1c0c23707020824177438188ca05a4132835901ae46241c082ef047250dc6148bde89ef18f44fa878289df197445f44e386b2470448844df82f206e627184e10a7a06e41bd84df23ee0bba0dcc1b905d1023e29e808e89bf05a413284e10a7a13840dc80d70ad2137c174863506f61ba20dcc4e10ad213bc2ce86910372380c27ac24d280a0b22277c2ef09c226ec271853d23ee0dfc11b44e382d20992270c1270431137e05a8457118203f47fd841f07d9135e2ad850b0ff912fe33590c91cea414c2d888de87f30fe431344bb8972100466144b98186104c1ff8cbc8187105c20a80c2896b106c28d44b386de3d72258ce6d19c62b7a1f8c3f107d6146a257d00b1cbd12b629c8c38894b42247128790833f067c799884e843b0c1c137857d0a76087469144978a86444a247c5550e0112366d9869d1b5d121e0b5821488e32c7c7748b1a88d714543fe446986fa488c8df41078a12041a233d1ab043d119601381428333156c0cc44619f8a1f920ccca4b0332116a22fc54121ca425a22ec5110dc50cfe00c8ebb14950a8e1518094867b16149b04225870e02f4500923881ab0cf42088265060a085c18a824d06c205d409382190a7a09cc0e080d5043e089426a86e9059218d43988586844b0dec1bf82e90ffe08da06ac127043210d4177853d06b618f471a91f71afa235419f837b021e204c11282e9031a03544d4902a886b02d4710441184ca085c0a18315004e093209bc1370f423362207c5b91095093e1668311049d101629e8fd487f3188477392cc87db02d4224900d1739000600087cb10ca0b921edc0b51d010736215803f07b9006e1b891b9072e157c4aa8b8b0a8609cc2cb858f0c5e1ccc98493a50a5e22c423f82fd1ac2006c18f81cc87b302f41c390fd245a3c7a001c0031d590efe0018c2e824f000c09342f380060bca020c00300810e1600189b28447000c1114249800609221c0c00326e50d86001922886bf000c950433d8006487a18dc003173d0c2e00191e88613000c613430180062a2a17fc00313290bbe0018abc85d3000c56942e5800611a2170c00317f90b360018c1c8593000c59142b5800630da159c00318ad0abe0018c588533000c62d429780062da2143c003187509e60018b5e84cb000c584424f80063102126c00315cd09160018bfe8483000c4a6423b80062cb211cc00315f108de0018b3c843f000c59b421980062cea10bc003167108560018b16840f000c5e841f580062d3a0e5c003176d07260018bc0838f000c5e741c580062a920dfc003173106c60018b7c835f000c5a541a380062e120d0c003171106260018ba0830f000c5d141498006119a0a1c003145104fe0018bee8277000c5f1412d800631aa091c00316e1047e0018c428237000c5fc411580062f4a089c003180904461c585570012237c3f9919902b61bf408d41078aae260a06dc0db0b1903fe1bf89fa81db1234830848a81d306c409a8d34818b16ec89d40af868a1f42056c65b27e90296606900c812f39143a04073816a425a037c539030d01a6615897f082e10346ed405381e233b201dc00300e500be2ad852e805b0dfc837402989e63bcc247402780060722006c0030019008e001868e802f0dec8a29238802b15548d4400d8d922ec2002c6b308fd000e0028023002a014c001800d09a22b9200ac0150046) (ReplayFast.packedGroup 6 0x387437782b083270cac22e4113a25e044c7a4417f9ab6425a089d12f0a7e1adc40a4059842a05fc02c8ae1042a044c2a180350fca236c3f3900f16362c7c8cc82630e0a2bca094c369071e083c91e936d053e08d419482611fde292a089c113042a2c740b68a850fca383c1b3805915c22c6c3f788d9042a04a458a919d0a0641245894129a36a1d1c57941138fca383c10a816d150a467428581f280b31f947078059022604a40c981f3842a1cfc58a8b1d236a2bcc00382a0832708540bfc16d150904a608987e51c1e08540b68a85042a00d458f9149017608541b68483233e178c5254113842a016458d9249163a00d458f87e511b605b454294411629016610a805915e6044c58d82d713fe2c4a089cd0b0429016610a8d0b042a05b4542828102263a0c02c87e5163e2c6404a82150fba2c6c09486f509f504a646d90c721b62e4c88685bd0c3e1a6c695411393fe0852055c16f0429016e055821480b3016c10a852b2492016202dc059042a0a043f4886f0fba016c29e8b13162a1b2c25c846f0c6a12441e28fa8815705bc3e0405b842a342c02c87ef11b2391c58d4059a88a2c72004c21503e601642a18009200e0d4c13b88150a36131c23c847b042217dc2734059842a0d6402c837b0a6501660048487015608545aa8d0d17d100260048b1f042a05fc1bd854f042a016402d83a302262c6c0bf837b06b20eac41d87bf09da05c41cf917d1da2192437e8e2b0eae364c2f88333044e0b0c1758f271af6114c7558d9e82272e2c2888cee80b7401c10a405982fe07cc02c9179022607cc10a807700b3016410a85fb189d01660f981931636044c10a83a322d6016c326820d06f601645318bbd02521fcc41c9239232a2d8418a839f0c922ba202cc21503e6064c4c580590a3508360f98193163602ac5f3933300b22f647ed8be480b707cc8b581931636044c0558e8315e6016c51f8be7174a4ccc02c80a717b208345f2405b83262c6c0f98e8315e60c3c0558bdd06b2044c1d288390fce016c5318129a2d62ef43f3826f23262ba476a8c4480b707cc1ac819324f64ccc32b8c7d00b204a41a287dd221a4a4402d419383e60b4458c417f81562b320a6c50b1315044e08981f306422c62089c009163e0dcc0898b1b042a0e8c0c990070a363a0c1ac8bfb074a20e43f38b1902521b1c3ee814d014649ec32b817e86e7044c0f980591631060e1d58837030614f44bc88390fce383c24784688227044c5df8193163a283410a411396320dcc58d81f302262c721b9c009163e08542ae80b50cb6500c4e580af1ca24bf4312419386f602ac10a837d02d62d52089c0ab042a044c5ee855d1d85044e10a853d02262bcc4dc81931c5612aa089c30f1f0230ca055c3730156044a1b9c21503e61574467411380122c7c0898a8483e7002458f4113a31e039c34990a909b900261dc811300120dfc10a853d0f8607cc2fd8ba483e714d4004811307720dfc29e87c3169a127c9358bbc80130024089c373163900260048af302262c6c0f98f0503e6002457981131636154424f837f09762ba20f9c00915e612b440381f2895b20e4687821482270854039cd110fe90026039837f042a0e8c256811306de09cc2868b1b0a3e20dc41c88db0fce3864837917325be451c713864d0146043c31a86bf00124a7c15f451f92122a7a286c55702270d6c2a8837306fe085408983ab16b220e428f855f0fce2c6c63d850c895b12b42b18f051635158e4dc851f1c5607ca28fc07306fe08541d188371072236c70c906f1c4e19340048c00895b154424f8ae90ac62c6c25689b9171d12b61ad8373093e0dfc10a8319121212b43d8851f1071158e2a8849f15d2155e1b7835b06fe3cba2a8c3a300e605c41b98b1d16ee08542af837f1e6e31ec58d452b99f62c6a1dcc07314450dce1ac8373042a01cc2958b1b077214de82f8c7d0a86156c30343b9893e01cc10a8a6316c2155c34491a915e62f9c7e288371212502c5c783b915d114ae24f81e716310dce10a855f0a86127c0398c8f06e614ac67e8a6317ce2ef493f8c448a5708542a1855f06e6323c24f807322b2129431a865714c62f9c5de80a7131d129622f844b067e467a24fc37f042a1504295855f0aa20d641d588371072236c3f3853706e7215433183732306111405b849f094915461bf82150a9f0d64299c3ab0a6620e2295c37f042a0d641d5852b106d15368378b1a8a6f08542ad80730746323c29b864d1d4e153429d92c7156e029c511454d86b201cc5308bbb13322f9229bc07306fe085495c906f147e2e9458d919318f62f92299cd0f163901ce2998487042a15042ad8535169a01cc3d280b50cc22d94687883910522d5406c913f0b3e15ba29ac96f042914ce1bf934d106e121c10a852b9f8a2a12292c8cd208d148e57086c516390aa61548d7a88e34b748c940779316150498e855d00ee49c44ae8446854311c410a411386b2044c15083aa8a3f31246228009189d14668658a4a83cf146432b81e70d450d26a2281708263264c09841e78bfe182c28c8c7d24f61b441a481e68a3b093408c82c88a3331f436886dd05d9144e22284a3a01a128a286c7dd25be301a0bdc50d05de0c04075817b05d1143607582c6833f1afc087819e898b0da478544bb8a7a0d641d58c5f10721afc3f385a12259))))) (q (q (q (ReplayFast.packedGroup 6 0x2194172448b8d3a010216cc5d705b1121e47b8ef689073be417244739bf61a6c6ff4267a76e112a024c2670091118e5508aa315522ab453c9035155511762a0845f088a106c52541818a72060204ec09d089511467f58fa9046239f2227ce0d123d063e0c782ee887f1194126443ba88a086221cc515230d0f1ea128dc1078e205221bc0d9233e425c333907a8637049c28082e085ff178c9ac402980524122127c1af2192061a0fac31b049e068208ad05905fe045425f81f4849f0c6c12744339db213ba1fac4731f050b961fa82e487930fd41e443e187ea0f820a4c3f5029100262f9800880eb01d4004441789fe002220ac4630011103620680088817102c0044413882a0022204c4f90011100e27880088803100c00443ff880200221fec3ff00110fee1fe800887ef0fdc00443e5882e00221e7c41300110f0e2fa8008877717bc00441338a8a04ca0aec56702b9006e00d838080b700d402d43b99922088a15bc369056d0e0e197880486e703d47cc40c58bbe03121b0c4db188d07362dc81cc85e7125c1c042a382d606e2141c367087506960e981a484fb39b42588a9c84f71934a0c87c084d3193401a87c084ab1024004414d829a007412a425b83ce00ea12ac26902e908be141821e84530d9c63b8e3483a3403408940c99b1a1a746c540a58c9a43443e040a18076050a029c21b04524de2013c20f06d60e3c1a840018096029400085c70bd6172c01380fd0142392420d8071190e02d42fb8441087e3c740298fc9128e07442968109019215dc0ba41d1889e3d62013c02703a2050a078c0c902e1028600080270096171c05085eb0b9601c422080fd26fe050c015855b22b611f4369919e81430004013804b0b8e17ac2e58071190e014c12a825b01e207440a181b901fa02d405081751e3a0da468b41d18ab615040e880a481e3171c05280270002106c2f585cb01e203f48ce8142821b059c0b840f181e2171c0258c87014a009c000805304b6095420d83cf087e0a8c117827b0a5a156c086821f04fa1d3213dcf5904a711f41f1422f80e217dc7b8814281e3012c6438fef000206ec029844f01e23d6426c8c5281e3171c01380010bd6172c07e808501e1014e12c8382800300042e3804b004e097402982530c6617ac117803284b30eec179422f853e036423e80f1805e050a029c00104b2012c2e385eb0b96110421e80e71f0e44fc14f847d021603c47178f1d06d205c2000c0a507ce014c31a85c70096321c7f780a5004e000472480bb0bd601c40c68f87045e033c06b802b08fa03c4019922f09de3c74317894704f62c2c55a8acb20b22c3a13dc35904f62b545578ad9079629f213dc583157611a453d422f8096171c6438fef014a009c0008451083615dc0a140538b8e012c6438fef014a009c00085eb00e23e1c225809b01ee00ac0788f1a80030fd40e985eb0b96150421e84530d4e087c000809e804f02940298f1d004e07ae2a0855b03a3106c2bb409f993e1a6c65140538096171c2f585cb00a64a4c0758071190e09ec04f81eb010a356c11786bb06a2472c0e8817084f717ac2e5929300e200ac07881eba526114c7f18451005e456c10f83bb0df603cc64f405381d6012c2f580710b8e014c04d802b087e47c47c380f188fa114c4ce40538096029420d83f51fde07ac0e985c70bd6172c643827b00a60ee43a7836101e20dca1ddc69b0d3a36c21dcccf101e2327a1c1c6a7233e087a1b0c44106c232821b9c44119e60d8634e8579114221940a4405380a6325a199c57520150c4608984530d550c1e2ee82eba0160fca16cc05d07c90b5e0b5812680d301a421c8008800b3e1c805849500090b0e7a382c2819702a41f180ca85a30f0c00442c38bb21162150c5bf1ddd09de34b8223072624bc10b426f803a15a432042638ab6428a130d40f0241089e4e389d30171085669b812083bf077c10a8f8d1619085618c831115e107b611b823b049a07b411c420d84720c1c126414f829e482a061c437018600220f9c16b037249ac10f4193881e0f720bfc3610047008c9d5411388660fec004411189e602ae29e83670d86412423788d311ae21bc1d7848b02a60f14405405b84ee151c0b8400b89263742004c009160608540b6800a80b30d8c05390fd214a1484a2c880e8017016c5428059042a2b840558a2302222c7c01a912f163a1bf48d88ab700162c6c15082691b7a2bcc3e082d9153d002e10a8a8500b62b8402c80ab02222c7c01a8b1d144646c455b836b225e1bf41c98523076a0c1400590ba822301649e28b13042a04440038b1c82230854057cb930ab612648ce405b8156016c02c80af1626288c8b59193156d02be02d8a85163a0444089832b00b245cc0518b131446464c55b936d159a4b2c58c892f0cb602ba089ca8500b604444d38b1e8223016458e92df021e0da410a811115e609cc18e83bb13ce44bc58f411196362c741b38111210642bc58941119636016458e91730146085458f8b13144644bc75f91930eb6178455b8b150e4e05fa02dced5163a016c542831d04e60da402c92df021e17141dd82a7163d016e02c805b021e4b7c76a8b1c80b72a145798383042a14fc08981111daa016c8da87f911ca064c37385110951064e2a68b1e8223044c54282151c3a1bb458e8111163d044e10a81930226) (ReplayFast.packedGroup 6 0xc3c1868b47155a3c1456291b1075e206a0d3c237025214da04ecadb00b22c4411b809d0bf62d2204ec23700b22c441bc80911526157c2358b47061e011ca1380978a7626c45954047825228c411b80a3014e425c3318ac4803708fc04b8b4300362d2411b8211025228c40488a930abe15041cb8167027a04e48d58ac51a5e02dc6a7401b846e08440d3830501222a4c2af8059162211ac5a3830f062a0c645808aef155a0e5c8c4827306e207040b38139008e006c5ed8d2e808f09cc12381bb12ae011c04487d71c35006e0488a9300b22c440d38211046e157c2358b47061e2c041cb831515de09cc1b883512312025c2a0801b03320272108c091152608dc11f9189012e2d0c0d3812914620164588821115de0c4c5568263169246ac5fa8ac5107228ec4148ada84c715048b58c8f03321292108c091152608dc2af8211047e46240b381a7060a09cc28c423f80b22c440948a31012e2d0c0d38b011a7a0de4187830d168e2ab478a8b49235612ec562421180b22c4404b81a7060a0244549823706960d141cb839b1a7a08442a0819922b2144a108c0591622025c0d3809115260e5c69e8b01061e2d1c78a8b49061a2ab41cd8377025208dc2a081990976129204bc1a7060a04a4518823701222a4c2af80591622150404b8b49042208fc685918718f62cd42768b2b030a2bbc131816706960d141cb839b09462c0456d830d155a3c1456289bf2469098e11b80911526157c11f91870422069c182854104c63cec76682f50ee1098e5258236847f08440d38237060a0244549855f00b22c445a3830f062a2c045778397231209cc28c81668423069c04b8b49046e04a451880911526157c1088ac5087214f48d88e5700b22c445a4835b168e45d45098b2a8423069c11b80911526157c02c8b11230e172428a8886834f069c5a181a980b22c441ac81291462024454982370a6e49ac5a48adb06f60e9441c87e7236245cc56280a30681069e11b854101222a4c2af8577034e04a45188c8f08ae108c6c341a78d2e024454982370abe15042bb845b08ae066484b84451e2e106c022816392ba0f72094c091152605ac11b409180b22c4411b8091158a058c3d28b4901d6343c41c88290251058e0ab81628253069c56d409180b22c440488b4902520f2c5a1412982522b6c02c8b1101222d2411b8d110ea904a611b805902ae098c0b840ef80b22c44182831506320c3c5778aad01de2c0204bc0591622079c9998b47062a2bba048c12915b608dc0488b4304c614da048c059162208dc2ad812915b60df42a0823f1462024426b821126a206a45a385f7077622cc21b409182522b6c11b855b047e28c406c845b0d161a442a080970122284434883e309de32d204bc059012e2c42048c237165614ec2ad805916220d5c10d8541278a4b1c0a88aef0146043c0488371219e0afc2238feb1dea403211fc15701d6058e02c8170825301645888357025228c48d485211c0904a611b81290cae0292094c05916220d5c11b823f0a824674052864b033202ec06980f901ee00bc2238493025225248068013095e1f7c39593131dbe355c5564129846e467402c8b110a1211a459a40a5a33a156c2a09097088a1e2405980f709321a7c22b40959e9a43f202cc23700b20e3c0b1836b22d605bc1078b490252029431a916f1afa028c8ac809504662bbc642936c82c708dc02c828f1686058c562428f8ab615049cc86851ee2258c07286ab060e115202cc23715b60a3c5188059168614dc0b68e89152614f41ae8ac50412029c1ec8e1101990d762a08f710ab6196c9629403212e111433b867d0b72109c05b803314220f7202ccadb051e28c411b8059158a04a420a82918a12467202cc28f146208dc1b180a7046a2d2486d816d0c6a2a4c852922700b10a3e0b78236846b08244ee4163846e058c11b855b0a8246ac5a490db172610cc0eac6910fbe0fa420a4129966a04a45498555046e0dac8b58b49046a0e3c10781d5014a343c05d86610fe649848da8eb1160108d65a48a31152608dc56d8cf9247d075611b812915262cd41c7820f03aa1a4474f87de83ab083c1c7823722d62d241b580a51a1e356c3f98eb1218646fa0b1c16f146104a60b68236814b08dc8b58b4906d6399472a80a30fe645cc3f788d91c4e1afc0ea8f511602399405b80b106d6083c11a82370a8246d4052855b088a058c9a88129075a40320ead16b169225047728b470d8a2bba0d3c541146202d40d380fd0ab623bc7b6845709d2116c3488e02834f03645184119868a3d9a03dc00921b650641b6816d006a05bc967807a812b0464595407ba2d615240f3890f089e0662004c1e70012018e09380a08013152478a81e722d649e40d3806300f602540048ae8812b45ac2a481e70012508c55f4009a33a243c3b680091b5d01ee03183051e2a2a6404a94191726507455086bf00f5025678a8a9922d62a541ae8305153a0cc47748aad06fe0e9c41c919d0fce14449e28aa080c749e478a916b034e018c54c8d5d1b260a441478db91a3a1b7c04a4063a4f23c548b581a703ce35746c981e303aa07846d78d7b194a177c031862308563da473e449d88ca0252129c29f005e094c3ef4497a016223a248c49d090a1112138d00d240a09c40fd41d18406081446481d0891f4a4c07e814285cb)) (q (ReplayFast.packedGroup 6 0xbc80384ed00b6011c37e84c906c201d406e8f2681d315040a587cf10e20a9a072cf1515d21afc36f8b25080609aa063c21f233a087c2b980ef151a031c597821f01ca26c421c8b2509422cfc3ad8ae90e8e2bea072c0ef043e0394074821f018e01ec5c984990a35039610f801b006a2d0429e80e4818f031c59280ed043e14ec0b78a2b01de2a3406d8abf08c243f2077c16d043d03b610f853b003603960b6821f1d7e199c0b78a2b151a036c55f83d91d0a2b52063c9ff043d01ce5a08b0b018e01cc54640c796822c2c3c98047167e0d6c1be80c7090245640c18b2e818f2c2c3c98047167e135459240738f26011c59f821f12f22ba40b58a2b06b601cc57d80c71072244415240c78a7a1f9c70c91b125be4a740cf8abe80e71e4c0238b3f00e6087a03bcb2f15762ccc7a08b0680231504063807700222052063c55d0a82143c0638541078d031e29780118f26011c06e8011225e05c2008d4250022157435b84c908fe143c4ae800b172e39f48b284530f3e031a06ec55d0a8214bc768917d0992114c2f086b70e7205ac2ae8541054e037407184e701ca143c1e890bf088a004c6ad80b881cb0e7c28d8f6511ea002c063c0c70225036e06f855d0a8205c41c98ebf225e0dac2f080db230e143c284852f01ca1adc6ad40e58aba15042978fa9217e1adc1e8810b1c15036e06f81711d7e44bc2f087930aba150406d864f0cc2168a06fc0df01da46744d8850902e2009c017810b13c1037e076820f01de037c072817106d60e3c1a8802f02160a7c05b82331d5239f2077c0ed0a82156c8ce845702e239a487b88c881db006c8b585410ab6467407780e901da040405d919f03323c5c84b8445016e058a080d053229219ac3f98d0f15b103be276801b0a2a143c28487c101de02ec0808a8d25ee2cfa080c101151e2a440558a868203414c7c8905481df156c2a084570332106c22240ed882a2852074ca8d000e2d02024c04906a9036e00d855d0a82011c06d8e830aee146c65a82a681b705c400d839306d60ed400d8ebf06d615742a0804701b615dc07685410aba15dc1b58393053a497c07440db808e006c1b58ebf0aba15042bb80db01db3a54074cebf225e17842ae8541102a168c26491e081b7006c8978047066a21340cd9403056209a42468b3f15f62a348eb8ae881933a1400d40478036011c00b8e850029023e57a8aff030a2b7203acafb151a2cbc7788b24802b15744938ee90a82053400a816f1eee31ec27680750a4e0d4c14480c9150629ec53e8a8d011e2a42064c147023a024406480db06b217ec5618aff16662ca41048135236a4c3c69a82cf0fe5036e0488b07156a2bc43fd8b05161e2c2c104823506ca1fcc29d846f01462044436812503ca39f419683c501d903260a380c90bf62c1c57880e91539032657f8aab01d22cca048cacb155e2b647a08ad480eb00542ae8c7b124e02d41f6864f0cc2064480f8345069a08cc80688ee802b00548ce8171072644bc1b587650769005600a83931d7e15744938541029a1ee47b68e0d003223f200ac14d04d23ba400a8ab3155e286453d8ab50aaa02f44a18ab11e2a11345614015829a09a4774801514fa2b2c564811d026a250c8d98ac71c1e3c5441b809115b100560a682691dd2249c29380c9002a1054585401586ae005403a40c9828e3b6c69d4075882a2a3200bc04700360534180823b00ea0bbc74282e90192050c12d821906ca036c1328465002e0894711820c81b703240a18c91007503260648393125e0ee2064c26505d20c040a6823b0aaa0324190821e8193049c10c80eb048217e204ec04d012f051c1c28d3a80eb006c0238075073a028484a8075a2d608640a6823b06020ba403a83930732099411c91b51c1e20dc414407580ea025c10f82e901d645ac10c8301029a08ec2aa82410e7e09dc2fc8264812f0f6c48081011e0a0b7c7f640758286492c01d4047803645e403a8047014101d603a8e8b22f215ac1cf85411dd2249c3dc802f02d6226480f919d0cc206547b68c7b02da3ea44d580b7020a171c0ee8ba7249a0804553827d019102461ad88291b320eaa03ac07501220bba03ac07501230e7c80f816b1da2249c2a0814d0f7212947b681950b7e00643028ebb022501d68bc80470286096c2338218808f0e7c0dc821f047a04042c4820a8037011c11b80911526157c00d8b4908d6069a00dc01b15de011c11b80911526157c685918718f62cd427681851655006e02c8b11013a0d640238f151692006c5628e3306de2b6c42c8d948037011c78a8b4901222a4c29e801b025228c402c8b111c0a025a023c09d003604a45188091152601645888b47008e2d2403a8ac5035206ec577831f0a7a48dc70290410d7e1b0c56d80ef16560b0406d41bb968e01640238b4912f22c420d4cb4700b22c445568075158a011c5a481291462200c4844075968e01640238b49013a04a45188b11046e25e457789b9155a0c644848839107a1f9c70c880d25be45cc7139175021e028c35f8b2b096647940c68075078607a204bc0e715b5011e0d3805916220244549823706b2006c073804715b6244441c87e7012e4b1a0d3c129146208dc20a85371685027600d80911526039c5808129146202740d384151685069e0d38b4915b62c0400d80bb025228c402c8b110352) (q (ReplayFast.packedGroup 6 0x4400b821708ca093411d803b0602475c11c8555006a151403984650286086c02483b701c208dc96582e8809301cc126821900ea05ea01dc01108ca093400b8217006a08ec2b48fdb0592028432d8640802f004411d8017007608e402492e9060101260088017047600ec11c903f11be38643f3803522d608640b491470c6a0d9c29e846502a605440518eaf0a3900ee4a08035802208ec1778035024e05a410c830106c614f42aa803b002e014c1c6804d064a0ba41de821f27a61d1c1a3824d205a3dec0244053802200ec00b803502d20c0411d92e9047101261408209071614f41b1804902564e9c142944f0fe6014c70c881d0c6a0a343c2404996ae0bf42d5818b081e112201dc01105de00ec1748209006a049c10c836302d20c0411d8049003632440398e350c7a4164466818d1c1e01ec1268117045e39640e282390646364a03dc127043235f48da810f098a08e2024c011042e00d4093821905de0d8c0b48301047651040c088df118a0b2201dc011006a05a404e403580220bbc11d80350076085c0248c91288a08dc10c870306ca01ec180944111be238470c87bf012a0ba405286c5087d02963bf8635236e3e7c2048750812b00440248c91046e00ec10b823b006a050c03d812f060101eea228219192208dc935826f05d218d461a40498022028201dc03500220bbca0c82190076119c0a1403b806a004416383010ad202fa01ac01105de004416481430476029c01a821705aa10fa01ac011059214ec0a180a7007600d43288ecb05d218d410480cc806b00440a1803b0476005c2a982c90a2e100c01a861d05d100d60a182c90a7602541808391093a24bc28e8d14802315042ad801118f6243c0b780a502da00d42278a4b233e3aec0078019129100d6008855b18f61504487816f014a0084252807b051e2e5407440218042004c4e640118a8205bc05280491362129431a8011145a2b04053803522de2d1201ac0af009100460b780a50a8201244d884a502da467405c801117260d2401a849b01560662008c16f014a150402489b1094a467400885910b0a0cf4176919f0fbe125c35540118ab605bc0528541009226c4252801114220482008c16f0f8202e40528541009226c4252816d233a036c75f8011067e336a06dcb9500e646742a0801b276e066439987030fbe125c23940b982de02942a08049136212940b6919d1d0a0a3c00d8073077602e43e080ef172a0cf43998ea11bf502e62ad8499172502ae7068e7c809302948ce84ed02da05bc28d804908ba02e406d8a19157629ec55c8aaf015602f456192f7006a006a06dc63502da05bc08080db142a2a1c0768a7c8203289c5688b2101db029c104853b0199036e31a816f01b628947ed875b143a1d1c50f40db81b62b3c8b6919315b21f9401a8fc50035036e05e822525ee199c75f801a81732cc45478a2d15ae2c9c2388ac0814b05b40b7835d01b50126147816d1d0a006c0b780df014a02e405d810101da25440244101951e28b45608b271f8a4a2a076c0ed233a146c22e81011f8a415497b87e51f26289c8c98b20820301cc50a81d51f7e4312076ca7915524bdc55140b9a33a146c0b7816d051e3a1406f801b017201cc52584230842361c50a8a2d1db63a448628a1681731e4c052919d09da02e43e0802f08da03b422f8b95067a1ccc6a380ef9f1e1c0c0038a8e81db154c525919f07be199c2608e7510ea343c54840b98ab615045c990db0cba02e48cf81991db20f8a05cd0db0cba2e4c8ce855b01da008400994250172126412984b51cf903b65c9919d0ab615040178ed9093211fa074c47f005d029605280ed01d23de2076c0a502da292c47980e9821200ba052c0a50702088a052c07304320294065c2a30141029611d8241025601cc0a383010aaa05cc075804d05d2129c1c3804702b6085c3f98e19118a411c1644075a59648fc02387f31c9e085a039c21f014a01d42a0855b233a01cc75c84450f120dc44ae875d018f1ac49924073814a01d437e916b157e087c03980c7161618d406580bb01ca415456a8a8d131e0b5c0538a2a81971974325855b0a82165452540a5818e01cc5a0821f1a262c2a03ac21f233a15048b58075088a425c05287890b86126c022845d07b901d68b58abf043e4674039855b018e2c2c2a0864b0cba01d41798ae90196116c3ef80e500d60ccc56a8b2f14064b9457d8b3f121e0024183866c819701d41798ae9043e41f41a283470c9645ac55f919d018e2c2c039837f0f26199c06580bb01ca2b549898a031e3e2bec40c82fb107a197a072c0e719bd032e32e864b018e2c2c039837f0f26087c2ad8541149606642cf90f70bc62c94597821d09422bec370800880eb197410f855b0a8201d406580e514963b6436940e581961e1c32e916b157e087c05d8257005e199c0638b0b06ae01cc1bf86b306a20f8c1368ad504124082065c21f233a156c2a087df005e3b6419984ef07d22cbc10f919d092a039428d40758cba45ac55f821f233a13b403987930ab615040178ed9093211b477e84ef019602ec0b28a8d22921fdc40c80750fbe0f7c26383e911922cbc28d887b02622bea03ac0bb018e2c2c039837f0cce097c78f8ad480e7087c2ad80c70a82006c0398075203e0f041a2868d0f1e10cc99c4075843e006c063807301d2) (ReplayFast.packedGroup 6 0x9fc0e24003822e050c0b48265022e050c0b4801700060d7c04e8157063614f41b3803503e60e24011807b0372087c06594270752090c31a88390d7e1f9c96f810f01821d8c00180a30c6a01ec15e801d9fd61122001c1170286055c18d8035046e01fc1b3801d000501fe04e8117028606e410f861902d200d40ab831b01d21a9c31a8a3700fd03a604e8117028606e410f861900f60cb40b4801703e6199c0748e41039503a608b814302d200d403f8117028605a40f9813b0412005c16680e902ae0c6c1b380350712237c471881d10320b1412540e9813a045c0a181b9043e186435686350197045c0a1803503e605a41c481570636451c61988cd11b601fa04ec017006a0e52011c117028605a408b8143006a04a400b8023047240fc00e823a80ff005c166811f207e06ca011c1170286055c18d802306ce00d40f98389060a239c3e283a904c9008e08b81430372087c00b81f301d2008c04e8e49018601fc07c84e4813b008c0748117028601ec0b4803502ae0c6c0fe8197067608dc00e8265000700d400b800301b608ea011c0e9006a045c0a181f300f605a41c4801702ae0c6c1b3811b023a008c08c858b1aee0074065809d0ec6237c41c83a903b1046608c801d037d047672491cf0185046e08b814302d2005c1af4119822e050c00b815706360d9c0b48035034606840c3870f01b503a608b814302d2005c074835f022e050c0dc821f00f603a40118617079a37243b9841304aa1b9c65781cd1b85008e08b814302d200d400b81f5004503a608b814302d200d40dc821f002e186400e817e8197005c08b814303e60a1c184813f243206fa01ac11709a200d203dc07b022e050c0dc821f019605a400b81f304ca0ba4023824d0472240448e82ee80f7045c0a181b9043e01ec0658169002e03a4132801d03d903a611e85c12669032e08b814302d2005c08b814303e61344132830b01d101ee08b81430372087c4e58117028607cc03d801704920cc40e280cb0349008e00e8022822f4a9c0758011003a05ca084c48307c1026e04d8e7c81df327c2098da081db104c1fe82551961014e194805281ab145c37c40758a123dc200bc0d500ea005c308801080eb01d406ac07b01a903a610b82191e6e093206ac179003a03a40b480d504ca08dc11d897d042d03a600b8d91002203a493580e903ce086417480e9002e079c076826501de11945d58389075620e441b88db1b2209ec11b824d05de154c3cd85690412199c22d828b0c6a04ca080c121038609d2077c0e90426005a076c0e9002e4a9c0a1865b1181005e03d801701d3137c10f40db8aa60dfc704909a80f700740084017802e13d406d4017802e036c3bd807b04c9036e07480eb0876036a074c14305ae0862070d2f7161a0d6423440db88ca0934132846501ae038406d8219046e079c208851d05f1036e070817701ae0abc0f380db09f9038616480d7046e1b2c29c91d881b70a6497282b281af324403a40cd9aba032e0e2818f049902fe08c931a817313347aa4031891200c2057c0af0c1e01ca057c6150b7616e42da85b70c1e184c05c80bf08922e7405180af22de18f409684450a8a072420b86c3055502fe30a8415015e050a05cc615082a16e42da80b91f52050a05cc5050c2a10542dd85b90b6a02bc0a1812703722c3c0918449173a11141be80a3040e14c4495934c815f16e42da8fa8814f029c657840107ca371c4288dca815702ac206840b195102ae65383e51b7d029e657840d1b8502962068d3e81031db404040a18a82099c84b8949067a003c1f987de813b3fa4813814f2049025665684011b8901ee0ba8075043211940f9811b08ca0e5c726813d027214f406b801d0ad250dc22b85f71d76123c20f8d01089101d603a82e3043101d603a87930a7a01ec1328047060209342d9821680f71dec01a4075870200d40ba40638c324f4c1a3838d088619643928561266a0bf417d87770ee21aac16e8f3d0996115c8ad80f90621014e2038e208093018c164824d280a086201dcd9b1b3e0fec6524035873e00d49258072806b1a5c0658035272e1e4c0238697009200440b5864d0076343c41c80531052105450d40538f26011c34b8049002205ac20a8a2080771e4c023803b161a04445b78b0480771e4c023805316de00ea029c5fb15ad00ee01d837b02222b3a024c01d233a00742a080dd21ed00ee1ad8a0c806b1e4c0238219168a15040248aed00764e5c0b68ad9161e0a4c01a88391fea1f9c0aa40498f26011c5a2804902822bfc10c816d161e0c3c2b5917d22f21bf403987f510761efc8c384ed0a120eec3ab4049806a00ee0b58218806b00445878793008e28bc2b5839f24964e5c0398ad9082a0d6448888390fce00d431a803b02ba3b3c4e28ac2807700445878359122220e43f382190a822ca40aa853b23262bb42718ac306de433c08786610456438a01ac2190a8246dc2259277165100a629d8b28802f05a42324011806a0dac008823b002e085c01d812702d20864180836700920b243ad8fdb206a00a411c824d0036043c02689b9063a450413985670b8a39fc14d4049824e086405a82170476151446088c51eda193c46f87f3288246d400d82390ace284425b403b8022005c10b823b08ca093401d83011fb60b240248c91288a08dc20282188093)))) (q (q (ReplayFast.packedGroup 6 0xc03b80f9149501de2f185ca806303ec018808b194a0f946d740318006022c22080b10166150434b850f017e044c22983eb0bee01dc0cc8815020a11f477e86d30b7a17046dc80871aba366c69d80311a3901de001808b088202c405f811307d617dc0b585090022143c28a80b5014618b433385410d2e26ec09480c10cba1704050808706b20dfc2318077040a0c1445440c18006156c1f185950b5902fe2118052816303ec03440a1961e06f455a408b8006467404586970133000c2a080d9233e292c2ec84210922005c899850b0eda14441f98f471192003c068913f03f6481499c80b5252e3ea2045c0030a821a5c04585d90122026402385150a221e4c3958445212e02cc90240998006005c43f84211cfa03dc5254091a33a000a045c00300f2150434b8063011605ac3ef919f0bba223c07c80f7002e112c01784d7008e11e45368d5b012219ac6d184131945022e031869700ff000c3ef919f0bba223c285801680f305bc001406380061f7c8cf841d01ee39f202ec0992111014e0018541088e03d452540378006156c4ae8294806b00d4035804d006e014c206840b199100de001855b0a82017401b83e5082637cc805895d284100de001805d078a33241e7802f006e3314249850b28410176001854100260f5c02e8cc9079e00bc2578cc480bb000c2a083e5005e104c2578df280a7377c1f28cb6809b000c2a08b97074200e45238e7c806f000c2ad8541196e33144ae90bc806b00dc6f4840b07ca375c01a8cbe806f0ffc20083f7006d0126001855b087231ec2a086a1088a4b2484b40379992377c01ac03f172d006600185410ab602842528019276e0cf460a402382d6000a00eca4b0005003673e8003822e134410c80230006093416d80108007000c1808241022e134410c8063043e050c008800d02521d1c253823905d200d489182ee801b045c268821900060c04031821f02860034194843505de18f46be810f003a26ec174401d80c6087c1c3822920b209b40c682b6801b071400e821700c6087c00690c4803b0074031821f0006045c26881430432090418080470a7a008c02683b305d1007600e8011004500760238239006a00741774035822e134410c853d06ce000c1808063043e050c31e84f70b521c74174401d822e134410c853d06ce011c001830100c6008c10f8143003a18d42d486670cd6416c174401d822e050c011821b09a2086405880e8801b018c006822300450036011800d006a07c408b8143003a13847108053014627da00ec00d006a07bc0f88063043e045c268821905de18f400e8d7c806b018c01182ad006a008c006903123de0e3c01b805d125e012202ec063022e13442da80790cc9012600685df039e003c01b8ff700c6045c26881c6806f00342ef81cf001e40c401a8023022e050c5c880b51c8500d6031800d0bbe18842dc85a5002e031408b8d5d1b3600dc1e482e51091005e31380af0c3d003601181170286003400b80f91cd2040400681170286005c07d8e3f01f200d403183f8806b012400b81f7022e050c006821b00460dac06680e90069012600b81170286022c0fc80af00c6187c2ec807e801b005c031811709a2050c0068049015e022c30f85d9067a017203fc1170286008c07c80bf12320ba202ec063043e36cc34c8db48093005c00680630c4e10ac06081171ace050a006c023002e00340fc902701aa012435f8de2809300d406a923b003b043c3dd400d802e409c6ae8063003a0f340118d930ed21db4192832b00fe012400683f502060aa200ec01700c6045c268801d0b6a0cf44218623084a35ec6da8d9f0ba20174084401d802e409c6ae8db30cd2032a00bc023002e007406b4101806a086c074c063043e000c08b82410602011c25f82e881af018c4978222803b0d2c1a283b1071e0e4c13f8035003a0ba4031821f0006045c08a818d02fa07ec0d784a7030d0076174806304fe087c001822320ca423c46f824e802f018c00e80d7071e0e4c01a801703f60634074908f044503a6031821f0006045c08a82e881af007403183b506d2088a00ec0630762035c0e9931f0b763b9c978801d055a03a200ec06303a616ec31085911dce045c0a186091cb603dc060801c81d30ba40e98063043e35ec6da866b077d035e06a8329038903560318222819b39a407b8ea28197045c268818900c6087c0a1863d173a06c2060c063022e13449b1409d8802327a031c023002203042bf81170286018c29483430199018e04e802301820354196869700c60b84065861905ce0da45c8892f12d21aac655834b0cce24b43b882bb12e2043c96f87e711be1fcc0018385046e4e9c13c936f052d035634b82e1019618d4060861900460cbc1b3853d01aa1dc43bb86bf0f0a235c1d792df0a3a141c00840d58182186435580cb0bc2048406087170021018e06b806304ca030419380cb0c322504080406381ae030419380cb0c6a186408b8143000613442c4871901d20e344a0806316ae03544b281ad070503a608b84d1161e0ad425c824481af035c001836902e9035e06093d304c9032e99a80c181ae08dc00180c10601014e19491770c6a014a060c0230d2e0b84008821722b215841648d850a4902761d18022812f1584130407f8006025a03dcccd080237b201ac11705e1008e0018174802f) (q (ReplayFast.packedGroup 6 0x11ec0ba40d181d2355c753900c818b146c0484081823a033c06280cb0d023cb448b808126b6022c2ca81268197002404840ab8a7a0d9c2aa87030716101481a944120aa237c47287e71b121fe4141815a815330b453740a5819a21f2040c1ab122e478201acdf10802334200ccdeb08163762004c08100121db406880cb00320294054803507ca102c64c4035810200243b68de100320344004876d0196029401a80a980ca062a052c0090eda0204065810c8133022c0c2915b2112004c00784ae8103035406580090eda006404081730139020615086ac80ff12bc01740479002007201ac40d0101008665c83e51bc1006600487650eda032c06880d5008e00843c980770022193403983050032037c096802f091a198409c889b02ca00d4071870f0092232472f8013021604c418180a31f5e03fc5784049813a3bbc086401982e204b400c4021808e1e4c045807701a20044004876b0196035442a812502e20084017812d08fe04e42c88eed02de049a004c07f02da032c0688009029602ac02480a506a61cac04c812d02e10296004807f029616d406880cb015617643168049001a1d843b3816d014a210c8a88d5b184a05c4017825128ca04b405440ab819a3ee409340a58296003409d80f702f9002603f80cb01aa036408980a70196034403f80d902262324101807f01b2032c05280cb02da01fc06c80ab01da00240b8810301b62aaa081c0cb01a201fc06c8113119235da06dc04701a2193406a8a17153a2a841bf835b0a721f0ca0280db23b22a5454c82cb0d7e0ae454d40ed8196034403f80d9022623240b680d503a235dc023807700122a745508aab0d5a1aac1ac8539004618d433385a914f1014e0298094809b019475d804d021d036606c806500be007206cc0cb1eca01fc00640959fe60032040c40b199501fe0b980cb00fe027401f80ec80ff032c06a9205008a0364a328081025a01fc3958102811f057c00e408182da034406c80230c9a032c06a9205008a174c8068081039a1d8404f817309da079c30c8047011e04f40bb408f84fa023c387809482ef0e5c2258b570bf904f606c80230196035490280450ba607340af9293027a347206cc0d5019605b40b9817702e2481402281cd0ec200c409381031f2e03642ec8049090a1a5490b827082ef00740b9c0d101aa032c0b9800f211206120b9c0d101aa032c04583f31d7616442c2810f0f563e1a0b6c0d10021059e012851a821b04dc1fb840b1bd5029e79e8efd005d02960b983e50149009601280d700210096012817101aa029c19b816701ae034c0868f3b111e3e8a086c0d3030e0094049803a814f061c0698025012600ec06a80d302ce00c4012809301ae3cec44785dd1e7e189405385bb25c204320b3c18701a6009404980d501ae044c0bb81670156077c0b6839702e105b613988c921964bd20b3c0d301aa0094049818702ee044c19b816d072e035c46481671ac2057c17f810e82cf035419b83970062034c2a28f610bce05bc0b3416d804a05c204ec183013a0ffc0c140a7862e029a012c16d004904de6ec83ff1bc100960128545088d00960b680d301aa03dc06b8031004a063c03b40258c4e009409b845b0e56052a0bfc17f0f410636032818c82db05b40c8807682db0f5406a80d30c4a21440b641918062063e68486aa831b3d1c0c5cebb0d550626032900b1d75002e022920500163d620c3c493005d0616081802f008a0f742c4858518de11fa0c0c429030104f601885d3027a1d9c80682bd1add060e6f583e51981060601f80fb026105fe23b802e82fb210c087417b8bb2005a0bcc2c3002d05de18b8339015505d623b851a82e731fc2058c8082df01ac17540ed972e007204dc0ed013632cc1fb8cba82db1764093409b880210346ea40038136000a0b5c291000505a673d800280eb01d400141638872000a0aec4870005055e228800282ab0a3c00140218042000a0a8c44f0005037606e800281bf037c001405b80b6000a088c1110005053e1998002829b14dc001414b9f52000a0a1cfb50005050647b8002805f00bc001413f88be000a09ecc7b0005041e0838002827723bc00141398332000a099c7fd0005001e003800282632524001412f9a1e000a096cc8f0005049e3ef8002824b3edc001412393e2000a08fc1d7000504764c58002823726c400141199ee2000a08bcfdf000504565c98002821f467c0014105a30e000a081d0970005040686d800281eb417c00140e98ab2000a06bc50300050356288800281a7143c00140d18a16000a067c509000503362ad80028197145400140c58aba000a060c55f000502fe0b68002816715dc001409f8aea000a045c541000501de00a8072806315cc00140158006150400a87df233e03dc22381eb0006150400a919f011603dc22380f90fbe01ac12c803101de0f9404f40318006156c2a0805d2016000c1eb80131cbe00ba00ac0150116123200ac0030cce022c2a080311eda111c0b5807701fa01e405d80cf01a6114c061801507a61454284802b0166006c40a847d09cd02ce8298a83151e0286544835900971c0c06d4015800600c42a08f6d088e01dc04580fd08a6030c05d913f02d6199c2ad869700ba0f5c0258015005e11e435c8d7f02523b7c73c905314f10056001851b002a3bb43d5802e80ef) (ReplayFast.packedGroup 6 0x33422d84550d5610840a84029801e0532011c00f0046291c04983eb26060032011c00f25da0072010c00f02e100560078001142d004e04480830055003e007807900462a0c010800f00f20054587801300ee2c1c04080cb025202ac586402182d6004a00fc38b020d003e00780158052195c03b400f8026003c0408076801f00a403b865b0026032c0948635011601e4011800f00ea01a404880d3002a028c00f401581960d64010916f0fca2d1400a8b32803f03f405d914920aa03843f98f931f1e2c8400f8b308053004c03b802900c61a9a014c07701161ab42ec8119002601dc983854b005203dc3568055003900a6356801324c611242138104804345cc0148152803339248e5832305f9005e23e802e8027003c04880170032004c16840199e76002a00bc00f002600ea00ac8db0059004e00980910062003c249817f1eb203f2009c091013e002428d84cf0015003e04880f90026003c214842d01f633d400b8de119d20054604401781d6173402b4013801e108c6cf400f8016004c00b83c507ee003c00c40178016004c00b8137002600d401040178016004c00b8d9a8027134c023400f810a10b41fb8d9e8017004c007810d011600dc005801300ca3fcc223400f806e004c005800f00ca0252007c091001600dc04980af001d00de00580370122004c04f8031031201dc03786aa808f063403b403781220024009800b006e043407c8d9f00a605e201bc0130016043407d80f9006e11643508448806f002c07c801301220434004817b2201004e0058013006e367c0239159039a0ffc6d740478016004c01b8d9f0122002402980f902f2017a01bc091006e00d68ac81808043024400480c5092600c402f915b0d59004e005803f148e011a005c09100160f942058cb90bda004a00bc5b9001d002e0108ccb0122002469d8035002e0174660800b017201ba02ec021199602440048d3b006a005c1ef8053007603a48ac82150b7201f402e9205201a4b2403d80c7015a323463c82211cfe2b045618ab90d86333a01ac5df0bba176c0008c95198200d416984bd00e10176005800910fe014c0749159042a019c27540218122008402e803b001202e4071806f8bba022c0a586a1012e3ee202ec0910b72002c007c009024e00bc0bd80d905d9002e00480b901c6003c00480b901c6022c350800b0895008620680210122004e004806f029e0272007c08b0d5201748ad8013001e0f5c257405780ae0422042c0f9028501462148c830836350402884271a8602140798cd50882122c6a24085883610a42138c831a8201446a185cd021101fe9648097089501ae0bd812680bf01dc086809d007e011a029c07f00d60f7c066845700be200401f805280ff0f7c03f808b019a1154350844b02963424964407f87be030c089800900df061c28d406b87be01bc035803a80df032c06280910062124c8ad806e80e30b640db406f8196031404880311416032c75780c480d703e4048803107be115a034c0cb151e028400d4067a592021202cc1b50c99011600481668073297c52c8a5b161e1b0c381806e800b040c077400183a602440128009000200e409380670a3600147e0805905420342002c0910012074c01280670a3600e400e80cd0116112c0a5804501ee00149a8825102e1019e01c801d0122000404581d300ce112c0a58a45084e39e2033c0910072049c004800103a63f0402c84291cf1016600e808b088e291408940398122074c012800907e2022c01c8059083601fa02cc09103a6009400483f10002022c22380ff264100e601c80910002074c631802f01aa108473c40398122074c012800907e2000401c801300b23da405a8157263d0166006841b026100e60e9802500120fc4066808b0bee003420d8099095e3d5a000c0cd011602cc0e9805900021f34045841b201603b2000c1d300b2022c03880390bd6019c2238069201623242118001010d01a67b4806880cf024480191370b6a052a01cc1d300b217ac045803900ce16e402a811880cf074c01c80590bd6052c2da809100ab0024800403983a6000402c8071011601547ce844700720234045805900e23e742238039184202c2000c059000203fa02ac0551aba07840f18c9e80ab01546ae4059803a23740934055a7ae325a013c0090209001605f8079004e001402a805f06e61cec34880b680ab001422980270882044c2ec86a100b2002402a801680b310c404d4005804e110404580bf00f20334093916502aa016478d83730026019c7c38141029e3e1c0b78005023604546704067867a177408a800500d101661c7806b045a3a7c05b4027817e01e4066814b027e0114013916500f204fc0a58045004e0334017806700b21adc5038eed00aa1ab2033c045028200244ae851b0992002c35683dd140e3c5a02cc02f0cce02fc03c813f02960114013873b00ce509408080bb236e0f4423f86b9023e1bf402c905314da1e5c548812f11bd009e14f8027021600ba05bc38f017e01e41b580b71dae356c4da829e80ab03340458163020a109c210814b1f2e11542da8fc100aa1a842ec8ed90b4614bc08a8a070d761994013872a823b033c0ae4103879e0f9464e40ff829608c400640c7824a05a406340ed9192007412e812681c7177400b40db817e051a06cc00908f211d428d40d58012))) (q (ReplayFast.packedGroup 5 0x19dc3298fd1008e1b4c6c38eb106ea0c7c2cc8a2c8033003c001800500a1005e00a84410069003600680cd001e001400a8105000605c40af841b0039004e0078003000a05c40af92110029001600a8035000a033c03a83e70061001606680010006036c9f88323002a00ac01a874704ea0bdc90980bf0246032c01486f50d5617940368347028a0482001c00f019a005c00283df004a016400081db002a00ac65586ab0122027c34b8457008e000c21480271a7600f402780408007005401580010226000c00940178002076c00a802b0d56005c17640058002076c00a802b0d5600d402986d3002e00540298039019a003c00081db002a00ac35585e3004a114c048841b084600d432b80590066199c655809f09da048c04080cb008e00ec006803f1fa200640ff8203060a010c0d68c8506520ddc6c38a19000a0d5c454802c8033003c00c80f080a70054015800103b632ac3558091013e011c6f880cd002a00ac6f5800103b61aac048809f03a61a5c17681491db2219c6f788a30b4d011e06685e10b4500fe06689e480630054015843d085d009600a83e70239005606680010062022c0828015004a484c191802f069e1324297402f8116133a012c0cd001e00c400a9159020a02fc00584d31e72064c0174015819a00c40828023000200549098323071a0d1c01290cb01490096066803100020054191810500463e9446480a4802b003c0668031020a00fc3e080bf004a005201fd445006300c48ac8053007e002c6cf8f3b05fe1aaa01fc0cd006215140594031801e00c40128a248063003c0b8800f0016057c9c88d8700c23fca012c025008e00fc0188091013e0334130814a804b12040124051811e05c2023c481007e022c0188047004900fe028803f021a27bc006403f819a003c523803f1002115a028c481013a0244053800a8093008c00584d30091011e015807e808b002406e401980321f3201dc00907e100e60158f9a806f022c40a4035a60e0002019c5c9000100c63018000805f3b7401d402d801e29d40548a768057186c0004027833a0142012c0910047002428d4015828e34ec00580d3150e04d457a4005801e00e2000c155000a02fc00a8005018204cc012802306b2244441c8001025e2aaa012c001152d005600a802380022a7200ac009002a00045544015802a00940008a9715420dec29d84d51c0a2aac07a8a94800b003c06680050116196c222844b22ca1ab433e80cd004e01f42138090800b003c015867d0b22008c066808b08aa0fbc2ee83e9008a0012015c021012200940158677005a00cc0178479002100b60458653081e1112015c00f0122) (q (ReplayFast.packedGroup 4 0xe0048003000a001c0b5800f0122034c00593c7003500260028020800f0024003400ba2fa024400980371e4e1adc77e40038196004400180bf06b2002c56b80e7272e04b4087801b02d6199c00a800e8017000c003801106b202fc48888371072236c0978b4500162c9c8ac805b001e4ae400d400b825e2d143f3801120e6002c0519183158100561bf8b6d0aa63ec2008c003017e2c32004c4150011003e007864c801b03342ca400ba3260022000c0011159001e000807280070004039800f0002008400580030832037a001c0cb151e004400380030192032c56b4003801e002408b8e0f017a0e1c91c81590f8204ac001400b8042002c006801181962d12006c0090196265a005c00b00121064008801b003e1052005c0cb151d0026048800f00160034007800b144a033400a895d0002002407180d7009a0b4200ac001001201ac02f400d81a62892005c0010012022c240800d0046002c096900b21ee049c0bd80131e2e0122009c00100890036006800b801e3df4005400d801e033c513800f0012002c51683591fb628740888a2f0ea6012c00d400b801e2884002c0110122033c017800a800705ac005400182aa03340078003002a00ac0068017002600140b8816102be00a40658001011600cc08282270032108c0a5845b05ea) (ReplayFast.packedGroup 1 0x901960014003816b01160244069800b00060034093801d01ca0002006c0cb02d606ac1f484c30019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35039 : (runProg 6 (evenMask 217) (s35039,get4 s35039 0) p35039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h64 h76 h78 h80 h88 h102 h103 h104 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u40 := (R (R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104) u128 128)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s35039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1039,Z4711,Z1039,Z1039⟩,⟨(R u40 Z1824 40),Z5610,(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2660⟩,⟨⟨Z174,Z3737,Z174,Z174⟩,⟨Z1307,(R (R Z4925 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2136,Z6773,Z2136,Z2136⟩,(R u103 Z2821 103)⟩,⟨⟨(R u1 Z414 1),Z4034,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1411,(R (R Z5001 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2259,Z7186,Z2259,Z2259⟩,Z3004⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4252,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z5347,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2502 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3566,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R (R Z4740 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1852,Z5668,Z1852,Z1852⟩,Z2676⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z3795,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1337,(R (R Z4945 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2181,(R (R Z6824 u24 24) u88 88),Z2181,Z2181⟩,Z2867⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4068 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1443,(R (R Z5036 u12 12) u76 76),Z1443,Z1443⟩,⟨(R u45 Z2297 45),(R (R Z7247 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3033⟩,⟨⟨Z927,Z4374,Z927,Z927⟩,⟨Z1604,Z5410,Z1604,Z1604⟩,⟨(R u113 Z2520 113),(R (R Z7667 u24 24) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1160,Z4822,Z1160,Z1160⟩,⟨(R u102 Z1969 102),Z5744,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R Z2757 u38 38)⟩,⟨⟨Z317,Z3859,Z317,Z317⟩,⟨Z1359,(R (R Z4963 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2211,(R (R Z6855 u64 64) u128 128),Z2211,Z2211⟩,Z2953⟩,⟨⟨Z557,(R (R Z4095 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1477 29),(R (R Z5052 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7369 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3054⟩,⟨⟨Z970,Z4490,Z970,Z970⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5489,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),Z7694,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3689,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1195 u88 88),Z4861,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2048 40),Z5855,(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u102 Z2779 102)⟩,⟨⟨Z343,Z3883,Z343,Z343⟩,⟨Z1389,(R (R Z4981 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2236,(R (R Z6976 u24 24) u88 88),Z2236,Z2236⟩,Z2985⟩,⟨⟨(R u80 Z756 80),(R (R Z4114 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1507 29),Z5273,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7516,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3086⟩,⟨⟨Z1003,Z4567,Z1003,Z1003⟩,⟨(R Z1788 u39 39),Z5531,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u29 Z1044 29),Z4720,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1829 40),Z5616,(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2664⟩,⟨⟨Z183,Z3758,Z183,Z183⟩,⟨Z1315,(R (R Z4931 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2156,Z6795,Z2156,Z2156⟩,Z2828⟩,⟨⟨(R u65 Z447 65),Z4044,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1415,(R (R Z5007 u12 12) u76 76),Z1415,Z1415⟩,⟨Z2273,Z7212,Z2273,Z2273⟩,Z3011⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4296,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z5368,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),(R (R Z7636 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,(R (R Z4746 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1859,Z5698,Z1859,Z1859⟩,Z2680⟩,⟨⟨(R u14 Z264 14),Z3818,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1346,(R (R Z4949 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2185,Z6833,Z2185,Z2185⟩,(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4073 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1450,(R (R Z5040 u12 12) u76 76),Z1450,Z1450⟩,⟨(R u109 Z2313 109),(R (R Z7277 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3038⟩,⟨⟨Z932,Z4416,Z932,Z932⟩,⟨(R (R Z1629 u16 16) u64 64),Z5438,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7673 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1169 u24 24),Z4835,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z5775,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,Z2764⟩,⟨⟨(R Z324 u39 39),Z3866,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1369,(R (R Z4967 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2218,Z6872,Z2218,Z2218⟩,Z2964⟩,⟨⟨(R Z562 u76 76),(R (R Z4099 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7489 u24 24) u88 88),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3062⟩,⟨⟨Z983,Z4496,Z983,Z983⟩,⟨(R Z1735 u38 38),Z5495,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2574,(R (R Z7717 u64 64) u128 128),Z2574,Z2574⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3706,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),Z4867,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 (R (R Z2052 u38 38) u39 39) 40),Z5862,(R u40 (R (R Z2052 u38 38) u39 39) 40),(R u40 (R (R Z2052 u38 38) u39 39) 40)⟩,Z2792⟩,⟨⟨Z347,(R (R Z3899 u12 12) u76 76),Z347,Z347⟩,⟨Z1394,(R (R Z4987 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2240,(R (R Z7026 u64 64) u128 128),Z2240,Z2240⟩,Z2989⟩,⟨⟨(R u80 Z811 80),(R (R Z4118 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1527 93),Z5298,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7551 u64 64) u128 128),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3093⟩,⟨⟨(R Z1015 u24 24),Z4659,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u103 Z1797 103),Z5549,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2616 113),Z7785,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z4730,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z5643,Z1834,Z1834⟩,Z2668⟩,⟨⟨(R Z191 u76 76),Z3763,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1322,(R (R Z4935 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2161,Z6807,Z2161,Z2161⟩,(R u103 Z2832 103)⟩,⟨⟨(R u14 Z465 14),(R (R Z4056 u12 12) u76 76),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1422,(R (R Z5011 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2280,Z7225,Z2280,Z2280⟩,Z3020⟩,⟨⟨Z906,Z4342,Z906,Z906⟩,⟨(R u93 Z1582 93),Z5380,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,(R (R Z4750 u12 12) u76 76),Z1140,Z1140⟩,⟨(R Z1866 u104 104),Z5703,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u102 Z283 102),Z3830,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1350,(R (R Z4953 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2189,Z6839,Z2189,Z2189⟩,(R u113 Z2921 113)⟩,⟨⟨Z529,(R (R Z4078 u12 12) u76 76),Z529,Z529⟩,⟨(R Z1460 u76 76),(R (R Z5044 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2329,Z7317,Z2329,Z2329⟩,Z3044⟩,⟨⟨Z941,Z4446,Z941,Z941⟩,⟨(R u80 Z1638 80),Z5449,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2531 49),(R (R Z7678 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1173 u24 24),Z4842,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2021 103),Z5838,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2771⟩,⟨⟨Z332,Z3875,Z332,Z332⟩,⟨Z1376,(R (R Z4973 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2223,(R (R Z6883 u64 64) u128 128),Z2223,Z2223⟩,Z2973⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4103 u12 12) u76 76),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5218,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2386 45),(R (R Z7501 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z988,Z4506,Z988,Z988⟩,⟨(R u102 Z1750 102),Z5501,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2588 49),(R (R Z7731 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1278,Z4899,Z1278,Z1278⟩,⟨Z2107,Z5867,Z2107,Z2107⟩,(R Z2810 u39 39)⟩,⟨⟨(R u40 Z360 40),Z3984,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1401,(R (R Z4991 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2244,(R (R Z7112 u24 24) u88 88),Z2244,Z2244⟩,Z2993⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z4231,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u93 Z1533 93),Z5305,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7567 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3100 u128 128)⟩,⟨⟨Z1024,Z4682,Z1024,Z1024⟩,⟨(R u103 Z1809 103),Z5576,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2646,(R (R Z7796 u64 64) u128 128),Z2646,Z2646⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1091,(R (R Z4736 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1842,Z5647,Z1842,Z1842⟩,Z2672⟩,⟨⟨(R u1 Z207 1),Z3769,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1329,(R (R Z4939 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2174,(R (R Z6819 u24 24) u88 88),Z2174,Z2174⟩,(R u40 Z2843 40)⟩,⟨⟨(R u14 Z478 14),(R (R Z4064 u12 12) u76 76),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1431,(R (R Z5017 u12 12) u76 76),Z1431,Z1431⟩,⟨(R Z2291 u76 76),(R (R Z7234 u24 24) u88 88),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3029⟩,⟨⟨Z921,Z4352,Z921,Z921⟩,⟨(R u93 Z1592 93),Z5403,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1145 u88 88),Z4806,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1870 u104 104),Z5734,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2743⟩,⟨⟨(R Z294 u78 78),Z3848,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1355,(R (R Z4959 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2199,(R (R Z6847 u64 64) u128 128),Z2199,Z2199⟩,(R u113 Z2934 113)⟩,⟨⟨Z550,(R (R Z4083 u12 12) u76 76),Z550,Z550⟩,⟨(R Z1465 u76 76),(R (R Z5048 u12 12) u76 76),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2335 45),(R (R Z7341 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3049⟩,⟨⟨Z962,Z4458,Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5462,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3660,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1191,Z4852,Z1191,Z1191⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z5845,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,Z2775⟩,⟨⟨(R u103 Z336 103),Z3879,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1383,(R (R Z4977 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2230,(R (R Z6959 u24 24) u88 88),Z2230,Z2230⟩,Z2979⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4108 u12 12) u76 76),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5237,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2409 109),(R (R Z7507 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3078 u64 64)⟩,⟨⟨Z993,Z4527,Z993,Z993⟩,⟨(R u102 Z1757 102),Z5511,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2602 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3388⟩⟩,⟨⟨⟨Z164,Z3722,Z164,Z164⟩,⟨(R u93 Z1292 93),(R (R Z4921 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2817⟩,⟨⟨(R u80 Z384 80),Z4012,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1407,(R (R Z4997 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2250,Z7174,Z2250,Z2250⟩,Z2997⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),Z4247,(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u29 Z1554 29),Z5320,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),(R (R Z7576 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3104 u128 128)⟩,⟨⟨Z1035,Z4691,Z1035,Z1035⟩,⟨Z1820,Z5580,Z1820,Z1820⟩,⟨Z2652,(R (R Z7832 u64 64) u128 128),Z2652,Z2652⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1040 u88 88),Z4712,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u40 Z1825 40),Z5611,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2661⟩,⟨⟨Z177,Z3739,Z177,Z177⟩,⟨Z1309,(R (R Z4926 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2150,(R (R Z6778 u64 64) u128 128),Z2150,Z2150⟩,Z2822⟩,⟨⟨(R u65 Z434 65),Z4036,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,(R (R Z5002 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2269,Z7202,Z2269,Z2269⟩,Z3005⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4254,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),Z5353,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),(R (R Z7617 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1116 u24 24),(R (R Z4741 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1853,Z5670,Z1853,Z1853⟩,Z2677⟩,⟨⟨Z247,Z3799,Z247,Z247⟩,⟨Z1341,(R (R Z4946 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2182,(R (R Z6825 u24 24) u88 88),Z2182,Z2182⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4069 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1444,(R (R Z5037 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u45 Z2298 45),Z7248,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3034⟩,⟨⟨Z929,Z4402,Z929,Z929⟩,⟨Z1606,Z5411,Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R (R Z7669 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1161,Z4824,Z1161,Z1161⟩,⟨(R u102 Z1970 102),Z5746,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R Z2759 u38 38)⟩,⟨⟨Z321,Z3860,Z321,Z321⟩,⟨Z1360,(R (R Z4964 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2212,Z6863,Z2212,Z2212⟩,Z2958⟩,⟨⟨(R Z559 u76 76),(R (R Z4096 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5053 u12 12) u76 76),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2358 109),(R (R Z7387 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3055⟩,⟨⟨Z971,Z4493,Z971,Z971⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5490,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3690,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),Z4864,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2049 40),Z5856,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u102 Z2780 102)⟩,⟨⟨(R u103 Z344 103),Z3884,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1390,(R (R Z4984 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2237,(R (R Z6978 u24 24) u88 88),Z2237,Z2237⟩,Z2986⟩,⟨⟨(R u80 Z757 80),(R (R Z4115 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5274,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2420 109),(R (R Z7521 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3087⟩,⟨⟨Z1004,Z4576,Z1004,Z1004⟩,⟨Z1789,Z5537,Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u29 Z1056 29),Z4722,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u40 Z1830 40),Z5633,(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2665⟩,⟨⟨Z186,Z3759,Z186,Z186⟩,⟨Z1316,(R (R Z4932 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2157,Z6800,Z2157,Z2157⟩,(R u103 Z2829 103)⟩,⟨⟨(R u65 Z452 65),Z4046,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1417,(R (R Z5008 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2274,(R (R Z7215 u24 24) u88 88),Z2274,Z2274⟩,Z3012⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4306,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),Z5369,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2509 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1128,(R (R Z4747 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1860,Z5699,Z1860,Z1860⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z270 u38 38),Z3821,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1347,(R (R Z4950 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2186,Z6836,Z2186,Z2186⟩,(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨⟨Z512,(R (R Z4074 u12 12) u76 76),Z512,Z512⟩,⟨Z1452,(R (R Z5041 u12 12) u76 76),Z1452,Z1452⟩,⟨(R u109 Z2314 109),(R (R Z7282 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3041⟩,⟨⟨Z933,Z4422,Z933,Z933⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5441,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7674 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1170 u24 24),Z4836,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z5777,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,(R u102 Z2768 102)⟩,⟨⟨(R Z325 u39 39),Z3868,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1370,(R (R Z4968 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2219,(R (R Z6873 u64 64) u128 128),Z2219,Z2219⟩,Z2965⟩,⟨⟨(R Z563 u76 76),(R (R Z4100 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1489 93),Z5203,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,Z7490,Z2382,Z2382⟩,Z3067⟩,⟨⟨Z984,Z4498,Z984,Z984⟩,⟨Z1736,Z5498,Z1736,Z1736⟩,⟨(R u49 Z2577 49),(R (R Z7722 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1200,Z4885,Z1200,Z1200⟩,⟨(R u40 (R (R Z2053 u38 38) u39 39) 40),Z5863,(R u40 (R (R Z2053 u38 38) u39 39) 40),(R u40 (R (R Z2053 u38 38) u39 39) 40)⟩,Z2796⟩,⟨⟨Z353,(R (R Z3974 u12 12) u76 76),Z353,Z353⟩,⟨Z1395,(R (R Z4988 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2241,(R (R Z7095 u24 24) u88 88),Z2241,Z2241⟩,Z2990⟩,⟨⟨(R u80 Z812 80),(R (R Z4119 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1528 93),Z5302,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2424 109),(R (R Z7556 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3094⟩,⟨⟨Z1017,Z4662,Z1017,Z1017⟩,⟨(R u103 Z1798 103),Z5566,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2617 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),Z4732,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1835 40),Z5644,(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z2669⟩,⟨⟨(R Z192 u76 76),Z3764,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1323,(R (R Z4936 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2164,Z6812,Z2164,Z2164⟩,(R u103 Z2833 103)⟩,⟨⟨(R u14 Z466 14),(R (R Z4058 u12 12) u76 76),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1424,(R (R Z5014 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2282,(R (R Z7227 u24 24) u88 88),Z2282,Z2282⟩,Z3023⟩,⟨⟨Z907,Z4346,Z907,Z907⟩,⟨(R u93 Z1583 93),Z5381,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),Z4783,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1867 u104 104),Z5713,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R (R Z2731 u101 101) u125 125)⟩,⟨⟨(R u102 Z286 102),Z3832,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1351,(R (R Z4954 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2192,Z6841,Z2192,Z2192⟩,(R u113 Z2927 113)⟩,⟨⟨Z530,(R (R Z4079 u12 12) u76 76),Z530,Z530⟩,⟨(R Z1462 u76 76),(R (R Z5045 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2330 45),Z7318,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3046⟩,⟨⟨Z953,Z4450,Z953,Z953⟩,⟨(R u80 Z1644 80),Z5452,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2532 49),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3649,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1186,Z4846,Z1186,Z1186⟩,⟨(R u103 Z2022 103),Z5842,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u102 Z2772 102)⟩,⟨⟨(R u103 Z333 103),Z3876,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1380,(R (R Z4974 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2224,Z6890,Z2224,Z2224⟩,Z2975⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4104 u12 12) u76 76),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1500,Z5221,Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R (R Z7503 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3074 u64 64)⟩,⟨⟨Z989,Z4510,Z989,Z989⟩,⟨(R u102 Z1751 102),Z5502,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2589 49),(R (R Z7732 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3382⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨(R u93 Z1281 93),Z4901,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z5869,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2813 u39 39)⟩,⟨⟨(R u40 Z366 40),Z3990,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1402,(R (R Z4992 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2245,(R (R Z7113 u24 24) u88 88),Z2245,Z2245⟩,Z2994⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z4232,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u93 Z1535 93),Z5306,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2468 80),(R (R Z7568 u24 24) u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R Z3101 u128 128)⟩,⟨⟨Z1025,Z4686,Z1025,Z1025⟩,⟨Z1815,Z5577,Z1815,Z1815⟩,⟨Z2647,Z7821,Z2647,Z2647⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R (R Z4737 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1846,Z5652,Z1846,Z1846⟩,Z2673⟩,⟨⟨(R u65 Z221 65),Z3771,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,(R (R Z4940 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2176,(R (R Z6820 u24 24) u88 88),Z2176,Z2176⟩,(R u40 Z2846 40)⟩,⟨⟨(R Z483 u12 12),(R (R Z4065 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1439 u12 12),(R (R Z5018 u12 12) u76 76),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R Z2292 u76 76),(R (R Z7235 u24 24) u88 88),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3030⟩,⟨⟨Z922,Z4362,Z922,Z922⟩,⟨(R u93 Z1593 93),Z5404,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,Z4814,Z1146,Z1146⟩,⟨(R (R Z1894 u38 38) u39 39),Z5738,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,Z2745⟩,⟨⟨Z300,Z3852,Z300,Z300⟩,⟨Z1356,(R (R Z4960 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2205,Z6849,Z2205,Z2205⟩,(R u113 Z2939 113)⟩,⟨⟨Z551,(R (R Z4084 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1468 29),(R (R Z5049 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3050⟩,⟨⟨Z967,Z4462,Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5466,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3663,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1192,Z4856,Z1192,Z1192⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5846,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,(R u102 Z2776 102)⟩,⟨⟨Z340,Z3880,Z340,Z340⟩,⟨Z1384,(R (R Z4978 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2231,Z6960,Z2231,Z2231⟩,Z2982⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4110 u12 12) u76 76),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1504 29),Z5242,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7508 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3080⟩,⟨⟨Z997,Z4531,Z997,Z997⟩,⟨Z1758,Z5516,Z1758,Z1758⟩,⟨(R u113 Z2603 113),Z7748,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3413⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3724,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1293 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6754,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2818⟩,⟨⟨(R u80 Z390 80),Z4022,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1408,(R (R Z4998 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2253,Z7175,Z2253,Z2253⟩,Z2998⟩,⟨⟨Z830,Z4248,Z830,Z830⟩,⟨(R u29 Z1555 29),Z5321,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2493 49),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3158⟩,⟨⟨(R Z1036 u88 88),Z4692,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1821,Z5588,Z1821,Z1821⟩,⟨Z2653,(R (R Z7842 u64 64) u128 128),Z2653,Z2653⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1041 u88 88),Z4715,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1827,Z5612,Z1827,Z1827⟩,Z2662⟩,⟨⟨Z179,Z3741,Z179,Z179⟩,⟨Z1310,(R (R Z4927 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2151,Z6793,Z2151,Z2151⟩,(R u103 Z2823 103)⟩,⟨⟨(R u65 Z441 65),Z4038,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R (R Z5005 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2270,(R (R Z7203 u24 24) u88 88),Z2270,Z2270⟩,Z3006⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4262,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),Z5358,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R (R Z7633 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3183 u61 61)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1117 u24 24),(R (R Z4744 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1854,Z5688,Z1854,Z1854⟩,Z2678⟩,⟨⟨(R u14 Z255 14),Z3811,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1344,(R (R Z4947 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2183,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z2183,Z2183⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4070 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1446,(R (R Z5038 u12 12) u76 76),Z1446,Z1446⟩,⟨(R u45 Z2302 45),Z7254,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3035⟩,⟨⟨Z930,Z4404,Z930,Z930⟩,⟨(R (R Z1627 u16 16) u24 24),Z5421,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2522,(R (R Z7670 u24 24) u88 88),Z2522,Z2522⟩,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1164,Z4828,Z1164,Z1164⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z5770,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,Z2762⟩,⟨⟨(R Z322 u39 39),Z3861,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1362,(R (R Z4965 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2214,Z6867,Z2214,Z2214⟩,Z2959⟩,⟨⟨(R Z560 u76 76),(R (R Z4097 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5054 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7391 u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3056⟩,⟨⟨Z979,Z4494,Z979,Z979⟩,⟨Z1712,Z5493,Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z7703,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1197 u88 88),Z4865,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2050 40),Z5859,(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2782⟩,⟨⟨(R u103 Z345 103),Z3885,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1392,(R (R Z4985 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2238,(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),Z2238,Z2238⟩,Z2987⟩,⟨⟨(R u80 Z758 80),(R (R Z4116 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1509 29),Z5275,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z7522,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3088⟩,⟨⟨Z1005,Z4583,Z1005,Z1005⟩,⟨(R Z1791 u39 39),Z5544,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2614 113),Z7776,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3512,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1057 29),Z4726,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u40 Z1831 40),Z5638,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2666⟩,⟨⟨(R Z188 u76 76),Z3760,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1317,(R (R Z4933 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2158,(R (R Z6805 u64 64) u128 128),Z2158,Z2158⟩,(R u103 Z2830 103)⟩,⟨⟨(R Z455 u77 77),(R (R Z4054 u12 12) u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1418,(R (R Z5009 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2276,Z7216,Z2276,Z2276⟩,Z3016⟩,⟨⟨Z883,Z4318,Z883,Z883⟩,⟨(R u93 Z1580 93),Z5376,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1131,(R (R Z4748 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1864,Z5700,Z1864,Z1864⟩,(R u113 Z2708 113)⟩,⟨⟨Z276,Z3823,Z276,Z276⟩,⟨Z1348,(R (R Z4951 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2187,Z6837,Z2187,Z2187⟩,(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨⟨Z524,(R (R Z4075 u12 12) u76 76),Z524,Z524⟩,⟨Z1454,(R (R Z5042 u12 12) u76 76),Z1454,Z1454⟩,⟨(R u109 Z2318 109),(R (R Z7291 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3042⟩,⟨⟨Z934,Z4427,Z934,Z934⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5442,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z7675 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1171 u24 24),Z4837,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5783,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,Z2769⟩,⟨⟨Z329,Z3873,Z329,Z329⟩,⟨Z1374,(R (R Z4969 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2220,(R (R Z6877 u64 64) u128 128),Z2220,Z2220⟩,Z2970⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4101 u12 12) u76 76),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1490 93),Z5212,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),Z7495,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3068⟩,⟨⟨Z985,Z4500,Z985,Z985⟩,⟨(R Z1737 u38 38),Z5499,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2578 49),(R (R Z7726 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,Z4887,Z1254,Z1254⟩,⟨Z2083,Z5865,Z2083,Z2083⟩,Z2802⟩,⟨⟨Z354,(R (R Z3975 u12 12) u76 76),Z354,Z354⟩,⟨Z1396,(R (R Z4989 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2242,(R (R Z7107 u24 24) u88 88),Z2242,Z2242⟩,Z2991⟩,⟨⟨(R u80 Z813 80),(R (R Z4120 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1530 93),Z5303,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,(R (R Z7560 u64 64) u128 128),Z2435,Z2435⟩,Z3098⟩,⟨⟨Z1018,Z4666,Z1018,Z1018⟩,⟨Z1799,Z5567,Z1799,Z1799⟩,⟨Z2628,(R (R Z7790 u64 64) u128 128),Z2628,Z2628⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),(R (R Z4734 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1836 40),Z5645,(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2670⟩,⟨⟨(R Z193 u76 76),Z3765,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1327,(R (R Z4937 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2165,(R (R Z6817 u64 64) u128 128),Z2165,Z2165⟩,Z2835⟩,⟨⟨(R u14 Z476 14),(R (R Z4062 u12 12) u76 76),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1426,(R (R Z5015 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2285,(R (R Z7231 u24 24) u88 88),Z2285,Z2285⟩,Z3026⟩,⟨⟨Z908,Z4349,Z908,Z908⟩,⟨(R u93 Z1590 93),Z5398,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1143 u88 88),Z4792,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1868,Z5715,Z1868,Z1868⟩,Z2734⟩,⟨⟨(R u102 Z289 102),Z3843,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1353,(R (R Z4955 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2197,Z6842,Z2197,Z2197⟩,(R u113 Z2928 113)⟩,⟨⟨Z531,(R (R Z4081 u12 12) u76 76),Z531,Z531⟩,⟨(R Z1463 u76 76),(R (R Z5046 u12 12) u76 76),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2332 45),(R (R Z7320 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3047⟩,⟨⟨Z954,Z4452,Z954,Z954⟩,⟨(R (R Z1654 u88 88) u128 128),Z5457,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2549 113),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1187,Z4847,Z1187,Z1187⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z5843,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,Z2773⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,⟨Z1381,(R (R Z4975 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2225,(R (R Z6931 u64 64) u128 128),Z2225,Z2225⟩,Z2976⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4106 u12 12) u76 76),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1501 29),Z5225,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),(R (R Z7505 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3075 u64 64)⟩,⟨⟨Z991,Z4512,Z991,Z991⟩,⟨(R u102 Z1755 102),Z5504,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2590 49),Z7734,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3384⟩⟩,⟨⟨⟨Z160,Z3718,Z160,Z160⟩,⟨(R u93 Z1286 93),Z4902,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z5870,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2815⟩,⟨⟨Z380,Z3998,Z380,Z380⟩,⟨Z1404,(R (R Z4995 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2247,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z2247,Z2247⟩,Z2995⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4240,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1552 u78 78),Z5309,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u80 Z2474 80),(R (R Z7571 u24 24) u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3102⟩,⟨⟨Z1030,Z4687,Z1030,Z1030⟩,⟨Z1818,Z5578,Z1818,Z1818⟩,⟨Z2648,(R (R Z7822 u64 64) u128 128),Z2648,Z2648⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3559,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,(R (R Z4738 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1847,Z5658,Z1847,Z1847⟩,Z2674⟩,⟨⟨(R u65 Z226 65),Z3773,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1335,(R (R Z4941 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2177,(R (R Z6822 u24 24) u88 88),Z2177,Z2177⟩,(R u40 Z2852 40)⟩,⟨⟨Z495,(R (R Z4066 u12 12) u76 76),Z495,Z495⟩,⟨Z1440,(R (R Z5019 u12 12) u76 76),Z1440,Z1440⟩,⟨(R Z2293 u76 76),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3031⟩,⟨⟨Z923,Z4366,Z923,Z923⟩,⟨(R u93 Z1594 93),Z5408,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2518 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3237 u61 61)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),Z4815,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z1967 102),Z5739,(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z2749⟩,⟨⟨Z308,Z3854,Z308,Z308⟩,⟨Z1357,(R (R Z4961 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2209,Z6850,Z2209,Z2209⟩,(R Z2942 u125 125)⟩,⟨⟨Z555,(R (R Z4093 u12 12) u76 76),Z555,Z555⟩,⟨(R u29 Z1473 29),(R (R Z5050 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7352 u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3051⟩,⟨⟨Z968,Z4466,Z968,Z968⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5469,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z7688,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1193,Z4857,Z1193,Z1193⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5849,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R u102 Z2777 102)⟩,⟨⟨(R u103 Z341 103),Z3881,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1385,(R (R Z4979 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2232,(R (R Z6970 u64 64) u128 128),Z2232,Z2232⟩,Z2983⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4111 u12 12) u76 76),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1505 29),Z5251,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3081⟩,⟨⟨Z998,Z4539,Z998,Z998⟩,⟨Z1762,Z5522,Z1762,Z1762⟩,⟨(R u113 Z2604 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3417⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3733,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1299 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),Z6755,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u103 Z2819 103)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4026,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1409,(R (R Z4999 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2254,Z7177,Z2254,Z2254⟩,Z2999⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4250,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),Z5322,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2497 49),Z7578,(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R Z1037 u88 88),Z4702,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1822,Z5593,Z1822,Z1822⟩,⟨Z2654,(R (R Z7847 u64 64) u128 128),Z2654,Z2654⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3501,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1042,Z4716,Z1042,Z1042⟩,⟨Z1828,Z5615,Z1828,Z1828⟩,Z2663⟩,⟨⟨Z180,Z3756,Z180,Z180⟩,⟨Z1311,(R (R Z4930 u12 12) u76 76),Z1311,Z1311⟩,⟨Z2152,(R (R Z6794 u24 24) u88 88),Z2152,Z2152⟩,(R u103 Z2827 103)⟩,⟨⟨(R u65 Z446 65),Z4042,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,(R (R Z5006 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2271,Z7209,Z2271,Z2271⟩,Z3009⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4266,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5359,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R (R Z7634 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3577,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1119 u24 24),(R (R Z4745 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1858,Z5693,Z1858,Z1858⟩,Z2679⟩,⟨⟨(R u14 Z261 14),Z3813,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1345,(R (R Z4948 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2184,Z6829,Z2184,Z2184⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R Z509 u76 76),(R (R Z4071 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1448,(R (R Z5039 u12 12) u76 76),Z1448,Z1448⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z7272,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3037⟩,⟨⟨Z931,Z4414,Z931,Z931⟩,⟨(R (R Z1628 u24 24) u64 64),Z5426,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,Z4831,Z1167,Z1167⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z5772,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,(R u102 Z2763 102)⟩,⟨⟨(R Z323 u39 39),Z3864,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1368,(R (R Z4966 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2217,(R (R Z6868 u64 64) u128 128),Z2217,Z2217⟩,Z2962⟩,⟨⟨(R Z561 u76 76),(R (R Z4098 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z5055 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),(R (R Z7397 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3061⟩,⟨⟨Z980,Z4495,Z980,Z980⟩,⟨Z1727,Z5494,Z1727,Z1727⟩,⟨(R u113 Z2558 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3694,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1198 u88 88),Z4866,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 (R (R Z2051 u38 38) u39 39) 40),Z5861,(R u40 (R (R Z2051 u38 38) u39 39) 40),(R u40 (R (R Z2051 u38 38) u39 39) 40)⟩,Z2787⟩,⟨⟨(R u103 Z346 103),Z3886,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1393,(R (R Z4986 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2239,(R (R Z7021 u64 64) u128 128),Z2239,Z2239⟩,Z2988⟩,⟨⟨(R Z776 u77 77),(R (R Z4117 u12 12) u76 76),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5293,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7530 u64 64) u128 128),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3092⟩,⟨⟨Z1009,Z4656,Z1009,Z1009⟩,⟨(R u103 Z1796 103),Z5547,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2615 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),Z4728,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,Z5641,Z1833,Z1833⟩,Z2667⟩,⟨⟨(R Z189 u76 76),Z3762,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1321,(R (R Z4934 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2159,(R (R Z6806 u24 24) u88 88),Z2159,Z2159⟩,Z2831⟩,⟨⟨Z459,(R (R Z4055 u12 12) u76 76),Z459,Z459⟩,⟨Z1420,(R (R Z5010 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2279,Z7224,Z2279,Z2279⟩,Z3018⟩,⟨⟨Z894,Z4322,Z894,Z894⟩,⟨(R u93 Z1581 93),Z5378,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1139,(R (R Z4749 u12 12) u76 76),Z1139,Z1139⟩,⟨(R Z1865 u104 104),Z5701,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u102 Z277 102),Z3829,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1349,(R (R Z4952 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2188,(R (R Z6838 u64 64) u128 128),Z2188,Z2188⟩,(R u49 Z2895 49)⟩,⟨⟨Z525,(R (R Z4076 u12 12) u76 76),Z525,Z525⟩,⟨Z1457,(R (R Z5043 u12 12) u76 76),Z1457,Z1457⟩,⟨(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125),Z7307,(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125),(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125)⟩,Z3043⟩,⟨⟨Z936,Z4442,Z936,Z936⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5447,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1172 u24 24),Z4839,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2020 103),Z5784,(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u102 Z2770 102)⟩,⟨⟨(R u103 Z330 103),Z3874,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1375,(R (R Z4972 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2222,(R (R Z6882 u64 64) u128 128),Z2222,Z2222⟩,Z2971⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4102 u12 12) u76 76),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1493 93),Z5217,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),(R (R Z7500 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3072⟩,⟨⟨Z986,Z4502,Z986,Z986⟩,⟨(R u102 Z1749 102),Z5500,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2586 49),(R (R Z7729 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),Z4888,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z5866,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2805⟩,⟨⟨(R u40 Z357 40),(R (R Z3976 u12 12) u76 76),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1400,(R (R Z4990 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2243,(R (R Z7111 u24 24) u88 88),Z2243,Z2243⟩,Z2992⟩,⟨⟨(R u80 Z823 80),Z4206,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1531 93),Z5304,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u40 Z2446 40),(R (R Z7565 u64 64) u128 128),(R u40 Z2446 40),(R u40 Z2446 40)⟩,(R Z3099 u128 128)⟩,⟨⟨Z1019,Z4680,Z1019,Z1019⟩,⟨(R u103 Z1808 103),Z5572,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2645,(R (R Z7795 u64 64) u128 128),Z2645,Z2645⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),(R (R Z4735 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1837 40),Z5646,(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2671⟩,⟨⟨(R u1 Z195 1),Z3767,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1328,(R (R Z4938 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2170,(R (R Z6818 u24 24) u88 88),Z2170,Z2170⟩,Z2840⟩,⟨⟨(R u14 Z477 14),(R (R Z4063 u12 12) u76 76),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1428,(R (R Z5016 u12 12) u76 76),Z1428,Z1428⟩,⟨(R Z2290 u76 76),(R (R Z7232 u24 24) u88 88),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3028⟩,⟨⟨Z920,Z4350,Z920,Z920⟩,⟨(R u93 Z1591 93),Z5399,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),(R (R Z7645 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1144 u88 88),Z4794,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1869 u104 104),Z5733,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2736⟩,⟨⟨(R u102 Z292 102),Z3847,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1354,(R (R Z4956 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2198,Z6846,Z2198,Z2198⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z536 u12 12),(R (R Z4082 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1464 u76 76),(R (R Z5047 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7332 u24 24) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3048⟩,⟨⟨Z960,Z4454,Z960,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5459,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7685 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3656,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1190,Z4848,Z1190,Z1190⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z5844,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,(R u102 Z2774 102)⟩,⟨⟨(R u103 Z335 103),Z3878,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1382,(R (R Z4976 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2229,(R (R Z6947 u24 24) u88 88),Z2229,Z2229⟩,Z2978⟩,⟨⟨Z724,(R (R Z4107 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1502 29),Z5230,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),(R (R Z7506 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3077 u64 64)⟩,⟨⟨Z992,Z4515,Z992,Z992⟩,⟨(R u102 Z1756 102),Z5506,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2591 49),Z7739,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3385⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3719,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1287 93),Z4903,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R (R Z6719 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u103 Z2816 103)⟩,⟨⟨(R u80 Z381 80),Z4002,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1406,(R (R Z4996 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2248,(R (R Z7157 u64 64) u128 128),Z2248,Z2248⟩,Z2996⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4244,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1553,Z5317,Z1553,Z1553⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z7572 u24 24) u88 88),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(R Z3103 u128 128)⟩,⟨⟨Z1031,Z4690,Z1031,Z1031⟩,⟨(R u40 Z1819 40),Z5579,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2650,(R (R Z7831 u64 64) u128 128),Z2650,Z2650⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3561,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R (R Z4739 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1848,Z5659,Z1848,Z1848⟩,Z2675⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1336,(R (R Z4942 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2179,(R (R Z6823 u24 24) u88 88),Z2179,Z2179⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z505,(R (R Z4067 u12 12) u76 76),Z505,Z505⟩,⟨Z1441,(R (R Z5020 u12 12) u76 76),Z1441,Z1441⟩,⟨(R Z2294 u76 76),Z7246,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3032⟩,⟨⟨Z926,Z4368,Z926,Z926⟩,⟨(R u93 Z1595 93),Z5409,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2519 113),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z4816,Z1148,Z1148⟩,⟨(R u102 Z1968 102),Z5743,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2752⟩,⟨⟨Z314,Z3856,Z314,Z314⟩,⟨Z1358,(R (R Z4962 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2210,Z6854,Z2210,Z2210⟩,Z2946⟩,⟨⟨Z556,(R (R Z4094 u12 12) u76 76),Z556,Z556⟩,⟨(R u29 Z1474 29),(R (R Z5051 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),Z7356,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3052⟩,⟨⟨Z969,Z4487,Z969,Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5471,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),Z7691,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3666,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1194,Z4858,Z1194,Z1194⟩,⟨(R u40 Z2047 40),Z5854,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z2778⟩,⟨⟨(R u103 Z342 103),Z3882,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1388,(R (R Z4980 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2235,(R (R Z6971 u24 24) u88 88),Z2235,Z2235⟩,Z2984⟩,⟨⟨(R u80 Z755 80),(R (R Z4112 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5253,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2412 109),Z7512,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3082⟩,⟨⟨Z999,Z4565,Z999,Z999⟩,⟨Z1765,Z5527,Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z7757,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3418⟩⟩,⟨⟨⟨Z173,Z3735,Z173,Z173⟩,⟨Z1304,(R (R Z4924 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2133,Z6769,Z2133,Z2133⟩,Z2820⟩,⟨⟨(R u1 Z408 1),Z4028,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,(R (R Z5000 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2256,Z7185,Z2256,Z2256⟩,Z3000⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4251,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),Z5342,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2500 49),Z7582,(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z1038 u88 88),Z4704,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 Z1823 40),Z5603,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2659,(R (R Z7851 u64 64) u128 128),Z2659,Z2659⟩,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35039 ok35039)
